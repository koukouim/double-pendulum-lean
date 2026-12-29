"""Practise in imagination -> try on the pendulum -> refit the latent prediction on what the camera saw -> repeat. Encoder stays fixed.
The controller and the refit use images and forces only; the simulator state is used to simulate and to end/score a run."""
import sys,math,time,copy,numpy as np,torch
from torch import nn
from pend import step,render,DT
from train import load
from check import balance,goal
from local import clips
from dream import metric
say=lambda *a:print(*a,flush=True)
@torch.no_grad()
def tryout(m,act,n=96,T=100,noise=2.,seed=0,sc=1.):
  g=torch.Generator().manual_seed(seed);r=lambda *s:torch.randn(*s,generator=g,dtype=torch.double)
  x=r(n,6)*torch.tensor([.25,.035,.035,.1,.1,.1],dtype=torch.double)*sc;H=[render(x.float())]*3;Z=[];A=[];L=torch.full((n,),T);ok=torch.ones(n,dtype=torch.bool);e=torch.zeros(n)
  for t in range(T):
    z=m.encode(torch.stack(H[-3:],1))[:,-1];e=.7*e+noise*r(n).float();u=(act(z)+e).clamp(-20,20);Z.append(z);A.append(u);x=step(x,u.double())
    bad=ok&((x[:,1:3].abs().amax(1)>.5)|(x[:,0].abs()>1));L[bad]=t+1;ok&=~bad;x[~ok]=0
    H=[*H[-2:],render(x.float())]
    if not ok.any():break
  return torch.stack(Z,1),torch.stack(A,1),L
def windows(D,W):
  zs,us=[],[]
  for k,(Z,A,L) in enumerate(D):
    for i in range(len(Z)):
      for t in range(0 if k<4 else 3,int(L[i])-W-(k>=4),2):zs.append(Z[i,t:t+W+1]);us.append(A[i,t:t+W])
  return torch.stack(zs),torch.stack(us)
def refit(m,D,P,steps=1200,W=8,lr=3e-4):
  z,u=windows(D,W);
  for p in m.f.parameters():p.requires_grad_(True)
  o=torch.optim.Adam(m.f.parameters(),lr);tot=0
  for n in range(steps):
    for g in o.param_groups:g['lr']=lr*(.5+.5*math.cos(math.pi*n/steps))
    i=torch.randint(len(z),(256,));q=z[i,0];l=0
    for t in range(W):q=m.pred(q,u[i,t]);e=q-z[i,t+1];l=l+(e@P).pow(2).mean()+3*e.pow(2).mean()
    l=l/W;o.zero_grad();l.backward();nn.utils.clip_grad_norm_(m.f.parameters(),1.);o.step()
    if n in(0,steps-1):tot=(tot,l.item()) if n else l.item()
  for p in m.f.parameters():p.requires_grad_(False)
  return len(z),tot
class Pi(nn.Module):
  def __init__(s,zg,P):
    super().__init__();s.zg,s.P=zg,P;s.n=nn.Sequential(nn.Linear(P.shape[1],128),nn.SiLU(),nn.Linear(128,128),nn.SiLU(),nn.Linear(128,1));nn.init.zeros_(s.n[-1].weight);nn.init.zeros_(s.n[-1].bias)
  def forward(s,z):return 20*torch.tanh(s.n(((z-s.zg)@s.P).clamp(-30,30))[...,0])
def practise(m,pi,Z,P,zg,H=25,steps=800,lr=1.5e-3,lam=.0005):
  o=torch.optim.Adam(pi.n.parameters(),lr)
  for n in range(steps):
    for g in o.param_groups:g['lr']=lr*(.5+.5*math.cos(math.pi*n/steps))+1e-5
    z=Z[torch.randint(len(Z),(256,))];c=0
    for t in range(H):u=pi(z);z=m.pred(z,u);d=((z-zg)@P).pow(2).mean(-1);c=c+torch.log1p(3*d)*(1 if t<H-1 else 4)+lam*u.pow(2)
    l=c.mean()/H;o.zero_grad();l.backward();nn.utils.clip_grad_norm_(pi.n.parameters(),1.);o.step()
  return l.item(),d.median().item()
if __name__=='__main__':
  name=sys.argv[1];rounds=int(sys.argv[2]);torch.manual_seed(0);t0=time.time();m=load(name);torch.set_num_threads(2)
  for p in m.parameters():p.requires_grad_(False)
  zg,P=metric(m);pi=Pi(zg,P);D=[]
  for s in(.5,1.,2.,3.):
    Z,A=clips(m,1500,s,T=15);D.append((torch.cat([Z[:,:0],Z],1),A,torch.full((len(Z),),A.shape[1]+4)))  # latents t>=2, forces aligned
  base=[(Z,A,torch.full((len(Z),),A.shape[1])) for Z,A,_ in D];D=base;Zs=torch.cat([d[0].reshape(-1,m.d) for d in base]);best=-1
  for k in range(rounds):
    if k:say(f'round {k} refit: windows, loss before/after',refit(m,D,P))
    
    if k==0:practise(m,pi,Zs,P,zg,H=10,steps=800)
    a=practise(m,pi,Zs,P,zg,H=min(30,15+3*k),steps=600);Z,A,L=tryout(m,pi,seed=k);D.append((Z,A,L));v=torch.cat([Z[i,3:int(L[i])] for i in range(len(Z))]);Zs=torch.cat([Zs,v,v]);score=L.float().mean().item()*DT
    say(f'round {k}: imagined cost/distance {a[0]:.3f} {a[1]:.3f} | real tries (4 s max, with noise): mean {score:.2f}s, lasted {(L==100).float().mean().item():.2f} | {time.time()-t0:.0f}s')
    if k%2==1 or k==rounds-1:
      b=balance(lambda I,x=None:pi(m.encode(I)[:,-1]).detach(),3);say('   10 s hold from 3 deg:',b)
      if b[0]*100+b[1]>best:best=b[0]*100+b[1];torch.save(dict(f=m.f.state_dict(),pi=pi.n.state_dict(),zg=zg,P=P),name+'_hold.pt')
