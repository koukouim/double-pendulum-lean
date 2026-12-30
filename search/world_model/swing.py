"""Swing-up with the world model: plan in the latent from the hanging picture, run it on the pendulum with replanning, refit the
latent prediction on the footage, repeat. Uses images and forces only; the true state simulates and scores."""
import sys,math,time,numpy as np,torch
from torch import nn
from pend import step,render,sample,DT
from train import load
from check import goal
from dream import metric
say=lambda *a:print(*a,flush=True)
UM=18.
def wrap(a):return (a+math.pi)%(2*math.pi)-math.pi
class Planner:
  def __init__(s,m,zg,P,cart):s.m,s.zg,s.P,s.cart=m,zg,P,cart
  def near(s,z):return ((z-s.zg)@s.P).pow(2).mean(-1)
  def cost(s,z0,V):
    z=z0;c=0;N=V.shape[1];U=UM*torch.tanh(V)
    for t in range(N):
      z=s.m.pred(z,U[:,t]);x=s.cart(z);c=c+30*torch.relu(x.abs()-.75).pow(2)+.15*x.pow(2)/N*5
      k=N-1-t
      if k<6:c=c+.35*(z-s.zg).pow(2).mean(-1)+.15*torch.log1p(s.near(z))
      else:c=c+.003*(z-s.zg).pow(2).mean(-1)
    return c+.0006*U.pow(2).mean(1)*5+.0004*(U[:,1:]-U[:,:-1]).pow(2).mean(1),z
  def solve(s,z0,V,iters,lr):
    V=V.clone().requires_grad_();o=torch.optim.Adam([V],lr)
    for i in range(iters):
      for g in o.param_groups:g['lr']=lr*(1-.7*i/iters)
      c,z=s.cost(z0,V);o.zero_grad();c.nan_to_num(1e3).sum().backward();V.grad.nan_to_num_(0);n=V.grad.flatten(1).norm(dim=1,keepdim=True);V.grad.div_(n.clamp(min=1.));o.step()
    with torch.no_grad():c,z=s.cost(z0,V)
    return V.detach(),c,z
@torch.no_grad()
def broad(m,n,near=.3):
  Z,A,X=[],[],[]
  for i in range(0,n,250):
    S,a=sample(250,14,near,'cpu');I=render(S);Z.append(m.encode(I));A.append(a[:,2:]);X.append(red(I[:,2:]))
  return torch.cat(Z),torch.cat(A),torch.cat(X)
def red(I):  # where the cart is, measured in the picture (centre of the red pixels, metres)
  N=I.shape[-1];g=-1.2+(torch.arange(N)+.5)*2.4/N;w=I[...,0,:,:].sum(-2);return (w@g)/w.sum(-1)
def cart_head(Z,X):
  h=nn.Sequential(nn.Linear(Z.shape[-1],64),nn.SiLU(),nn.Linear(64,1));o=torch.optim.Adam(h.parameters(),3e-3);z=Z.reshape(-1,Z.shape[-1]);x=X.reshape(-1)
  for n in range(2500):
    i=torch.randint(len(z),(512,));l=(h(z[i])[:,0]-x[i]).pow(2).mean();o.zero_grad();l.backward();o.step()
  for p in h.parameters():p.requires_grad_(False)
  say('cart position read from latent, rms error (m): %.4f'%l.item()**.5);return lambda z:h(z)[...,0]
def attempt(pl,V0,n,noise,iters,seed,N):
  """n pendulums from hanging, replanning at every frame."""
  g=torch.Generator().manual_seed(seed);r=lambda *s:torch.randn(*s,generator=g,dtype=torch.double);m=pl.m
  x=r(n,6)*torch.tensor([.02,.03,.03,.02,.05,.05],dtype=torch.double);x[:,1:3]+=math.pi;H=[render(x.float())]*3;V=V0[torch.arange(n)%len(V0)].clone();V=V+.03*r(*V.shape).float()
  Z,A=[],[];L=torch.full((n,),N);ok=torch.ones(n,dtype=torch.bool);best=torch.full((n,),1e9);Q=[];S=[]
  for t in range(N):
    with torch.no_grad():z=m.encode(torch.stack(H[-3:],1))[:,-1]
    d=pl.near(z);best=torch.where(ok,torch.minimum(best,d),best);V,c,_=pl.solve(z,V,iters,.04);u=(UM*torch.tanh(V[:,0])+noise*r(n).float()).clamp(-20,20)
    if V.shape[1]>18:V=V[:,1:]
    else:V=torch.cat([V[:,1:],V[:,-1:]*0],1)
    Z.append(z);A.append(u);S.append(x.clone());a=wrap(x[:,1:3]).abs().amax(1)*57.3;Q.append(a+4*x[:,4:].abs().amax(1));x=step(x,u.double());bad=ok&(x[:,0].abs()>1.1);L[bad]=t+1;ok&=~bad;x[~ok]=0;x[~ok,1:3]=math.pi;H=[*H[-2:],render(x.float())]
  return torch.stack(Z,1),torch.stack(A,1),L,best,torch.stack(Q,1),torch.stack(S,1)
def refit(m,B,D,P,zg,steps,W=12,lr=4e-4):
  zs,us=[],[]
  for k,(Z,A,L) in enumerate(D):
    w=1+(k>=len(D)-3)
    for i in range(len(Z)):
      for t in range(2,int(L[i])-W):
        for _ in range(w):zs.append(Z[i,t:t+W+1]);us.append(A[i,t:t+W])
  z=torch.stack(zs);u=torch.stack(us);bz,bu=B
  for p in m.f.parameters():p.requires_grad_(True)
  o=torch.optim.Adam(m.f.parameters(),lr);log=[]
  for n in range(steps):
    for g in o.param_groups:g['lr']=lr*(.5+.5*math.cos(math.pi*n/steps))
    i=torch.randint(len(z),(192,));j=torch.randint(len(bz),(96,));k=bu.shape[1]
    zz=torch.cat([z[i][:,:k+1] if k<W else z[i],bz[j][:,:k+1]]) if k<=W else None;uu=torch.cat([u[i][:,:k],bu[j][:,:k]]);q=zz[:,0];l=0
    for t in range(uu.shape[1]):q=m.pred(q,uu[:,t]);e=q-zz[:,t+1];w=1/(1+((zz[:,t+1]-zg)@P).pow(2).mean(-1));l=l+3*e.pow(2).mean()+.3*(w*(e@P).pow(2).mean(-1)).mean()
    l=l/uu.shape[1];o.zero_grad();l.backward();nn.utils.clip_grad_norm_(m.f.parameters(),1.);o.step();log.append(l.item())
  for p in m.f.parameters():p.requires_grad_(False)
  return len(z),np.mean(log[:30]),np.mean(log[-30:])
if __name__=='__main__':
  name,rounds,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);torch.set_num_threads(int(sys.argv[4]));torch.manual_seed(int(sys.argv[5]) if len(sys.argv)>5 else 0);t0=time.time();m=load(name)
  for p in m.parameters():p.requires_grad_(False)
  zg,P=metric(m);bz,bu,bx=broad(m,4000);cart=cart_head(bz,bx);pl=Planner(m,zg,P,cart)
  hang=torch.zeros(1,3,6);hang[...,1:3]=math.pi;z0=m.encode(render(hang))[:,-1];D=[];V=None
  say('scale: near-distance hanging %.1f, latent distance %.2f'%(pl.near(z0).item(),(z0-zg).pow(2).mean().item()))
  t=time.time();pl.solve(z0.expand(64,-1),torch.randn(64,N),3,.1);say('one planning sweep %.2fs'%((time.time()-t)/4))
  best=1e9
  for k in range(rounds):
    k1=torch.randn(48,N//5+2)*.9;new=nn.functional.interpolate(k1[:,None],size=N,mode='linear')[:,0]
    if V is None:cand,it=new,150
    else:cand,it=torch.cat([V,V+.15*torch.randn_like(V),new[:24]]),90
    W_,c,zT=pl.solve(z0.expand(len(cand),-1),cand,it,.1);o=c.argsort();V=W_[o[:12]]
    Z,A,L,b,Q,S=attempt(pl,V[:6],24,1.0,4,k,N+10);D.append((Z,A,L));q=Q[:,20:].amin(1)
    say(f'round {k}: planned cost {c[o[0]].item():.2f}, imagined end near-distance {pl.near(zT[o[:6]]).median().item():.1f} | real: near-distance best {b.min().item():.1f} median {b.median().item():.1f}, angle+4*rate score best {q.min().item():.0f} median {q.median().item():.0f}, on rail {(L==N+10).float().mean().item():.2f} | {time.time()-t0:.0f}s')
    torch.save(dict(f=m.f.state_dict(),V=V,zg=zg,P=P,b=b),f'swing_{name}_{N}.pt')
    say('  refit',refit(m,(bz,bu),D,P,zg,700))
