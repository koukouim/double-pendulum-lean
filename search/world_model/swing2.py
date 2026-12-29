"""Swing-up, version 2: closeness to the goal is measured in the picture: where the centre of each colour (cart, lower rod, upper rod)
is now and was two frames ago, compared with the upright picture. A small head reads these from the latent; its labels come from images."""
import sys,math,time,numpy as np,torch
from torch import nn
from pend import step,render,sample
from train import load
from check import goal
from dream import metric
from swing import refit,wrap,say
import swing
def centres(I): # ...,3,N,N -> cart x, lower rod x,y, upper rod x,y (metres in the picture)
  N=I.shape[-1];g=-1.2+(torch.arange(N)+.5)*2.4/N;w=I.sum((-1,-2)).clamp(min=1e-3);x=(I.sum(-2)@g)/w;y=-(I.sum(-1)@g)/w;return torch.stack([x[...,0],x[...,1],y[...,1],x[...,2],y[...,2]],-1)
@torch.no_grad()
def broad(m,n,near=.3):
  Z,A,C=[],[],[]
  for i in range(0,n,250):S,a=sample(250,14,near,'cpu');I=render(S);c=centres(I);Z.append(m.encode(I));A.append(a[:,2:]);C.append(torch.cat([c[:,2:],(c[:,2:]-c[:,:-2])/.08],-1))
  return torch.cat(Z),torch.cat(A),torch.cat(C)
def head(Z,C,steps=5000):
  z=Z.reshape(-1,Z.shape[-1]);c=C.reshape(-1,10);mu,sd=c.mean(0),c.std(0);h=nn.Sequential(nn.Linear(z.shape[1],256),nn.SiLU(),nn.Linear(256,256),nn.SiLU(),nn.Linear(256,10));o=torch.optim.Adam(h.parameters(),2e-3)
  for n in range(steps):
    for g in o.param_groups:g['lr']=2e-3*(.5+.5*math.cos(math.pi*n/steps))+1e-6
    i=torch.randint(len(z),(512,));l=(h(z[i])-(c[i]-mu)/sd).pow(2).mean();o.zero_grad();l.backward();o.step()
  for p in h.parameters():p.requires_grad_(False)
  e=((h(z[:20000])*sd+mu)-c[:20000]).pow(2).mean(0).sqrt();say('centre read-out rms: position (cm)',(e[:5]*100).numpy().round(1),'speed (m/s)',e[5:].numpy().round(2));return lambda z:h(z)*sd+mu
class Planner:
  UM=18.
  def __init__(s,m,h):s.m,s.h=m,h;s.g=torch.tensor([0,0,.25,0,.75]);s.wp=torch.tensor([.5,2.,2.,3.,3.]);s.wv=torch.tensor([.02,.1,.1,.15,.15])
  def gap(s,z):c=s.h(z);return ((c[...,:5]-s.g).pow(2)*s.wp).sum(-1)+(c[...,5:].pow(2)*s.wv).sum(-1)
  def run(s,z0,V):
    z=z0;U=s.UM*torch.tanh(V);G=[];X=[]
    for t in range(V.shape[1]):z=s.m.pred(z,U[:,t]);c=s.h(z);G.append(((c[...,:5]-s.g).pow(2)*s.wp).sum(-1)+(c[...,5:].pow(2)*s.wv).sum(-1));X.append(c[...,0])
    return torch.stack(G,1),torch.stack(X,1),U
  def cost(s,z0,V):
    G,X,U=s.run(z0,V);N=V.shape[1];w=torch.full((N,),.003);w[-8:]=1.;return (w*(G+.3*torch.log1p(G/.02)*(w>.5))).sum(1)+20*torch.relu(X.abs()-.75).pow(2).sum(1)+.0002*U.pow(2).mean(1)*5+.0002*(U[:,1:]-U[:,:-1]).pow(2).mean(1),G
  def solve(s,z0,V,iters,lr):
    V=V.clone().requires_grad_();o=torch.optim.Adam([V],lr)
    for i in range(iters):
      for g in o.param_groups:g['lr']=lr*(1-.8*i/iters)
      c,_=s.cost(z0,V);o.zero_grad();c.nan_to_num(1e3).sum().backward();V.grad.nan_to_num_(0);n=V.grad.flatten(1).norm(dim=1,keepdim=True);V.grad.div_(n.clamp(min=1.));o.step()
    with torch.no_grad():c,G=s.cost(z0,V)
    return V.detach(),c,G[:,-4:].mean(1)
def attempt(pl,V0,n,noise,iters,seed,N,tail=12):
  g=torch.Generator().manual_seed(seed);r=lambda *s:torch.randn(*s,generator=g,dtype=torch.double);m=pl.m
  x=r(n,6)*torch.tensor([.02,.03,.03,.02,.05,.05],dtype=torch.double);x[:,1:3]+=math.pi;H=[render(x.float())]*3;V=V0[torch.arange(n)%len(V0)].clone()+.02*r(n,V0.shape[1]).float()
  Z,A,Q,S,B=[],[],[],[],[];T=N+tail;L=torch.full((n,),T);ok=torch.ones(n,dtype=torch.bool)
  for t in range(T):
    with torch.no_grad():z=m.encode(torch.stack(H[-3:],1))[:,-1];B.append(pl.gap(z))
    V,c,_=pl.solve(z,V,iters,.05);u=(pl.UM*torch.tanh(V[:,0])+noise*r(n).float()).clamp(-20,20);V=V[:,1:] if V.shape[1]>16 else torch.cat([V[:,1:],V[:,-1:]*0],1)
    Z.append(z);A.append(u);S.append(x.clone());Q.append(wrap(x[:,1:3]).abs().amax(1)*57.3+4*x[:,4:].abs().amax(1));x=step(x,u.double());bad=ok&(x[:,0].abs()>1.1);L[bad]=t+1;ok&=~bad;x[~ok]=0;x[~ok,1:3]=math.pi;H=[*H[-2:],render(x.float())]
  return [torch.stack(v,1) for v in(Z,A,Q,S,B)]+[L]
if __name__=='__main__':
  name,rounds,N,th=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]);torch.set_num_threads(th);torch.manual_seed(int(sys.argv[5]) if len(sys.argv)>5 else 0);t0=time.time();m=load(name)
  if len(sys.argv)>6:m.f.load_state_dict(torch.load(sys.argv[6])['f'])
  for p in m.parameters():p.requires_grad_(False)
  zg,P=metric(m);bz,bu,bc=broad(m,5000);h=head(bz,bc);pl=Planner(m,h);hang=torch.zeros(1,3,6);hang[...,1:3]=math.pi;z0=m.encode(render(hang))[:,-1];D=[];V=None;best=1e9
  say('gap: hanging %.2f, upright %.4f'%(pl.gap(z0).item(),pl.gap(zg[None]).item()))
  for k in range(rounds):
    new=nn.functional.interpolate(torch.randn(64,1,N//5+2)*.9,size=N,mode='linear')[:,0]
    cand,it=(new,250) if V is None else (torch.cat([V,V+.15*torch.randn_like(V),new[:24]]),120)
    W_,c,G=pl.solve(z0.expand(len(cand),-1),cand,it,.1);o=c.argsort();V=W_[o[:12]]
    Z,A,Q,S,B,L=attempt(pl,V[:6],24,.6,4,k,N);D.append((Z,A,L));q=Q[:,20:].amin(1);b=B[:,20:].amin(1)
    say(f'round {k}: imagined end gap best {G[o[0]].item():.3f} median6 {G[o[:6]].median().item():.3f} | real gap best {b.min().item():.3f} median {b.median().item():.3f}; score angle+4*rate best {q.min().item():.0f} median {q.median().item():.0f}, under 15: {(q<15).float().mean().item():.2f}, on rail {(L==Z.shape[1]).float().mean().item():.2f} | {time.time()-t0:.0f}s')
    if q.median()<best:best=q.median().item();torch.save(dict(f=m.f.state_dict(),V=V,D=D,zg=zg,P=P),f'swing2_{name}.pt')
    say('  refit',refit(m,(bz,bu),D,P,zg,700))
