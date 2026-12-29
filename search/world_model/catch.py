"""Whole run: hang -> plan in the world model -> hand over to the hold controller learned in imagination. Hand-over is decided from the picture only."""
import sys,math,torch,numpy as np,time
from swing2 import *
from loop import Pi
def hold_of(name):
  m=load(name);q=torch.load(name+'_hold.pt');m.f.load_state_dict(q['f']);pi=Pi(q['zg'],q['P']);pi.n.load_state_dict(q['pi'])
  for p in [*m.parameters(),*pi.parameters()]:p.requires_grad_(False)
  return lambda I:pi(m.encode(I)[:,-1])
def full(pl,hold,V0,n,thr,N,T,seed,iters=6,noise=0.,film=None,imag=8):
  g=torch.Generator().manual_seed(seed);r=lambda *s:torch.randn(*s,generator=g,dtype=torch.double);m=pl.m
  x=r(n,6)*torch.tensor([.02,.03,.03,.02,.05,.05],dtype=torch.double);x[:,1:3]+=math.pi;H=[render(x.float())]*3;V=V0[torch.arange(n)%len(V0)].clone();ok=torch.ones(n,dtype=torch.bool);on=torch.full((n,),-1);hq=torch.full((n,),float('nan'));up=torch.zeros(n);X=[]
  for t in range(round(T/.04)):
    I=torch.stack(H[-3:],1)
    with torch.no_grad():z=m.encode(I)[:,-1];gap=pl.gap(z);uh=hold(I)
    new=(on<0)&(gap<thr)&(t>20);on[new]=t;a=wrap(x[:,1:3]).abs().amax(1)*57.3;hq[new]=(a+4*x[:,4:].abs().amax(1))[new].float()
    if (on<0).any() and t<N+40:V,c,_=pl.solve(z,V,iters,.05);u=pl.UM*torch.tanh(V[:,0]);V=V[:,1:] if V.shape[1]>16 else torch.cat([V[:,1:],V[:,-1:]*0],1)
    else:u=torch.zeros(n)
    u=torch.where(on>=0,uh,u).clamp(-20,20);X.append(x.clone());x=step(x,u.double());ok&=x[:,0].abs()<=1.1;x[~ok]=0;x[~ok,1:3]=math.pi;up=torch.where(wrap(x[:,1:3]).abs().amax(1)*57.3<20,up+.04,torch.zeros(n));H=[*H[-2:],render(x.float())]
  return ok,on,hq,up,torch.stack(X,1)
def setup(name,ck):
  q=torch.load(ck);torch.manual_seed(0);m=load(name)
  for p in m.parameters():p.requires_grad_(False)
  Z,U,C=broad(m,4000);h=head(Z,C);m.f.load_state_dict(q['f']);return Planner(m,h),q
if __name__=='__main__':
  ck=sys.argv[1];pl,q=setup('mix3',ck);torch.set_num_threads(2)
  for hn in('near3','mix3'):
    for thr in(.05,.1,.2):
      ok,on,hq,up,_=full(pl,hold_of(hn),q['V'][:6],24,thr,q['V'].shape[1],7.,123);s=(up>=2.)
      say(hn,'thr',thr,'handed over %.2f'%(on>=0).float().mean().item(),'state score at hand-over',hq.nanmedian().item(),'upright for the last 2 s: %.2f'%s.float().mean().item(),'on rail %.2f'%ok.float().mean().item())
