"""Learn to hold the pendulum purely inside the world model: roll the latent forward, back-propagate the distance to the upright picture."""
import sys,math,time,numpy as np,torch
from torch import nn
from train import load
from check import balance,goal
from local import clips
def metric(m,r=12):
  zg=goal(m,'cpu');Z,_=clips(m,3000,1.);X=(Z-zg).reshape(-1,m.d).double();w,V=torch.linalg.eigh(X.T@X/len(X));return zg,(V[:,-r:]/w[-r:].sqrt()).float()
def practise(m,H=16,steps=2500,lam=.002,log=print,scales=(.3,1.,2.,3.),seed=0):
  for p in m.parameters():p.requires_grad_(False)
  zg,P=metric(m);Z=torch.cat([clips(m,3000,s)[0].reshape(-1,m.d) for s in scales]);torch.manual_seed(seed)
  pi=nn.Sequential(nn.Linear(P.shape[1],128),nn.SiLU(),nn.Linear(128,128),nn.SiLU(),nn.Linear(128,1));nn.init.zeros_(pi[-1].weight);nn.init.zeros_(pi[-1].bias)
  act=lambda z:20*torch.tanh(pi(((z-zg)@P).clamp(-30,30))[...,0]);o=torch.optim.Adam(pi.parameters(),2e-3);t0=time.time()
  for n in range(steps):
    for g in o.param_groups:g['lr']=2e-3*(.5+.5*math.cos(math.pi*n/steps))+1e-5
    z=Z[torch.randint(len(Z),(256,))];c=0
    for t in range(H):
      u=act(z);z=m.pred(z,u);d=((z-zg)@P).pow(2).mean(-1);c=c+torch.log1p(d)*(1 if t<H-1 else 4)+lam*u.pow(2)
    l=c.mean()/H;o.zero_grad();l.backward();nn.utils.clip_grad_norm_(pi.parameters(),1.);o.step()
    if n%500==0 or n==steps-1:log(f'  practice {n}: cost {l.item():.3f}, final distance {d.median().item():.3f}, {time.time()-t0:.0f}s')
  return act,pi
if __name__=='__main__':
  for name in sys.argv[1:]:
    m=load(name)
    for H in(10,20):
      act,_=practise(m,H);c=lambda I,x=None:act(m.encode(I)[:,-1]).detach()
      print(name,'imagined practice, H',H,[(d,*[round(v,2) for v in balance(c,d)]) for d in(1,3,5)],flush=True)
