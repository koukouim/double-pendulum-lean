"""Independent check: fresh start angles (never used to pick the controller), no exploration noise; the stopwatch uses the true state."""
import sys,math,torch
from train import load
from pend import step,render,DT
from loop import Pi
from check import true_lqr
def get(name):
  m=load(name);q=torch.load(name+'_hold.pt');m.f.load_state_dict(q['f']);pi=Pi(q['zg'],q['P']);pi.n.load_state_dict(q['pi']);return m,pi
@torch.no_grad()
def run(ctrl,deg,n,T,seed):
  g=torch.Generator().manual_seed(seed);x=torch.zeros(n,6,dtype=torch.double);x[:,1:3]=(torch.rand(n,2,generator=g,dtype=torch.double)*2-1)*math.radians(deg);H=[render(x.float())]*3;ok=torch.ones(n,dtype=torch.bool);end=torch.full((n,),T);why=[0,0];big=torch.zeros(n)
  for t in range(round(T/DT)):
    u=ctrl(torch.stack(H[-3:],1),x).double().clamp(-20,20);x=step(x,u);a=x[:,1:3].abs().amax(1)>.8;c=(x[:,0].abs()>1)&~a;bad=ok&(a|c);why[0]+=int((ok&a).sum());why[1]+=int((ok&c).sum());end[bad]=t*DT;ok&=~bad;x[~ok]=0
    if t*DT>T-2:big=torch.maximum(big,torch.where(ok,x[:,1:3].abs().amax(1).float(),torch.zeros(n)))
    H=[*H[-2:],render(x.float())]
  return dict(ok10=(end>=10).float().mean().item(),held_all=ok.float().mean().item(),fell=why[0],cart_edge=why[1],sway_deg=round(math.degrees(big[ok].median().item()),2) if ok.any() else None)
if __name__=='__main__':
  m,pi=get(sys.argv[1]);K=torch.tensor(true_lqr())
  for d in(1,3,5):print(d,'deg, 200 starts, 20 s | world model only',run(lambda I,x:pi(m.encode(I)[:,-1]),d,200,20.,777),'| known LQR, true state',run(lambda I,x:-x@K,d,200,20.,777),flush=True)
