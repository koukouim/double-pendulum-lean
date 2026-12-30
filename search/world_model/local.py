"""Hold the pendulum with the world model alone. Uses images + forces of clips that start near upright; no true state, no known physics."""
import sys,math,time,numpy as np,torch
from pend import step,render
from train import load
from check import balance,riccati,goal
torch.manual_seed(1)
@torch.no_grad()
def clips(m,n,sc,T=6):
  s=torch.randn(n,6)*torch.tensor([.15,.035,.035,.15,.15,.15])*sc*torch.exp(torch.rand(n,1)*1.5-1.0);S=[s];A=[]
  for _ in range(T-1):u=(8*sc*torch.randn(n)).clamp(-20,20);s=step(s,u,4);S.append(s);A.append(u)
  I=render(torch.stack(S,1));return torch.cat([m.encode(I[i:i+250]) for i in range(0,n,250)]),torch.stack(A,1)[:,2:]
def reduced(m,sc,r,n=4000):
  zg=goal(m,'cpu');Z,A=clips(m,n,sc);X=(Z-zg).reshape(-1,m.d).double().numpy();mu=X.mean(0)*0;w,V=np.linalg.eigh(X.T@X/len(X));w,V=w[::-1],V[:,::-1];P=V[:,:r]/np.sqrt(w[:r])  # whitened coordinates
  q=(Z-zg).double().numpy()@P;a=A.double().numpy();F=np.c_[q[:,:-1].reshape(-1,r),a.reshape(-1),np.ones(a.size)];Y=q[:,1:].reshape(-1,r);M=np.linalg.lstsq(F,Y,rcond=None)[0].T;res=1-((Y-F@M.T)**2).mean(0)/Y.var(0)
  return zg,P,M[:,:r],M[:,r:r+1],w,res
if __name__=='__main__':
  for name in sys.argv[1:]:
    m=load(name)
    for sc in(1.,.5):
      for r in(6,8,10,14):
        zg,P,A,B,w,res=reduced(m,sc,r)
        if r==6:print(name,'spread of latent near upright, share by direction',np.round(w[:12]/w.sum(),4))
        out=[]
        for R in(.003,.03,.3):
          K=riccati(A,B,np.eye(r),np.array([[R]]));KK=torch.tensor(P@K,dtype=torch.float32);c=lambda I,x=None:-(m.encode(I)[:,-1]-zg)@KK
          out.append((R,*[tuple(round(v,2) for v in balance(c,d)) for d in(1,3)]))
        print(name,'scale',sc,'dims',r,'fit R2 min %.3f'%res.min(),out,flush=True)
