import torch,math,numpy as np
from verify import get
from pend import step,render
torch.set_grad_enabled(False);m,pi=get('near3')
g=np.arange(-5,5.1,1.);A,B=np.meshgrid(g,g,indexing='ij');n=A.size;x=torch.zeros(n,6,dtype=torch.double);x[:,1]=torch.tensor(np.radians(A.ravel()));x[:,2]=torch.tensor(np.radians(B.ravel()));H=[render(x.float())]*3;ok=torch.ones(n,dtype=torch.bool);e=torch.full((n,),10.)
for t in range(250):
  x=step(x,pi(m.encode(torch.stack(H[-3:],1))[:,-1]).double());bad=ok&((x[:,1:3].abs().amax(1)>.8)|(x[:,0].abs()>1));e[bad]=t*.04;ok&=~bad;x[~ok]=0;H=[*H[-2:],render(x.float())]
o=ok.view(len(g),-1).numpy();print('rows: lower rod deg, columns: upper rod deg',g.astype(int))
for a,r in zip(g,o):print('%3d '%a,' '.join('O' if v else '.' for v in r))
d=(A-B).ravel();k=ok.numpy()
for lo,hi in((0,2.1),(2.9,4.1),(4.9,6.1),(6.9,10.1)):
  s=(abs(d)>=lo)&(abs(d)<=hi);print('|difference| %.0f-%.0f deg: held %.2f of %d'%(lo,hi,k[s].mean(),s.sum()))
print('fall times',np.unique(e[~ok].numpy().round(1)))
