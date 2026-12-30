import catch,torch,math,numpy as np
from swing2 import *
from check import true_lqr
torch.set_num_threads(2);pl,q=catch.setup('mix3','swing2_mix3.pt');K=torch.tensor(true_lqr());N=q['V'].shape[1];st=[];gp=[];sc=[]
import os
if not os.path.exists('arrivals.pt'):
  for s in range(3):
    Z,A,Q,S,B,L=attempt(pl,q['V'][:6],32,0.,8,900+s,N,tail=6)
    for i in range(32):
      for t in range(22,int(L[i])):
        if B[i,t]<.3:st.append(S[i,t-2:t+1]);gp.append(B[i,t].item());sc.append(Q[i,t].item())
  torch.save((torch.stack(st),np.array(gp),np.array(sc)),'arrivals.pt')
st,gp,sc=torch.load('arrivals.pt',weights_only=False)
def hold(ctrl,X,T=125):
  x=X[:,2].clone();x[:,1:3]=wrap(x[:,1:3]);H=[render(X[:,j].float()) for j in range(3)];ok=torch.ones(len(x),dtype=torch.bool)
  for t in range(T):
    with torch.no_grad():u=ctrl(torch.stack(H[-3:],1),x).double().clamp(-20,20)
    x=step(x,u);ok&=(x[:,1:3].abs().amax(1)<.8)&(x[:,0].abs()<1.1);x[~ok]=0;H=[*H[-2:],render(x.float())]
  return ok.numpy()
R={'known LQR, true state (diagnostic)':hold(lambda I,x:-x@K,st)}
for n in('near3','mix3'):R[n+' hold']=hold((lambda c:lambda I,x:c(I))(catch.hold_of(n)),st)
for a,b in((0,.02),(.02,.05),(.05,.1),(.1,.2),(.2,.3)):
  s=(gp>=a)&(gp<b);print('gap',a,b,'n',s.sum(),'score median %.0f'%(np.median(sc[s]) if s.any() else 0),{k:round(float(v[s].mean()),2) for k,v in R.items()} if s.any() else '')
