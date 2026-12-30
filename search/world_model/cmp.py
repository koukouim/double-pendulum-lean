import torch,json;from verify import *
torch.set_num_threads(2);R={}
for n in('mix1_90','mix3'):
  m,pi=get(n);R[n]={d:run(lambda I,x:pi(m.encode(I)[:,-1]),d,200,20.,777) for d in(1,3,5)};print(n,R[n],flush=True)
json.dump(R,open('cmp.json','w'))
