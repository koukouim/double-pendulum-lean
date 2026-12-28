# 抵抗 0.05 の振子で，雑音と初期角度を変えて 全体の流れを試す（引き継ぎのあとに倒れた回数，何回目で立ったか，本当の値が残ったか）
import sys
from relearn_demo import *
a,b=int(sys.argv[1]),int(sys.argv[2]);out=[]
for w in range(a,b):
  r=np.random.default_rng(3000+w);c=np.array([.05,.05]);o=story(c,3000+w);t=np.array([1,.4,.2,*c]);kept=True
  for x in o:
    if 'after' in x:kept&=all(lo-1e-7<=np.dot(v[0],t)<=hi+1e-7 for (lo,hi),v in zip(x['after'][1],CAND))
  out.append(dict(c=c.tolist(),n=len(o),on=o[-1]['on'],ok=o[-1]['ok'],kept=bool(kept),first=bool(o[0].get('after',(False,))[0]),est=np.abs(o[1]['est'][[0,1,2,5,6]]/np.array([1,.4,.5,*c])-1).tolist() if len(o)>1 else None,width=(o[0]['after'][1][4:]).tolist() if 'after' in o[0] else None));print(w,out[-1],flush=True)
json.dump(out,open(f'relearn_stats_{a}.json','w'))
