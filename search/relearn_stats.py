# 記事の数字: (a) 抵抗の大きさと第 4 回の制御則 (b) 抵抗 0.05 で 100 通り (c) 抵抗を変えた 40 通り。python relearn_stats.py a|b|c
import warnings;warnings.filterwarnings('ignore')
from multiprocessing import Pool
from relearn_demo import *
def a(c):
  p=np.array([1,.4,.5,c,c]);r=[]
  for phi in(NOM5,p):
    k=controller(phi)
    if k is None:r.append(None);continue
    H,ok=simulate(k,X0,p,12.);r.append((bool(np.abs(H[-1,1:7]).max()<.05),round(H[-1,0],2),round(float(abs(H[:,1]).max()),3),round(float(abs(H[:,7]).max()),2),round(k.V0,2),k.fail))
  return c,r
def extra(o):  # 2 回目の、計算が解けなかった時刻・続いた回数、力が上限に達した時間、残った候補の幅
  h=o['H'];bad=~np.isfinite(h[:,8]);run=m=0
  for b in bad:run=run+1 if b else 0;m=max(m,run)
  return dict(badt=h[bad,0].round(2).tolist(),badrun=m,sat=float((abs(h[:,7])>19.999).sum()*DT),L=o['L'].tolist() if 'L' in o else None)
def one(w,p,guard):
  o=story(p,w,guard=guard);t=v5(p);kept=all(((q['after'][:,0]<=t+1e-7)&(q['after'][:,1]>=t-1e-7)).all() for q in o if q and 'after' in q);l=o[-1];r=dict(w=w,p=np.round(p,4).tolist(),n=len(o),ok=bool(l and l['ok']),plan=l is not None,first=o[0]['ok'],kept=kept)
  if 'after' in o[0]:r|=dict(inside1=inside(o[0]['after']),after1=o[0]['after'].tolist(),tfail=len(o[0]['H'])*DT)
  if len(o)>1 and o[1]:r|=dict(err=np.abs(v5(o[1]['phi'])/t-1).tolist(),phi=o[1]['phi'].tolist(),second=o[1]['ok'],cart=float(abs(o[1]['H'][:,1]).max()),F=float(abs(o[1]['H'][:,7]).max()),nofit=o[1]['fail'],sure=l and l['sure'],**extra(o[1]))
  return r
def b(w):return one(1000+w,AFTER,True)
def c(w):q=np.random.default_rng(7000+w).uniform(.02,.06,2);return one(2000+w,np.array([1,.4,.5,*q]),False)
if __name__=='__main__':
  m=sys.argv[1];J=dict(a=[0,.01,.02,.03,.04,.05,.06],b=range(100),c=range(40))[m];R=[]
  with Pool(2) as P:
    for r in P.imap(globals()[m],J):R.append(r);print(r,flush=True)
  json.dump(R,open(f'relearn_stats_{m}.json','w'))
