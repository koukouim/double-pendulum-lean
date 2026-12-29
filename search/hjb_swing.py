# 成功率の表（V は hjb_char.py の特性方程式から求める）。初期角度のずれ、質量とモータの力の誤差。使い方: python hjb_swing.py [回数]
import sys
from multiprocessing import Pool
from hjb_char import *
def plant(p):  # 台車, おもり 2 個, 力の倍率
  M0,m1,m2,kF=p;L=.5;m=m1+m2
  def fp(x,uu):
    a,b_,al,be=x[1],x[2],x[4],x[5];c1,s1,c2,s2,cd,sd=np.cos(a),np.sin(a),np.cos(b_),np.sin(b_),np.cos(a-b_),np.sin(a-b_)
    M=np.array([[M0+m,m*L*c1,m2*L*c2],[m*L*c1,m*L*L,m2*L*L*cd],[m2*L*c2,m2*L*L*cd,m2*L*L]]);r=np.array([kF*uu+m*L*al**2*s1+m2*L*be**2*s2,m*G*L*s1-m2*L*L*be**2*sd,m2*G*L*s2+m2*L*L*al**2*sd]);return np.r_[x[3:],np.linalg.solve(M,r)]
  def st(x,uu,dt):a=fp(x,uu);b=fp(x+dt/2*a,uu);c=fp(x+dt/2*b,uu);d=fp(x+dt*c,uu);return x+dt/6*(a+2*b+2*c+d)
  st.f=fp;return st
NOM=(1,.2,.2,1);q=np.array([.1,.7,-2.,.3,1.2,-3.]);assert abs(plant(NOM).f(q,4.)-ff(q,4.)).max()<1e-9
def one(a):
  kind,v,i=a;r=np.random.default_rng(1000+i);y=X0.copy();p=NOM
  if kind=='init':y[1:3]+=np.radians(r.uniform(-v,v,2))
  else:p=tuple(np.array(NOM)*(1+r.uniform(-v,v,4)))
  c=start(y)
  if c.w is None:return dict(kind=kind,v=v,i=i,ok=False,fail=c.fail,cart=0.,u=0.,rise=0.,res=0.,ms=0.)
  H,ok=simulate(c,y,T=12.,plant=plant(p));V=H[np.isfinite(H[:,8]),8]
  return dict(kind=kind,v=v,i=i,ok=bool(ok and abs(H[:,1]).max()<1),fail=c.fail,cart=abs(H[:,1]).max(),u=abs(H[:,7]).max(),rise=np.diff(V).max(),res=np.nanmax(abs(H[:,9])),ms=float(np.median(c.tm)*1e3))
def table(n,procs=2,log=None):
  R=[]
  with Pool(procs) as pool:
    for q in pool.imap_unordered(one,[(k,v,i) for i in range(n) for k,v in(('init',10),('init',20),('par',.05),('par',.15))]):
      R.append({k:(v.item() if hasattr(v,'item') else v) for k,v in q.items()})
      if log:json.dump(R,open(log,'w'))
  return R
if __name__=='__main__':
  R=table(int(sys.argv[1]) if len(sys.argv)>1 else 30)
  for k in(('init',10),('init',20),('par',.05),('par',.15)):
    q=[r for r in R if (r['kind'],r['v'])==k];print(k,'成功',sum(r['ok'] for r in q),'/',len(q),'台車',round(max(r['cart'] for r in q),3),'力',round(max(r['u'] for r in q),2),'Vの最大の増え',round(max(r['rise'] for r in q),4),'収束しなかった回数',sum(r['fail'] for r in q))
