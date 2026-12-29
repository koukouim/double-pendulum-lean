# 1 本の制御則が、Lean の検査 Vh' f(x,u) + stateCost <= 0 に通るかを、範囲 Vh<9 の中の乱数の点で確かめる（数値計算。証明ではない）
import sys
from multiprocessing import Pool
from hjb_char import *
def part(a):
  seed,n=a;r=np.random.default_rng(seed);h=make();cc=np.linalg.cholesky(P);c=Char(8.,120);R=[]
  for i in range(n):  # 半分は範囲の境界のすぐ内側、半分は内部
    y=r.normal(size=6);y*=(1. if i%2 else r.uniform()**(1/6))/np.linalg.norm(y);e=np.linalg.solve(cc.T,y)*np.sqrt(C)*.9999;q=np.r_[e[0],np.arcsin(e[1:3]),e[3:]]
    c.w=np.zeros((12,c.M+1));w=c.V(q)
    if np.isnan(w[0]):R.append([np.nan]*3);continue
    v=c.u(q,w[1]);R.append([(h.gin(q)@ff(q,v)+float(h.l(q,0.)))/h.Vin(q),(h.gin(q)@ff(q,v)+float(h.l(q,v)))/h.Vin(q),abs(v)])
  return R
def hold(seed=11,n=1000):  # 力を 20 ms 保つ間（2 ms ごと）も検査に通るか
  h=make();r=np.random.default_rng(seed);cc=np.linalg.cholesky(P);c=Char(8.,120);W=[];E=[]
  for i in range(n):
    y=r.normal(size=6);y*=(1. if i%2 else r.uniform()**(1/6))/np.linalg.norm(y);e=np.linalg.solve(cc.T,y)*np.sqrt(C)*.9999;q=np.r_[e[0],np.arcsin(e[1:3]),e[3:]]
    c.w=np.zeros((12,c.M+1));v=c.u(q,c.V(q)[1]);v0=h.Vin(q);m=-np.inf
    for k in range(11):
      m=max(m,(h.gin(q)@ff(q,v)+float(h.l(q,0.)))/v0)
      if k<10:q=rk(q,v,.002)
    W.append(m);E.append(h.Vin(q)/v0)
  return np.array(W),np.array(E)
if __name__=='__main__':
  n=int(sys.argv[1]) if len(sys.argv)>1 else 2000
  with Pool(2) as p:R=np.array(sum(p.map(part,[(s,n//8) for s in range(8)]),[]))
  print('点の数',len(R),'解けなかった点',np.isnan(R[:,0]).sum(),'検査の左辺/Vh の最大',np.nanmax(R[:,0]),'（u^2 も含めた場合',np.nanmax(R[:,1]),'）力の最大',np.nanmax(R[:,2]))
  W,E=hold();print('20 ms の途中で検査から外れた点',(W>0).sum(),'/',len(W),'  20 ms 後の Vh/最初の Vh の最大',E.max())
