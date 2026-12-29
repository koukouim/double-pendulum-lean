# 学び直した制御則（推定値 φ^ で解いた HJB）が新しい検査に通るか、第 4 回の制御則が抵抗のある振子で古い検査に通るかを、範囲の中の乱数の点で確かめる（数値計算。証明ではない）
import sys,itertools,warnings;warnings.filterwarnings('ignore')
from multiprocessing import Pool
from relearn_demo import *
PO=np.array(json.load(open('hjb.json'))['P'],float)/1000
CORN=np.array([(r,m,n/m,c,d) for r,m,n,c,d in itertools.product(*zip(CLO,CHI))]);QC=lambda y:float(STC(y))
V=lambda P,y:eta(y)@P@eta(y);dV=lambda P,y:2*np.r_[1,np.cos(y[1:3]),1,1,1]*(P@eta(y))
def pts(r,n,P,C):  # 半分は範囲の境界のすぐ内側、半分は内部
  cc=np.linalg.cholesky(P)
  for i in range(n):
    y=r.normal(size=6);y*=(1. if i%2 else r.uniform()**(1/6))/np.linalg.norm(y);e=np.linalg.solve(cc.T,y)*np.sqrt(C)*.9999;yield np.r_[e[0],np.arcsin(e[1:3]),e[3:]]
def law(phi,y):
  c=Ctl(phi);S0=np.zeros((12,c.M+1));A=c.solve(S0,y) or c.to(S0,np.zeros(6),phi,y,phi);return np.nan if A is None else c.u(y,A[0][6:,0])
def rnd(r,n):v=r.uniform(CLO,CHI,(n,5));v[:,2]/=v[:,1];return v
def new(a):  # 候補の角 32 通りと、内側の乱数 32 通り。20 ms 保つ間も調べる
  seed,n,phis=a;r=np.random.default_rng(seed);R=[]
  for i,y in enumerate(pts(r,n,PN,CN)):
    u=law(phis[i%len(phis)],y);v=V(PN,y);g=dV(PN,y);ps=np.vstack([CORN,rnd(r,32)]);m0=max((g@field(y,u,p)+QC(y))/v for p in ps);w=-np.inf;e=0
    for p in ps:
      x=y
      for k in range(5):x=rk(x,u,p,.004);w=max(w,(dV(PN,x)@field(x,u,p)+QC(x))/v)
      e=max(e,V(PN,x)/v)
    R.append([m0,w,e,abs(u),m0*v,w*v,v])
  return R
def old(a):
  seed,n,c=a;r=np.random.default_rng(seed);R=[];p=np.array([1,.4,.5,c,c])
  for y in pts(r,n,PO,9.):u=law(NOM5,y);R.append([(dV(PO,y)@field(y,u,p)+QC(y))/V(PO,y),dV(PO,y)@field(y,u,p)])
  return R
if __name__=='__main__':
  n=int(sys.argv[1]);phis=np.array([q['phi'] for q in json.load(open('relearn_stats_b.json')) if 'phi' in q]) if len(sys.argv)<3 else np.array([AFTER])
  with Pool(2) as P:
    for c in(0,.01,.05):R=np.array(sum(P.map(old,[(s,n//8,c) for s in range(8)]),[]));print('古い検査 抵抗',c,'落ちた点',(R[:,0]>0).sum(),'/',len(R),'Vh が増えた点',(R[:,1]>0).sum(),flush=True)
    R=np.array(sum(P.map(new,[(s,n//8,phis) for s in range(8)]),[]))
  print('新しい検査: 点',len(R),'使った推定値',len(phis),'解けず',np.isnan(R[:,3]).sum(),'落ちた点',(R[:,0]>0).sum(),'最大',np.nanmax(R[:,0]),'20 ms の途中で外れた点',(R[:,1]>0).sum(),'20 ms 後の Vn/最初',R[:,2].max(),'力',np.nanmax(R[:,3]))
  print('検査の左辺の最大（Vn で割らない）',R[:,4].max(),'保持中に外れた点の (左辺/Vn, 左辺, Vn)',R[R[:,1]>0][:,[1,5,6]].tolist(),'保持中の 2 番目',np.sort(R[:,1])[-3:])
