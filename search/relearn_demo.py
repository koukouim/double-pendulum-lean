# 抵抗が加わった振子の、失敗 -> 学習 -> 同じ作り方で制御則を作り直す -> もう一度。全体のシミュレーション
import sys,time,itertools
from relearn_learn import *
D_=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'relearn.json')));PN=np.array(D_['P'],float)/1000;CN=float(D_['C']);AFTER=np.array([1,.4,.5,.05,.05])
CLO,CHI=np.array([.995,.394,.196,.04,.04]),np.array([1.005,.406,.204,.06,.06])   # 保証の対象 Cand（ρ, μ, μν, c1, c2）
eta=lambda y:np.r_[y[0],np.sin(y[1:3]),y[3:]]
def Vn(y):return eta(y)@PN@eta(y)
ERR=np.sqrt(max((s*NB)@PN@(s*NB) for s in np.array(list(itertools.product((-1,1),repeat=6)))));LINE=(np.sqrt(CN)-ERR)**2   # 測定値で LINE 未満なら、本当の状態で Vn<6
v5=lambda p:np.array([p[0],p[1],p[1]*p[2],p[3],p[4]])
def remain(rows):A,b=norm(rows);return np.array([(-bound(A,b,-v),bound(A,b,v)) for v in np.eye(5)])
inside=lambda L:bool((L[:,0]>=CLO).all() and (L[:,1]<=CHI).all())
def attempt(phi,x0,p,rng,T=8.):
  """phi を信じて作った制御則で 1 回試す。戻り値: 記録 H, 立てたか, 測定 Y, 力 U"""
  y0=x0+rng.uniform(-NB,NB);c=controller(phi,y0)
  if c is None:return None
  H,_=simulate(c,x0,p,T,NB,rng);n=len(H)-1 if np.isnan(H[-1,8]) and H[-1,7]==0 else len(H);full=n==round(T/DT)
  Y=H[:,9:15].copy();U=H[:n,7]
  if not full:Y[-1]+=rng.uniform(-NB,NB)
  else:U=U[:-1]
  ok=bool(full and np.abs(H[-50:,2:4]).max()<np.radians(2) and np.abs(H[-50:,1]).max()<.1);return dict(H=H,ok=ok,Y=Y,U=U,V0=c.V0,fail=c.fail,phi=np.array(phi))
def start(rng):return np.r_[0,np.pi+np.radians(rng.uniform(-1,1,2)),0,0,0]
def story(p,seed,tries=6,guard=True):
  rng=np.random.default_rng(seed);est=NOM5.copy();data=[];rows=[];out=[]
  for t in range(tries):
    o=attempt(est,start(rng),p,rng)
    if o is None:out.append(None);break
    out.append(o);Y,U=o['Y'],o['U'];o['sure']=None
    if guard and t and o['ok']:  # 立てた回: 残った候補が保証の対象に入り、Vn<6 になる最初の時刻（0.2 秒ごとに調べる）
      for k in range(100,len(U),10):
        if Vn(Y[k])<LINE:
          L=remain(rows+[candidates(Y[:k+1],U[:k])])
          if inside(L):o['sure']=k*DT;o['L']=L;break
    if o['ok'] and (t==0 or not guard or o['sure'] is not None):break
    m=min(len(U),225);rows.append(candidates(Y[:m+1],U[:m]));data.append((Y[:m+1],U[:m]));o['after']=remain(rows);est=fit(data,est)
  return out
if __name__=='__main__':
  print('測定誤差の分',ERR,'判定の線',LINE)
  for sd in(1,2,3):
    t0=time.time();print('---',sd)
    for i,o in enumerate(story(AFTER,sd)):
      if o is None:print('計画なし');break
      H=o['H'];print(i+1,'立てた',o['ok'],'終わり',round(len(H)*DT,2),'台車',abs(H[:,1]).max().round(3),'力',abs(H[:,7]).max().round(2),'V0',round(o['V0'],2),'推定',o['phi'].round(4),'未収束',o['fail'],'保証',o['sure']);print('   残った候補',(o.get('L',o.get('after'))).round(4).tolist())
    print(time.time()-t0,flush=True)
