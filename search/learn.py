# 質量と力が ±50 % ずれた世界で，失敗 -> 同定 -> 計画し直し を繰り返す。雑音つきの測定だけを使う（第 5 回の準備用の試作。先に swingup.py を実行。例: python learn.py 40 0.5）
import sys,json,time
import swingup as S,numpy as np
from scipy.optimize import least_squares
S0=np.array([1,.2,.2,1.]);SIG=np.array([.002,np.radians(.1),np.radians(.1),.01,.02,.02])
def rat(p):return np.array([p[3]/p[0],(p[1]+p[2])/p[0],p[2]/(p[1]+p[2])])
def par(r):return np.array([1.,r[1]*(1-r[2]),r[1]*r[2],r[0]])   # 台車を 1 kg とみなす（比だけが運動に効く）
def model(p):S.NOM=lambda n:np.array(p,float)
def planw(X0,U0,T=3.):  # 前回の計画から始めて計画し直す
  import casadi as ca
  _,F,_,_=S.sym(2);N=150;o=ca.Opti();X=o.variable(6,N+1);U=o.variable(N)
  o.subject_to(X[:,1:]==F.map(N)(X[:,:-1],U.T));o.subject_to(X[:,0]==[0,np.pi,np.pi,0,0,0]);o.subject_to(X[:,N]==0);o.subject_to(o.bounded(-.9,X[0,:],.9));o.subject_to(o.bounded(-15,U,15))
  o.minimize(.02*(.1*ca.sumsqr(U)+.05*ca.sumsqr(X[4:,:])));o.set_initial(X,X0);o.set_initial(U,U0);o.solver('ipopt',{'print_time':0},{'print_level':0,'max_iter':400,'max_cpu_time':20,'sb':'yes'})
  try:z=o.solve();return z.value(X),z.value(U)
  except RuntimeError:return None
def trial(X,U,Ks,K,p,rng):  # 測定値だけで制御。台車が ±1 m を超えたら，そこで打ち切り（失敗）
  x=np.zeros((6,1));x[1:3]=np.pi+np.radians(rng.uniform(-1,1,(2,1)));pp=[np.full(1,v) for v in p];Y=[];V=[];ok=True
  for k in range(400):
    y=x[:,0]+SIG*rng.normal(size=6);u=U[k]-Ks[k]@(y-X[:,k]) if k<150 else -K@y;u=float(np.clip(u,-20,20));Y.append(y);V.append(u)
    for _ in range(10):x=S.step(x,u,pp,2,.002)
    if abs(x[0,0])>1 or abs(x[3:]).max()>60:ok=False;break
  return ok and abs(x[1:3]).max()<.1,np.array(Y),np.array(V)
def fit(data,r0):
  A=np.concatenate([Y[:-1] for Y,_ in data]).T;B=np.concatenate([Y[1:] for Y,_ in data]).T;V=np.concatenate([V[:-1] for _,V in data])
  def res(r):
    p=par(r);x=A
    for _ in range(2):x=S.step(x,V,[np.full(len(V),v) for v in p],2,.01)
    return ((x-B)[3:]/np.array([[.02],[.05],[.05]])).ravel()
  s=least_squares(res,r0,bounds=([.1,.05,.05],[5,3,.95]),loss='soft_l1');return s.x
if __name__=='__main__':
  D=np.load('swingup.npz');X0,U0=D['X2'],D['U2'];n=int(sys.argv[1]);E=float(sys.argv[2]);out=[]
  for w in range(n):
    rng=np.random.default_rng(100+w);p=S0*(1+rng.uniform(-E,E,4));r=rat(S0);X,U=X0,U0;data=[];log=[];model([*S0]);t0=time.time()
    for k in range(8):
      Ks,K=S.track(2,X,U);ok,Y,V=trial(X,U,Ks,K,p,rng);data.append((Y,V));log.append(dict(ok=bool(ok),t=len(V)*.02,err=(np.abs(r/rat(p)-1)).tolist()))
      if ok:break
      r=fit(data,r);model(par(r));q=planw(X,U) or planw(X0,U0)
      if q is not None:X,U=q
      else:log[-1]['noplan']=True
    out.append(log);print(w,[('o' if l['ok'] else 'x')+f"{max(l['err']):.2f}" for l in log],round(time.time()-t0,1),flush=True)
  json.dump(out,open(f'learn_{int(E*100)}.json','w'));k=[len(l) if l[-1]['ok'] else 99 for l in out];print({i:k.count(i) for i in sorted(set(k))})
