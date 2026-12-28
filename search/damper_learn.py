# 第 5 回：失敗のデータから，(1) 最小二乗で推定し，(2) 3 つの運動量の収支（台車，下の振子，上の振子）で「ありえない候補」を消す
# phi = (p1, mu, m2, c1, c2)。すべて台車の質量で割った値
import numpy as np
from scipy.optimize import linprog
from learn_sd import *
from relearn_damper import fit5
NB=np.array([.002,np.radians(.1),np.radians(.1),.01,.02,.02])   # 測定誤差の上限（一様乱数）
DT=.02;INT=.01   # INT: 積分を台形則で求めるときの相対誤差の上限（仮定）
def run(X,U,Ks,K,q,rng,d0=0.,W=None,Kn=None,line=None,T=9.):
  """W, Kn, line を渡すと，W(測定値) < line になった時点で新しいゲイン Kn に切り替える"""
  x=np.zeros((6,1));x[1:3]=np.pi+np.radians(d0);Y=[];V=[];H=[];on=None;ok=True;N=len(U)
  for k in range(round(T/DT)):
    y=x[:,0]+NB*rng.uniform(-1,1,6)
    if on is None and W is not None and y@W@y<line:on=k*DT
    u=-Kn@y if on is not None else (U[k]-Ks[k]@(y-X[:,k]) if k<N else -K@y);u=float(np.clip(u,-20,20));Y.append(y);V.append(u)
    for _ in range(10):H.append(x[:,0].copy());x=step(x,u,q,.002)
    if abs(x[0,0])>1 or abs(x[3:]).max()>60:ok=False;Y.append(x[:,0]+NB*rng.uniform(-1,1,6));break
  return dict(ok=bool(ok and abs(x[1:3]).max()<.1),Y=np.array(Y),V=np.array(V),H=np.array(H),on=on)
def iv(f,df,y,n):
  return f(*y),df(*[abs(v) for v in y],*n)
def funcs(y):
  """運動量の部品（値と誤差の上限）と，積分する部品（同じく）"""
  p,a,b,v,A,B=y;n=NB;sa,sb,sd=np.sin(a),np.sin(b),np.sin(a-b);ca_,cb,cd=np.cos(a),np.cos(b),np.cos(a-b)
  S=lambda s,e:abs(s)+e;v_,A_,B_=abs(v)+n[3],abs(A)+n[4],abs(B)+n[5];e2=n[1]+n[2]
  P=[(v,n[3]),(.5*ca_*A,.5*(S(sa,n[1])*A_*n[1]+S(ca_,n[1])*n[4])),(.5*cb*B,.5*(S(sb,n[2])*B_*n[2]+S(cb,n[2])*n[5])),
     (.5*ca_*v+.25*A,.5*(S(sa,n[1])*v_*n[1]+S(ca_,n[1])*n[3])+.25*n[4]),(.25*cd*B,.25*(S(sd,e2)*B_*e2+S(cd,e2)*n[5])),
     (.5*cb*v+.25*cd*A+.25*B,.5*(S(sb,n[2])*v_*n[2]+S(cb,n[2])*n[3])+.25*(S(sd,e2)*A_*e2+S(cd,e2)*n[4])+.25*n[5])]
  Q=[(4.9*sa-.5*sa*A*v,4.9*S(ca_,n[1])*n[1]+.5*(S(ca_,n[1])*A_*v_*n[1]+S(sa,n[1])*(A_*n[3]+v_*n[4]))),
     (-.25*sd*A*B,.25*(S(cd,e2)*A_*B_*e2+S(sd,e2)*(A_*n[5]+B_*n[4]))),
     (4.9*sb-.5*sb*B*v+.25*sd*A*B,4.9*S(cb,n[2])*n[2]+.5*(S(cb,n[2])*B_*v_*n[2]+S(sb,n[2])*(B_*n[3]+v_*n[5]))+.25*(S(cd,e2)*A_*B_*e2+S(sd,e2)*(A_*n[5]+B_*n[4])))]
  return np.array(P).T,np.array(Q).T
def candidates(Y,V):
  """収支の式 a_0 + sum_j phi_j a_j = 0 の係数を区間で求め，phi >= 0 から 1 次不等式を作る"""
  n=len(V);z=[funcs(y) for y in Y[:n+1]];P=np.array([q[0][0] for q in z]);EP=np.array([q[0][1] for q in z]);G=np.array([q[1][0] for q in z]);EG=np.array([q[1][1] for q in z])
  cs=lambda g:np.vstack([np.zeros((1,g.shape[1])),np.cumsum(DT*(g[:-1]+g[1:])/2,0)]);C=cs(G);CE=cs(EG+INT*abs(G));cu=np.r_[0,np.cumsum(V)*DT];A=[];b=[]
  def add(c0,e0,c,ec):
    c,ec=np.array(c,float),np.array(ec,float);A.append(c-ec);b.append(-(c0-e0));A.append(-(c+ec));b.append(c0+e0)
  for i in range(0,n):
    for j in range(i+3,n+1,2):
      d=P[j]-P[i];e=EP[i]+EP[j];I=C[j]-C[i];J=CE[j]-CE[i];th=Y[j,1]-Y[i,1];rel=th-(Y[j,2]-Y[i,2]);n1=2*NB[1];n2=2*(NB[1]+NB[2])
      add(d[0],e[0],[-(cu[j]-cu[i]),d[0]+d[1],d[2],0,0],[0,e[0]+e[1],e[2],0,0])
      add(0,0,[0,d[3]-I[0],d[4]-I[1],th,rel],[0,e[3]+J[0],e[4]+J[1],n1,n2])
      add(0,0,[0,0,d[5]-I[2],0,-rel],[0,0,e[5]+J[2],0,n2])
  return np.array(A),np.array(b)
def lims(A,b,vs):
  out=[]
  for v in vs:
    r=[linprog(s*np.array(v,float),A_ub=A,b_ub=b,bounds=[(.2,3),(.05,2),(.02,1.5),(0,1),(0,1)],method='highs') for s in(1,-1)]
    out.append((r[0].fun,-r[1].fun) if r[0].status==0 and r[1].status==0 else (np.nan,np.nan))
  return np.array(out)
EYE=np.eye(5)
if __name__=='__main__':
  D=np.load('swingup.npz');X0,U0=D['X2'],D['U2'];Ks,K=gains(NOM,X0,U0)
  for c in((.05,.05),(.03,.07),(.045,.055)):
    q=NOM.copy();q[5],q[6]=c;rng=np.random.default_rng(1);o=run(X0,U0,Ks,K,q,rng,np.array([[.5],[-.5]]));A,b=candidates(o['Y'],o['V']);t=np.array([1,.4,.2,*c]);h=o['H'][:len(o['V'])*10]
    print(c,'立てた',o['ok'],'時間',len(o['V'])*DT,'真値が残る',(A@t<=b+1e-9).all(),'最大違反',(A@t-b).max())
    L=lims(A,b,EYE);print('  範囲',L.round(4).tolist(),'相対幅',((L[:,1]-L[:,0])/2/t).round(3));qe=fit5([(o['Y'][:len(o['V'])],o['V'])],NOM);print('  推定',qe[[0,1,2,5,6]].round(4))
