# 失敗の記録から学ぶ: (1) 最小二乗で 5 個の比を推定する (2) 3 つの収支から「ありえない候補」を消す
# 候補の変数は (ρ, μ, μν, c1, c2)。すべて台車の質量で割った値
import numpy as np
from scipy.optimize import least_squares,linprog
from hjb_par import *
NB=np.array([.001,np.radians(.05),np.radians(.05),.005,.01,.01])   # 測定誤差の上限（一様乱数）
DT=.02;INT=.01   # INT: 積分を台形則で求めるときの相対誤差の上限（仮定）
def acc(x,u,q):  # まとめて計算する（x は 6×n）
  M,h,rho=terms(x,u,q,np);(s,o,t),(_,d,e),(_,_,f)=M;f=f+0*o;d=d+0*o;s=s+0*o;r0,r1,r2=h[0]+rho*u,h[1],h[2];D=s*(d*f-e*e)-o*(o*f-e*t)+t*(o*e-d*t)
  return np.vstack([x[3:],np.array([(r0*(d*f-e*e)-o*(r1*f-e*r2)+t*(r1*e-d*r2))/D,(s*(r1*f-e*r2)-r0*(o*f-e*t)+t*(o*r2-r1*t))/D,(s*(d*r2-r1*e)-o*(o*r2-r1*t)+r0*(o*e-d*t))/D])])
def fit(data,q0=NOM5):
  A=np.concatenate([Y[:-1][:len(V)] for Y,V in data]).T;B=np.concatenate([Y[1:][:len(V)] for Y,V in data]).T;V=np.concatenate([V for _,V in data]);s=np.array([1,.4,.5,.02,.02])
  def res(w):
    q=w*s;x=A;h=.01
    for _ in range(2):a=acc(x,V,q);b=acc(x+h/2*a,V,q);c=acc(x+h/2*b,V,q);d=acc(x+h*c,V,q);x=x+h/6*(a+2*b+2*c+d)
    return ((x-B)[3:]/np.array([[.02],[.05],[.05]])).ravel()
  return least_squares(res,np.clip(np.asarray(q0)/s,[.11,.11,.11,1e-3,1e-3],9),bounds=([.1,.1,.1,0,0],[5,5,1.9,10,10]),loss='soft_l1').x*s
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
BND=[(.2,3),(.05,2),(.02,1.5),(0,1),(0,1)]
def norm(rows):
  A=np.concatenate([r[0] for r in rows]);b=np.concatenate([r[1] for r in rows]);n=np.linalg.norm(A*np.array([1,.4,.2,.05,.05]),axis=1);k=n>1e-9;return A[k]/n[k,None],b[k]/n[k]
def bound(A,b,v):
  """max v·φ を解く。使う式を少しずつ足す（最後に全部の式を満たすことを確かめるので、結果は全部を使った場合と同じ）"""
  idx=set(range(0,len(b),max(1,len(b)//150)))
  for _ in range(60):
    i=np.array(sorted(idx));r=linprog(-np.array(v,float),A_ub=A[i],b_ub=b[i],bounds=BND,method='highs')
    if r.status!=0:return np.nan
    g=A@r.x-b;w=np.argsort(-g)[:25];w=w[g[w]>1e-9]
    if len(w)==0:return -r.fun
    idx|=set(w.tolist())
  return np.nan
