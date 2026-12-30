# V と ∇V を、どこでも同じように、HJB 方程式の特性方程式（ハミルトン系）から求める
#   dx/dt = ∂H/∂λ,  dλ/dt = -∂H/∂x,  λ=∇V,  H = l + λ・f
# 条件は両端だけ: x(0)=いまの状態, x(T)=直立(0)。T は十分長くとる（H=-∂V/∂T が 0 に近づき、定常の HJB 方程式の解になる）
# 逆時間に一気に積分すると誤差が増幅するので、時間を M 区間に分けて連立で解く（多重シューティング）
import time
from scipy.linalg import solve_banded
from hjb_control import *
lam=ca.SX.sym('lam',6);lx=cost(QD,1.)[0];us=ca.fmax(-20,ca.fmin(20,-ca.dot(lam,g(x))/2));s=ca.vertcat(x,lam)
Hu=lx(x,u)+ca.dot(lam,f(x,u));Hf=ca.Function('Hf',[x,u,lam],[Hu,-ca.gradient(Hu,x)]);hv,ld=Hf(x,us,lam)
F=ca.Function('F',[s],[ca.vertcat(f(x,us),ld)]);LL=ca.Function('LL',[s],[lx(x,us)])
hS=ca.SX.sym('hS')
def flow(X,h,k):
  J_=0
  for _ in range(k):
    a=F(X);b=F(X+h/2/k*a);c=F(X+h/2/k*b);d=F(X+h/k*c);J_+=h/6/k*(LL(X)+2*LL(X+h/2/k*a)+2*LL(X+h/2/k*b)+LL(X+h/k*c));X=X+h/6/k*(a+2*b+2*c+d)
  return X,J_
X_,J_=flow(s,hS,3);PJ=ca.Function('PJ',[s,hS],[X_,ca.jacobian(X_,s),ca.jacobian(X_,hS),J_])
def compiled(fn):  # C コンパイラがあれば機械語にする（値は同じで、速くなるだけ）
  import subprocess,tempfile,shutil,os
  if not shutil.which('gcc'):return fn
  d=tempfile.mkdtemp();w=os.getcwd()
  try:os.chdir(d);fn.generate('f.c');subprocess.run(['gcc','-O2','-fPIC','-shared','f.c','-o','f.so'],check=True)
  finally:os.chdir(w)
  return ca.external(fn.name(),os.path.join(d,'f.so'))
PJ=compiled(PJ)
class Char:  # 1 本の制御則 u=clip(-g・∇V/2, ±20)。領域による切り替えはない
  def __init__(o,T=8.,M=100,um=20.):
    o.T,o.M,o.um=T,M,um;o.map=PJ.map(M);o.h=T/M;o.w=None;o.tm=[];o.its=[];o.fail=0
    o.nS=12*(M+1);i0=6+12*np.arange(M)[:,None,None]+np.arange(12)[None,:,None];j0=12*np.arange(M)[:,None,None]+np.arange(12)[None,None,:]
    o.bi=17+i0-j0;o.bj=np.broadcast_to(j0,o.bi.shape)  # 帯行列での位置（行は 17+i-j）
    B=np.zeros((35,o.nS))
    for i in range(6):B[17,i]=1;B[17+6+12*M+i-(12*M+i),12*M+i]=1
    for i in range(12*M):B[17+(6+i)-(12+i),12+i]=1
    o.B0=B
  def res(o,S,x0):
    Y,A,_,J=[np.array(v) for v in o.map(S[:,:-1],np.full((1,o.M),o.h))];return np.concatenate([S[:6,0]-x0,(S[:,1:]-Y).T.ravel(),S[:6,-1]]),A,float(J.sum())
  def solve(o,S,x0,it=40,tol=1e-8):
    R_=o.res(S,x0)
    for k in range(it+1):
      r,A,J=R_
      if np.abs(r).max()<tol:return S,J,k
      B=o.B0.copy();B[o.bi,o.bj]-=A.reshape(12,o.M,12).transpose(1,0,2)
      try:d=solve_banded((17,17),B,-r,check_finite=False)
      except Exception:return None
      if not np.isfinite(d).all():return None
      d=d.reshape(o.M+1,12).T;a=1.
      while a>.02:
        S2=S+a*d;Q_=o.res(S2,x0)
        if np.isfinite(Q_[0]).all() and np.linalg.norm(Q_[0])<(1-1e-3*a)*np.linalg.norm(r):break
        a/=2
      else:return None
      S,R_=S2,Q_
    return None
  def move(o,S,x0,limit=12):  # 1 回で解けないときは、出発点を少しずつ動かす
    A=o.solve(S,x0);a0=S[:6,0].copy();r=0.;h=.5
    if A is not None:return A
    for _ in range(limit):
      A=o.solve(S,a0+min(r+h,1.)*(x0-a0))
      if A is None:h/=2;continue
      S=A[0];r=min(r+h,1.)
      if r>=1.:return A
    return None
  def V(o,x0,shift=0.):  # V, ∇V
    t0=time.perf_counter();S=o.w
    if shift:t=np.arange(o.M+1)*o.h;S=np.array([np.interp(t+shift,t,q) for q in S])
    A=o.move(S,x0);o.tm.append(time.perf_counter()-t0)
    if A is None:o.fail+=1;o.w=S;return np.nan,S[6:,0]  # 解けなければ、前回の道の続きを使い、次の時刻にまた解く
    o.w=A[0];o.its.append(A[2]);return A[1],A[0][6:,0]
  def u(o,x,gV):return float(np.clip(-(np.array(g(x)).ravel()@gV)/2,-o.um,o.um))
def simulate(c,x0,T=12.,Tc=.02,sub=10,plant=rk):  # 行: t, x(6), u, V, H(HJB の残差)
  x=np.array(x0,float);H=[];dt=Tc/sub;uu=0.;gV=None
  for k in range(round(T/Tc)):
    q=c.V(x,Tc if k else 0.);V_=np.nan
    if q:V_,gV=q
    if gV is None:break
    for i in range(sub):
      uu=c.u(x,gV) if i==0 else uu;H.append(np.r_[k*Tc+i*dt,x,uu,V_ if i==0 else np.nan,gV@ff(x,uu)+float(LL(np.r_[x,gV])) if i==0 else np.nan]);x=plant(x,uu,dt)
    if abs(x[0])>3 or not np.isfinite(x).all() or abs(x).max()>80:break
  H=np.array(H);return H,bool(np.abs(x).max()<.05 and len(H)==round(T/Tc)*sub)
def start1(x0,T,M):  # 最初の 1 回だけ、非線形最適化で道を探し（hjb_control.py）、その解と乗数を初期値にする
  h_=make();h_.w=load_plan();c=Char(T,M)
  if np.abs(np.asarray(x0)-X0).max()>0 and h_.gout(np.asarray(x0,float))[1] is None:c.fail+=1;return c
  z=h_.w;N=h_.N;w=np.array(z['x']).ravel();q=-np.array(z['lam_g']).ravel();To=w[-1];X=w[:h_.n].reshape(N+1,6);L=q[:6*(N+1)].reshape(N+1,6);t=np.linspace(0,To,N+1);tg=np.arange(M+1)*c.h
  for r in(None,2.,4.,1.):  # 道の先の部分（直立の近く）は、0 か、なだらかに 0 に近づく形で埋める
    A=c.solve(np.array([np.where(tg<=To,np.interp(tg,t,v),0. if r is None else v[-1]*np.exp(-r*np.clip(tg-To,0,None))) for v in np.hstack([X,L]).T]),x0,it=80)
    if A is not None:break
  if A is None:c.fail+=1
  else:c.w,c.V0=A[0],A[1]
  return c
def start(x0=X0,T=8.,M=120):  # うまく解けない出発点では、近くの出発点で解いてから動かす
  x0=np.asarray(x0,float);c=start1(x0,T,M);n=0
  r=np.random.default_rng(0);near=[X0+q*(x0-X0) for q in(.9,.95,1.05,.8,1.1)]+[x0+np.r_[0,np.radians(r.normal(0,3,2)),0,0,0] for _ in range(8)]
  for y in near:
    if c.w is not None:break
    n+=1;c=start1(y,T,M);A=c.move(c.w,x0,30) if c.w is not None else None;c.w=None
    if A is not None:c.w,c.V0=A[0],A[1]
  c.fail=0 if c.w is not None else 1;c.retry=n;return c
