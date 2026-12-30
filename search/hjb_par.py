# 第 5 回の振子: 5 個の比 φ=(ρ, μ, ν, c1, c2) を持つ運動方程式と、その φ を信じて作る HJB の 1 本の制御則
# 第 4 回の hjb_char.py と同じ方法（特性方程式を多重シューティングで解く）。φ を入力にしたので、学んだ値にすぐ替えられる
import os,time,json
import numpy as np,casadi as ca
from scipy.linalg import solve_banded
G,L=9.8,.5;QD=[60,2,2,1,.1,.1];NOM5=np.array([1,.4,.5,0,0.]);X0=np.array([0,np.pi,np.pi,0,0,0])
def terms(x,uu,ph,m):  # 台車の質量で割った質量行列と右辺
  rho,mu,nu,c1,c2=[ph[i] for i in range(5)];a,b,v,al,be=[x[i] for i in range(1,6)];k1,s1,k2,s2,cd,sd=m.cos(a),m.sin(a),m.cos(b),m.sin(b),m.cos(a-b),m.sin(a-b);n=mu*nu
  M=[[1+mu,mu*L*k1,n*L*k2],[mu*L*k1,mu*L*L,n*L*L*cd],[n*L*k2,n*L*L*cd,n*L*L]]
  h=[mu*L*al**2*s1+n*L*be**2*s2,mu*G*L*s1-n*L*L*be**2*sd-c1*al-c2*(al-be),n*G*L*s2+n*L*L*al**2*sd+c2*(al-be)]
  return M,h,rho
x=ca.SX.sym('x',6);u=ca.SX.sym('u');lam=ca.SX.sym('lam',6);ph=ca.SX.sym('ph',5);hS=ca.SX.sym('h')
M,h,rho=terms(x,0,ph,ca);MM=ca.vertcat(*[ca.horzcat(*r) for r in M]);f0=ca.vertcat(x[3:],ca.solve(MM,ca.vertcat(*h)));gx=ca.vertcat(0,0,0,ca.solve(MM,ca.vertcat(rho,0,0)))
q=QD[0]*x[0]**2+2*QD[1]*(1-ca.cos(x[1]))+2*QD[2]*(1-ca.cos(x[2]))+QD[3]*x[3]**2+QD[4]*x[4]**2+QD[5]*x[5]**2
us=ca.fmax(-20,ca.fmin(20,-ca.dot(lam,gx)/2));Hu=q+u**2+ca.dot(lam,f0+gx*u);s=ca.vertcat(x,lam)
rhs=ca.Function('rhs',[s,ph],[ca.vertcat(f0+gx*us,-ca.substitute(ca.gradient(Hu,x),u,us)),q+us**2])
FG=ca.Function('FG',[x,ph],[f0,gx]);Hf=ca.Function('Hf',[s,ph],[ca.substitute(Hu,u,us)]);STC=ca.Function('q',[x],[q])
def flow(X,k=3):
  J=0
  for _ in range(k):
    a,la=rhs(X,ph);b,lb=rhs(X+hS/2/k*a,ph);c,lc=rhs(X+hS/2/k*b,ph);d,ld=rhs(X+hS/k*c,ph);J+=hS/6/k*(la+2*lb+2*lc+ld);X=X+hS/6/k*(a+2*b+2*c+d)
  return X,J
X_,J_=flow(s);PJ=ca.Function('PJ5',[s,ph,hS],[X_,ca.jacobian(X_,s),J_])
def compiled(fn):  # C コンパイラがあれば機械語にする
  import subprocess,tempfile,shutil,hashlib
  if not shutil.which('gcc'):return fn
  w=os.getcwd();d=os.path.join(tempfile.gettempdir(),'hjb_'+hashlib.md5(open(os.path.abspath(__file__),'rb').read()).hexdigest()[:10]);so=os.path.join(d,'f.so')
  if not os.path.exists(so):
    os.makedirs(d,exist_ok=True)
    try:os.chdir(d);fn.generate('f.c');subprocess.run(['gcc','-O2','-fPIC','-shared','f.c','-o','g%d.so'%os.getpid()],check=True);os.replace('g%d.so'%os.getpid(),'f.so')
    finally:os.chdir(w)
  return ca.external(fn.name(),so)
PJ=compiled(PJ)
class Ctl:
  def __init__(o,phi=NOM5,T=8.,M=120):
    o.phi=np.array(phi,float);o.T,o.M,o.h=T,M,T/M;o.map=PJ.map(M);o.w=None;o.fail=0;o.nS=12*(M+1)
    i0=6+12*np.arange(M)[:,None,None]+np.arange(12)[None,:,None];j0=12*np.arange(M)[:,None,None]+np.arange(12)[None,None,:];o.bi=17+i0-j0;o.bj=np.broadcast_to(j0,o.bi.shape);B=np.zeros((35,o.nS))
    for i in range(6):B[17,i]=1;B[23,12*M+i]=1
    for i in range(12*M):B[11,12+i]=1
    o.B0=B
  def res(o,S,x0,phi):
    Y,A,J=[np.array(v) for v in o.map(S[:,:-1],np.repeat(phi[:,None],o.M,1),np.full((1,o.M),o.h))];return np.concatenate([S[:6,0]-x0,(S[:,1:]-Y).T.ravel(),S[:6,-1]]),A,float(J.sum())
  def solve(o,S,x0,phi=None,it=40,tol=1e-8):
    phi=o.phi if phi is None else np.asarray(phi,float);R=o.res(S,x0,phi)
    for k in range(it+1):
      r,A,J=R
      if np.abs(r).max()<tol:return S,J
      B=o.B0.copy();B[o.bi,o.bj]-=A.reshape(12,o.M,12).transpose(1,0,2)
      try:d=solve_banded((17,17),B,-r,check_finite=False)
      except Exception:return None
      if not np.isfinite(d).all():return None
      d=d.reshape(o.M+1,12).T;a=1.
      while a>.02:
        S2=S+a*d;Q=o.res(S2,x0,phi)
        if np.isfinite(Q[0]).all() and np.linalg.norm(Q[0])<(1-1e-3*a)*np.linalg.norm(r):break
        a/=2
      else:return None
      S,R=S2,Q
    return None
  def to(o,S,x0,phi0,x1,phi1,limit=40):  # 出発点とモデルを少しずつ動かして解く
    r=0.;h=1.;x0,x1,phi0,phi1=[np.asarray(v,float) for v in(x0,x1,phi0,phi1)]
    for _ in range(limit):
      e=min(r+h,1.);A=o.solve(S,x0+e*(x1-x0),phi0+e*(phi1-phi0))
      if A is None:
        h/=2
        if h<.004:return None
        continue
      S=A[0];r=e;h*=1.5
      if r>=1.:return A
    return None
  def V(o,x0,shift=0.):
    S=o.w
    if shift:t=np.arange(o.M+1)*o.h;S=np.array([np.interp(t+shift,t,v) for v in S])
    A=o.solve(S,x0)
    if A is None:A=o.to(S,S[:6,0],o.phi,x0,o.phi,12)
    if A is None:o.fail+=1;o.w=S;return np.nan,S[6:,0]
    o.w=A[0];return A[1],A[0][6:,0]
  def u(o,x,gV):return float(np.clip(-(np.array(FG(x,o.phi)[1]).ravel()@gV)/2,-20,20))
def field(x,uu,p):  # p: 本当の振子
  M,h,rho=terms(x,uu,p,np);return np.r_[x[3:],np.linalg.solve(np.array(M,float),np.array(h,float)+np.array([rho*uu,0,0]))]
def rk(x,uu,p,dt=.002):a=field(x,uu,p);b=field(x+dt/2*a,uu,p);c=field(x+dt/2*b,uu,p);d=field(x+dt*c,uu,p);return x+dt/6*(a+2*b+2*c+d)
def simulate(c,x0,p,T=12.,noise=None,rng=None,stop=1.,sub=10):  # 行: t, 本当の x(6), u, V, 測定した x(6)
  x=np.array(x0,float);H=[]
  for k in range(round(T/.02)):
    y=x if noise is None else x+rng.uniform(-noise,noise);V_,gV=c.V(y,.02 if k else 0.);uu=c.u(y,gV);H.append(np.r_[k*.02,x,uu,V_,y])
    for _ in range(sub):x=rk(x,uu,p)
    if abs(x[0])>stop or not np.isfinite(x).all() or abs(x).max()>80:H.append(np.r_[(k+1)*.02,x,0,np.nan,x]);break
  H=np.array(H);return H,bool(np.abs(x).max()<.05 and len(H)==round(T/.02))
PLAN=os.path.join(os.path.dirname(os.path.abspath(__file__)),'hjb_par_plan.json')
def controller(phi=NOM5,x0=X0):  # 第 4 回の道（φ=NOM5, ぶら下がり）から、モデルと出発点を動かして作る
  c=Ctl(phi);S=np.array(json.load(open(PLAN)));A=c.to(S,X0,NOM5,X0,phi)
  if A is None:return None
  if np.abs(np.asarray(x0)-X0).max()>0:A=c.to(A[0],X0,phi,x0,phi)
  if A is None:return None
  c.w=A[0];c.V0=A[1];return c
