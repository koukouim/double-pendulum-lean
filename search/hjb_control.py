# HJB の 1 本の制御則 u=clip(-(1/2R) g(x)'∇V(x), ±20)。運動方程式は線形化しない
# V(x)= eta'P eta（直立の近く, V<9。hjb.json）/ 9+「V=9 の境界に着くまでの最小コスト」（その外側。いまの状態から数値最適化で求め、∇V は初期値制約の乗数から読む）
import casadi as ca, numpy as np
import json,os
G=9.8
def acc(x,u,m):
  p,a,b,v,al,be=[x[i] for i in range(6)]
  c1,s1,c2,s2,cd,sd=m.cos(a),m.sin(a),m.cos(b),m.sin(b),m.cos(a-b),m.sin(a-b)
  M=[[1.4,.2*c1,.1*c2],[.2*c1,.1,.05*cd],[.1*c2,.05*cd,.05]]
  h=[u+.2*al**2*s1+.1*be**2*s2, 1.96*s1-.05*be**2*sd, .98*s2+.05*al**2*sd]
  return M,h
x=ca.SX.sym('x',6);u=ca.SX.sym('u')
M,h=acc(x,u,ca);MM=ca.vertcat(*[ca.horzcat(*r) for r in M])
fx=ca.vertcat(x[3:],ca.solve(MM,ca.vertcat(*h)))
f=ca.Function('f',[x,u],[fx]);g=ca.Function('g',[x],[ca.jacobian(fx,u)])
def cost(Qd,R):  # いま払うコスト。角度は 2(1-cos)
  l=Qd[0]*x[0]**2+Qd[1]*2*(1-ca.cos(x[1]))+Qd[2]*2*(1-ca.cos(x[2]))+Qd[3]*x[3]**2+Qd[4]*x[4]**2+Qd[5]*x[5]**2+R*u**2
  return ca.Function('l',[x,u],[l]),None
class HJB:
  def __init__(s,Qd,R,P,c,N=70,um=20.):
    s.P,s.c,s.R,s.um,s.N=P,c,R,um,N;s.l=l=cost(Qd,R)[0];Tv=ca.SX.sym('T');dt=Tv/N
    X=x;J_=0;h=dt/2
    for _ in range(2):
      a=f(X,u);b=f(X+h/2*a,u);cc=f(X+h/2*b,u);d=f(X+h*cc,u);J_+=h/6*(l(X,u)+2*l(X+h/2*a,u)+2*l(X+h/2*b,u)+l(X+h*cc,u));X=X+h/6*(a+2*b+2*cc+d)
    F=ca.Function('F',[x,u,Tv],[X,J_]);X=ca.MX.sym('X',6,N+1);U=ca.MX.sym('U',1,N);T=ca.MX.sym('T');p=ca.MX.sym('p',6);Xn,Ln=F.map(N)(X[:,:-1],U,ca.repmat(T,1,N))
    e=X[:,N];et=ca.vertcat(e[0],ca.sin(e[1]),ca.sin(e[2]),e[3:]);Vf=ca.bilin(P,et,et);s.n=n=6*(N+1)
    nlp={'x':ca.veccat(X,U,T),'p':p,'f':ca.sum2(Ln)+c,'g':ca.vertcat(X[:,0]-p,ca.vec(X[:,1:]-Xn),Vf/c)}
    o=lambda **k:{'print_time':0,'ipopt':{'print_level':0,'sb':'yes',**k}}
    s.S=ca.nlpsol('S','ipopt',nlp,o(max_iter=600,tol=1e-7));s.W=ca.nlpsol('W','ipopt',nlp,o(max_iter=60,tol=1e-6,warm_start_init_point='yes',mu_init=1e-4,warm_start_bound_push=1e-7,warm_start_mult_bound_push=1e-7,warm_start_slack_bound_push=1e-7))
    lb=np.r_[np.full(n,-np.inf),np.full(N,-um),1e-4];ub=np.r_[np.full(n,np.inf),np.full(N,um),6.]
    for i in(1,2):lb[6*N+i],ub[6*N+i]=-.5,.5
    s.lb,s.ub=lb,ub;s.lg=np.zeros(n+1);s.lg[n]=-np.inf;s.ug=np.zeros(n+1);s.ug[n]=1.;s.w=None;s.ok=True
  def solve(s,S,w,p,**k):return S(x0=w,p=p,lbx=s.lb,ubx=s.ub,lbg=s.lg,ubg=s.ug,**k)
  def first(s,x0,seeds=8,log=False):
    best=None;N=s.N;s.all=[]
    for k in range(seeds):
      r=np.random.default_rng(k);q=np.clip(1-np.linspace(0,1.15,N+1),0,1);X0=np.vstack([r.uniform(-.6,.6)*np.sin(np.linspace(0,r.uniform(4,18),N+1)),x0[1]*q,x0[2]*q,np.zeros((3,N+1))])
      z=s.solve(s.S,np.r_[X0.ravel('F'),r.normal(0,3,N),2.8],x0)
      if s.S.stats()['success']:
        s.all.append(float(z['f']))
        if best is None or float(z['f'])<float(best['f'])-1e-6:best=z
    s.w=best;return best
  def eta(s,x):return np.r_[x[0],np.sin(x[1:3]),x[3:]]
  def Vin(s,x):e=s.eta(x);return e@s.P@e if min(np.cos(x[1:3]))>0 else np.inf
  def gin(s,x):y=2*s.P@s.eta(x);return np.r_[y[0],np.cos(x[1:3])*y[1:3],y[3:]]
  def gout(s,x,shift=0.):
    w=np.array(s.w['x']).ravel();n,N=s.n,s.N;X=w[:n].reshape(N+1,6);U=w[n:-1];T=w[-1];kw=dict(lam_x0=s.w['lam_x'],lam_g0=s.w['lam_g'])
    if shift:
      T2=max(T-shift,1e-3);tt=(shift+np.linspace(0,T2,N+1)).clip(0,T);X=np.array([np.interp(tt,np.linspace(0,T,N+1),X[:,i]) for i in range(6)]).T;U=np.interp(tt[:-1]+T2/N/2,(np.arange(N)+.5)*T/N,U);T=T2
    w=np.r_[X.ravel(),U,T];z=s.solve(s.W,w,x,**kw);s.ok=s.W.stats()['success']
    if not s.ok:z=s.solve(s.S,w,x);s.ok=s.S.stats()['success']
    if s.ok:s.w=z;return float(z['f']),-np.array(z['lam_g']).ravel()[:6]
    return np.nan,None
  def u(s,x,gV):return float(np.clip(-(np.array(g(x)).ravel()@gV)/(2*s.R),-s.um,s.um))
def ff(x,uu):return np.array(f(x,uu)).ravel()
def rk(x,uu,dt):a=ff(x,uu);b=ff(x+dt/2*a,uu);c=ff(x+dt/2*b,uu);d=ff(x+dt*c,uu);return x+dt/6*(a+2*b+2*c+d)
def run(h,x0,w0,T=8.,Tc=.02,sub=10,plant=rk):
  h.w=w0;x=np.array(x0,float);H=[];fail=0;dt=Tc/sub;V,gV=np.nan,None;res=0.;left=0
  for k in range(round(T/Tc)*sub):
    ins=h.Vin(x)<h.c
    if ins:V=h.Vin(x);uu=h.u(x,h.gin(x))
    elif k%sub==0 or was:
      V2,g2=h.gout(x,Tc if k else 0.)
      if g2 is None:fail+=1;V=np.nan
      else:V,gV=V2,g2;uu=h.u(x,gV);res=max(res,abs(gV@ff(x,uu)+float(h.l(x,uu))))
      left+=(k>0 and was)
    was=ins;H.append(np.r_[k*dt,x,uu,V if(ins or k%sub==0) else np.nan,ins]);x=plant(x,uu,dt)
    if abs(x[0])>3 or not np.isfinite(x).all() or abs(x).max()>80:break
  H=np.array(H);return H,bool(np.abs(x).max()<.05 and len(H)==round(T/Tc)*sub),fail,res,left
P=np.array(json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'hjb.json')))['P'],float)/1000;C=9.;QD=[60,2,2,1,.1,.1];X0=np.array([0,np.pi,np.pi,0,0,0])
def make():return HJB(QD,1.,P,C)
def load_plan():return {k:np.array(v) for k,v in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'hjb_plan.json'))).items()}
