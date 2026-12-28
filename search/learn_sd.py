# 第 5 回の準備用の試作：ばねとダンパーの付いた二重倒立振子。失敗 -> 同定 -> 計画し直し
# 未知の量（台車の質量で割った 8 個）: 力 p1, 質量 mu, nu, 台車のダンパー c0・ばね k0, 下の関節のダンパー c1, 上の関節のダンパー c2・ばね k2
# 使い方: python learn_sd.py 40 full|mass   （先に swingup.py を実行）
import sys,json,time,numpy as np,casadi as ca
from scipy.linalg import solve_discrete_are as dare
from scipy.optimize import least_squares
l,g=.5,9.8;SIG=np.array([.002,np.radians(.1),np.radians(.1),.01,.02,.02]);NOM=np.array([1,.4,.5,0,0,0,0,0.]);TOP=np.array([0,0,0,1.,5.,.02,.02,.5])
def acc(x,u,q,m):  # M z = h を消去で解く（casadi と numpy の両方で使う）
  p,mu,nu,c0,k0,c1,c2,k2=[q[i] for i in range(8)];a,b,v,A,B=x[1],x[2],x[3],x[4],x[5];m2=mu*nu;ca_,cb,cd,sd=m.cos(a),m.cos(b),m.cos(a-b),m.sin(a-b);T=-k2*(b-a)-c2*(B-A)
  M=[[1+mu,l*mu*ca_,l*m2*cb],[l*mu*ca_,l*l*mu,l*l*m2*cd],[l*m2*cb,l*l*m2*cd,l*l*m2]]
  h=[l*mu*A*A*m.sin(a)+l*m2*B*B*m.sin(b)+p*u-c0*v-k0*x[0],l*(g*mu*m.sin(a)-l*m2*B*B*sd)-c1*A-T,l*m2*(g*m.sin(b)+l*A*A*sd)+T]
  (s,o,t),(_,d,e),(_,_,f)=M;D=s*(d*f-e*e)-o*(o*f-e*t)+t*(o*e-d*t)
  r0,r1,r2=h;return [(r0*(d*f-e*e)-o*(r1*f-e*r2)+t*(r1*e-d*r2))/D,(s*(r1*f-e*r2)-r0*(o*f-e*t)+t*(o*r2-r1*t))/D,(s*(d*r2-r1*e)-o*(o*r2-r1*t)+r0*(o*e-d*t))/D]
def f(x,u,q):return np.vstack([x[3:],np.array(acc(x,u,q,np))])
def step(x,u,q,h):
  a=f(x,u,q);b=f(x+h/2*a,u,q);c=f(x+h/2*b,u,q);d=f(x+h*c,u,q);return x+h/6*(a+2*b+2*c+d)
_x,_u,_q=ca.SX.sym('x',6),ca.SX.sym('u'),ca.SX.sym('q',8);_f=ca.Function('f',[_x,_u,_q],[ca.vertcat(_x[3:],*acc(_x,_u,_q,ca))]);_y=_x
for _ in range(2):
  a=_f(_y,_u,_q);b=_f(_y+.005*a,_u,_q);c=_f(_y+.005*b,_u,_q);d=_f(_y+.01*c,_u,_q);_y=_y+.01/6*(a+2*b+2*c+d)
FD=ca.Function('F',[_x,_u,_q],[_y]);JD=ca.Function('J',[_x,_u,_q],[ca.jacobian(_y,_x),ca.jacobian(_y,_u)])
def plan(q,X0,U0):
  best=None
  for T in(3.,4.):
    N=round(T/.02);o=ca.Opti();X=o.variable(6,N+1);U=o.variable(N);o.subject_to(X[:,1:]==FD.map(N)(X[:,:-1],U.T,ca.repmat(ca.DM(q),1,N)));o.subject_to(X[:,0]==[0,np.pi,np.pi,0,0,0]);o.subject_to(X[:,N]==0);o.subject_to(o.bounded(-.9,X[0,:],.9));o.subject_to(o.bounded(-15,U,15))
    J=.02*(.1*ca.sumsqr(U)+.05*ca.sumsqr(X[4:,:]));o.minimize(J);t=np.linspace(0,1,N+1);s=np.linspace(0,1,X0.shape[1])
    o.solver('ipopt',{'print_time':0},{'print_level':0,'max_iter':400,'max_cpu_time':12,'sb':'yes'})
    for k in range(3):
      if k==0:o.set_initial(X,np.array([np.interp(t,s,r) for r in X0]));o.set_initial(U,np.interp(t[:-1],s[:-1],U0))
      else:
        r=np.random.default_rng(k);o.set_initial(X,np.vstack([.3*np.sin(np.linspace(0,r.uniform(5,16),N+1)),np.pi*(1-t),np.pi*(1-t),np.zeros((3,N+1))]));o.set_initial(U,r.normal(0,3,N))
      try:z=o.solve();best=(z.value(X),z.value(U));break
      except RuntimeError:pass
    if best:return best
  return None
def gains(q,X,U):
  Q=np.diag([10.,100,100,1,1,1]);R=np.array([[.1]]);A,B=[np.array(v) for v in JD(np.zeros(6),0,q)];S=dare(A,B,Q,R);K=np.linalg.solve(R+B.T@S@B,B.T@S@A).ravel();Ks=[]
  for k in range(len(U)-1,-1,-1):
    a,b=[np.array(v) for v in JD(X[:,k],U[k],q)];G=np.linalg.solve(R+b.T@S@b,b.T@S@a);S=Q+a.T@S@(a-b@G);S=(S+S.T)/2;Ks.append(G.ravel())
  return np.array(Ks[::-1]),K
def trial(X,U,Ks,K,q,rng):
  x=np.zeros((6,1));x[1:3]=np.pi+np.radians(rng.uniform(-1,1,(2,1)));Y=[];V=[];ok=True;N=len(U)
  for k in range(450):
    y=x[:,0]+SIG*rng.normal(size=6);u=U[k]-Ks[k]@(y-X[:,k]) if k<N else -K@y;u=float(np.clip(u,-20,20));Y.append(y);V.append(u)
    for _ in range(10):x=step(x,u,q,.002)
    if abs(x[0,0])>1 or abs(x[3:]).max()>60:ok=False;break
  return bool(ok and abs(x[1:3]).max()<.1),np.array(Y),np.array(V)
def fit(data,q0,mode):
  A=np.concatenate([Y[:-1] for Y,_ in data]).T;B=np.concatenate([Y[1:] for Y,_ in data]).T;V=np.concatenate([V[:-1] for _,V in data]);n=3 if mode=='mass' else 8;sc=np.array([1,.4,.5,1,5,.02,.02,.5])[:n]
  def res(w):
    q=np.r_[w*sc,np.zeros(8-n)];x=A
    for _ in range(2):x=step(x,V,q,.01)
    return ((x-B)[3:]/np.array([[.02],[.05],[.05]])).ravel()
  lo=np.array([.1,.1,.1]+[0]*5)[:n];hi=np.array([5,5,1.9]+[4]*5)[:n];s=least_squares(res,np.clip(q0[:n]/sc,lo+1e-3,hi-1e-3),bounds=(lo,hi),loss='soft_l1');return np.r_[s.x*sc,np.zeros(8-n)]
def world(w):
  rng=np.random.default_rng(500+w);p=np.array([1,.2,.2,1.])*(1+rng.uniform(-.5,.5,4));sd=TOP[3:]*rng.uniform(0,1,5);return np.r_[p[3]/p[0],(p[1]+p[2])/p[0],p[2]/(p[1]+p[2]),sd/p[0]],rng
if __name__=='__main__':
  D=np.load('swingup.npz');X0,U0=D['X2'],D['U2'];n=int(sys.argv[1]);mode=sys.argv[2];out=[];sc=np.array([1,.4,.5,1,5,.02,.02,.5])
  for w in range(n):
    qt,rng=world(w);q=NOM.copy();X,U=X0,U0;data=[];log=[];t0=time.time()
    for k in range(6):
      Ks,K=gains(q,X,U);ok,Y,V=trial(X,U,Ks,K,qt,rng);data.append((Y,V));log.append(dict(ok=ok,err=(np.abs(q-qt)/sc).tolist(),noplan=False))
      if ok:break
      q=fit(data,q,mode);z=plan(q,X,U)
      if z is None:log[-1]['noplan']=True;break
      X,U=z
    out.append(dict(q=qt.tolist(),log=log));print(w,mode,[('o' if a['ok'] else 'x')+f"{max(a['err'][:3]):.2f}/{max(a['err'][3:]):.2f}" for a in log],'計画なし' if log[-1]['noplan'] else '',round(time.time()-t0,1),flush=True)
  k=[len(a['log']) if a['log'][-1]['ok'] else 99 for a in out];print(mode,{i:k.count(i) for i in sorted(set(k))});json.dump(out,open(f'learn_sd_{mode}.json','w'))
