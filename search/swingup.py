# 振り上げ：軌道の最適化，時変 LQR による追従，W < 1000 での切り替え。N 本の振子に対応（既定は 2 本）
# 'n3_first' は，最初に見つかった局所解をそのまま使う場合（比較用）
# 使い方: python swingup.py  -> swingup.json, swingup.npz（casadi, numpy, scipy が必要）
import casadi as ca,numpy as np,json
from scipy.linalg import solve_discrete_are as dare
g,L=9.8,.5;NOM=lambda n:np.array([1.]+[.2]*n+[1.])  # 台車, おもり, 力の倍率
def rates(x,u,p,n,m):  # m: casadi または numpy。numpy では x は (2n+2, 個数)
  s=[sum(p[1+j] for j in range(i,n)) for i in range(n)];q,w=x[1:n+1],x[n+2:]
  M=[[None]*(n+1) for _ in range(n+1)];h=[p[n+1]*u]+[0]*n;M[0][0]=p[0]+s[0]
  for i in range(n):
    M[0][i+1]=M[i+1][0]=s[i]*L*m.cos(q[i]);h[0]=h[0]+s[i]*L*w[i]**2*m.sin(q[i]);h[i+1]=g*s[i]*L*m.sin(q[i])
    for j in range(n):
      k=s[max(i,j)]*L*L;M[i+1][j+1]=k*m.cos(q[i]-q[j]);h[i+1]=h[i+1]-k*w[j]**2*m.sin(q[i]-q[j])
  return M,h
def f(x,u,p,n):
  M,h=rates(x,u,p,n,np);B=x.shape[1];o=np.ones(B)
  Mt=np.array([[e*o for e in r] for r in M]).transpose(2,0,1);H=np.array([e*o for e in h]).T[:,:,None]
  return np.vstack([x[n+1:],np.linalg.solve(Mt,H)[:,:,0].T])
def step(x,u,p,n,h):
  uf=u if callable(u) else (lambda _:u)
  a=f(x,uf(x),p,n);y=x+h/2*a;b=f(y,uf(y),p,n);y=x+h/2*b;c=f(y,uf(y),p,n);y=x+h*c;d=f(y,uf(y),p,n);return x+h/6*(a+2*b+2*c+d)
def sym(n,dt=.02):
  nx=2*n+2;x,u,p=ca.SX.sym('x',nx),ca.SX.sym('u'),NOM(n)
  M,h=rates([x[i] for i in range(nx)],u,p,n,ca);MM=ca.vertcat(*[ca.horzcat(*r) for r in M])
  fc=ca.Function('f',[x,u],[ca.vertcat(x[n+1:],ca.solve(MM,ca.vertcat(*h)))])
  y=x
  for _ in range(round(dt/.01)):
    a=fc(y,u);b=fc(y+.005*a,u);c=fc(y+.005*b,u);d=fc(y+.01*c,u);y=y+.01/6*(a+2*b+2*c+d)
  F=ca.Function('F',[x,u],[y]);J=lambda G:ca.Function('J',[x,u],[ca.jacobian(G,x),ca.jacobian(G,u)])
  return fc,F,J(fc(x,u)),J(F(x,u))
def plan(n,T,um,xm=.9,dt=.02,seeds=1):
  _,F,_,_=sym(n,dt);N=round(T/dt);nx=2*n+2;o=ca.Opti();X=o.variable(nx,N+1);U=o.variable(N)
  o.subject_to(X[:,1:]==F.map(N)(X[:,:-1],U.T));o.subject_to(X[:,0]==[0]+[np.pi]*n+[0]*(n+1));o.subject_to(X[:,N]==0)
  o.subject_to(o.bounded(-xm,X[0,:],xm));o.subject_to(o.bounded(-um,U,um))
  o.minimize(dt*(.1*ca.sumsqr(U)+.05*ca.sumsqr(X[n+1:,:])))
  s=np.linspace(1,0,N+1);J=dt*(.1*ca.sumsqr(U)+.05*ca.sumsqr(X[n+1:,:]))
  o.solver('ipopt',{'print_time':0},{'print_level':0,'max_iter':1500,'max_cpu_time':60,'sb':'yes'});best=None
  for k in range(seeds):  # 局所最適解なので，初期値を変えて最も安いものを選ぶ
    r=np.random.default_rng(k);w=9 if k==0 else r.uniform(5,16);amp=.3 if k==0 else r.uniform(-.5,.5)
    o.set_initial(X,np.vstack([amp*np.sin(np.linspace(0,w,N+1))]+[np.pi*s]*n+[np.zeros((n+1,N+1))]));o.set_initial(U,r.normal(0,3*(k>0),N))
    try:z=o.solve()
    except RuntimeError:continue
    if best is None or z.value(J)<best[2]:best=(z.value(X),z.value(U),z.value(J))
  print('n',n,'cost',best[2],flush=True);return best[:2]
def track(n,X,U,dt=.02):  # 離散時間の LQR。終端は直立での定常解
  _,_,_,Jd=sym(n,dt);nx=2*n+2;A,B=[np.array(v) for v in Jd(np.zeros(nx),0)];Q=np.diag([10.]+[100.]*n+[1.]*(n+1));R=np.array([[.1]])
  S=dare(A,B,Q,R);K=np.linalg.solve(R+B.T@S@B,B.T@S@A).ravel();Ks=[]
  for k in range(len(U)-1,-1,-1):
    a,b=[np.array(v) for v in Jd(X[:,k],U[k])];G=np.linalg.solve(R+b.T@S@b,b.T@S@a);S=Q+a.T@S@(a-b@G);S=(S+S.T)/2;Ks.append(G.ravel())
  return np.array(Ks[::-1]),K
KI=np.array([10,-248,354,16,-8,58.]);PR=np.array(json.load(open('region.json'))['P'],float)
W=lambda x:np.einsum('ib,ij,jb->b',x,PR,x)
def run(n,X,U,Ks,K,x0,p,um,fb=True,switch=False,T=9.,rec=False,dt=.02):
  # 20 ms ごとに W を調べ（n=2 のとき），1000 未満なら整数ゲインの LQR に切り替える
  x=x0.copy();B=x.shape[1];on=np.zeros(B,bool);ts=np.full(B,np.nan);xm=np.abs(x[0]);H=[];UU=[];dead=np.zeros(B,bool);u_after=np.zeros(B)
  for k in range(round(T/dt)):
    if switch:
      new=(~on)&(W(x)<1000);ts[new]=k*dt;on|=new
    if k<len(U):v=U[k]-(Ks[k]@(x-X[:,[k]]) if fb else 0)
    else:v=-K@x
    v=np.clip(v,-um,um)
    for i in range(round(dt/.002)):
      if rec:H.append(x.copy());UU.append(np.where(on,-KI@x if n==2 else 0,v))
      if switch:u_after=np.maximum(u_after,np.where(on,np.abs(KI@x),0));uf=lambda y:np.where(on,-KI@y,v)
      else:uf=v
      x=step(x,uf,p,n,.002);bad=~np.isfinite(x).all(0)|(np.abs(x).max(0)>100);dead|=bad;x[:,bad]=0;xm=np.maximum(xm,np.abs(x[0]))
  ok=(~dead)&(np.abs(x).max(0)<.05);r=dict(ok=ok,cart=np.where(dead,np.inf,xm),ts=ts,u_after=u_after)
  if rec:r.update(H=np.array(H),U=np.array(UU))
  return r
def hang(n,B,d,rng):
  x=np.zeros((2*n+2,B));x[1:n+1]=np.pi+np.radians(rng.uniform(-d,d,(n,B)));return x
if __name__=='__main__':
  out={};B=1000;save={}
  for key,n,um,T,sat,seeds in(('n2',2,15,3.,20,8),('n3',3,15,4.,20,8),('n3_first',3,15,4.,20,1)):
    X,U=plan(n,T,um,seeds=seeds);Ks,K=track(n,X,U);r={};rng=np.random.default_rng(1);sw=n==2
    r['plan']=dict(umax=abs(U).max(),cart=abs(X[0]).max(),work=float((U*np.diff(X[0])).sum()),travel=float(abs(np.diff(X[0])).sum()))
    def go(nm,x0,p,**kw):
      q=run(n,X,U,Ks,K,x0,p,sat,switch=sw and kw.get('fb',True),**kw);r[nm]=dict(ok=int(q['ok'].sum()),ok_cart1=int((q['ok']&(q['cart']<=1.)).sum()),of=x0.shape[1],cart_max_ok=float(q['cart'][q['ok']].max()) if q['ok'].any() else None,ts=[float(np.nanmin(q['ts'])),float(np.nanmedian(q['ts'])),float(np.nanmax(q['ts']))] if sw and np.isfinite(q['ts']).any() else None,u_after=float(q['u_after'].max()));print(key,nm,r[nm],flush=True)
    p=[np.full(1,v) for v in NOM(n)];go('nominal',hang(n,1,0,rng),p)
    P0=[np.full(B,v) for v in NOM(n)]
    go('open_1deg',hang(n,B,1,rng),P0,fb=False)
    for d in(1,5,10,20):go(f'init_{d}deg',hang(n,B,d,rng),P0)
    for e in(.05,.10,.15,.30,.50):go(f'param_{int(e*100)}',hang(n,B,0,rng),[v*(1+rng.uniform(-e,e,B)) for v in NOM(n)])
    print(key,'plan',r['plan']);out[key]=r;key!='n3_first' and save.update({f'X{n}':X,f'U{n}':U,f'Ks{n}':Ks,f'K{n}':K})
  json.dump(out,open('swingup.json','w'),indent=1);np.savez('swingup.npz',**save)
