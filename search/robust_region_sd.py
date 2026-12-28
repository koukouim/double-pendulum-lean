# ばねとダンパーのある振子で，8 個の係数に誤差が残るとき，第 1 回のゲインのまま 1 つの W で保証できる範囲（数値の見込み）
import numpy as np,cvxpy as cp,warnings;warnings.filterwarnings('ignore')
from scipy.optimize import minimize
K=np.array([10,-248,354,16,-8,58.]);e=np.eye(9);l,g=.5,9.8
def terms(box,Q):  # Q: 8 個の係数の (下限, 上限)
  A,B,D,Wa,Wb=box;p1,m,n,c0,k0,c1,c2,k2=Q;pr=lambda a,b:(a[0]*b[0],a[1]*b[1]);sy=lambda b,w:(-b[1]*w,b[1]*w);one=(1.,1.);ca,cb,cd=(1-A*A/2,1),(1-B*B/2,1),(1-D*D/2,1);m2=pr(m,n)
  dv=lambda a,b:(a[0]/b[1],a[1]/b[0]);s1=(c1[0]/(m[1]*l),c1[1]/(m[0]*l));r1=e[1]-e[2];r2=e[4]-e[5]
  T=[(0,-1,(1+m[0],1+m[1]),e[6]),(0,-l,pr(m,ca),e[7]),(0,-l,pr(m2,cb),e[8]),(0,l,sy(m,Wa*A),e[4]),(0,l,sy(m2,Wb*B),e[5]),(0,1,p1,np.r_[-K,0,0,0]),(0,-1,c0,e[3]),(0,-1,k0,e[0]),
   (1,-1,ca,e[6]),(1,-l,one,e[7]),(1,-l,pr(n,cd),e[8]),(1,g,(1-A*A/6,1),e[1]),(1,l,sy(n,Wb*D),e[5]),(1,-1,s1,e[4]),(1,-1/l,dv(k2,m),r1),(1,-1/l,dv(c2,m),r2),
   (2,-1,cb,e[6]),(2,-l,cd,e[7]),(2,-l,one,e[8]),(2,g,(1-B*B/6,1),e[2]),(2,l,sy(one,Wa*D),e[4]),(2,1/l,dv(k2,m2),r1),(2,1/l,dv(c2,m2),r2)]
  E=np.zeros((3,9));O=[]
  for i,c,(lo,hi),v in T:
    E[i]+=c*(lo+hi)/2*v
    if hi-lo>1e-9:O.append((i,abs(c)*(hi-lo)/2,v))
  return E,O
def solve(box,Q,rho=.3,kap=.2):
  E0,T=terms(box,Q);P=cp.Variable((6,6),symmetric=True);G=cp.Variable((9,3));s=cp.Variable(len(T));t=cp.Variable();Ph=np.eye(9,6);Vh=np.zeros((6,9));Vh[:3,3:6]=np.eye(3);Vh[3:,6:]=np.eye(3)
  X=Ph@P@Vh;M=X+X.T+kap*Ph@P@Ph.T+G@E0+E0.T@G.T+sum(s[j]*h*np.outer(v,v) for j,(i,h,v) in enumerate(T));L=cp.vstack([np.sqrt(h)*G[:,i] for i,h,v in T])
  c=[cp.bmat([[M,L.T],[L,-cp.diag(s)]])<<-1e-7*np.eye(9+len(T))];ee=np.eye(6)
  for v,b in((ee[1],box[0]),(ee[2],box[1]),(ee[1]-ee[2],box[2]),(ee[4],box[3]),(ee[5],box[4]),(K,20),(ee[0],1)):c.append(P>>np.outer(v,v)/b**2)
  for v in([0,1,1,0,0,0],[0,rho,-rho,0,0,0]):c.append(cp.quad_form(np.array(v,float),P)<=t)
  p=cp.Problem(cp.Minimize(t),c)
  try:p.solve(solver=cp.CLARABEL)
  except Exception:return 1e9
  return t.value if p.status in('optimal','optimal_inaccurate') else 1e9
TOP=np.array([1,.4,.5,1.,5.,.02,.02,.5]);MID=np.r_[1,.4,.5,TOP[3:]/2]
def iv(d,mid=MID):return [(max(m-d*t,0 if i>2 else 1e-3),m+d*t) for i,(m,t) in enumerate(zip(mid,TOP))]
def best(Q,xs):
  b=(1e9,None)
  for x0 in xs:
    r=minimize(lambda y:np.log(min(solve(np.exp(y),Q),1e12)),x0,method='Nelder-Mead',options=dict(maxfev=100,xatol=1e-2,fatol=1e-2))
    if r.fun<b[0]:b=(r.fun,r.x)
  return b
if __name__=='__main__':
  x=np.log([.22,.15,.11,1.7,.8]);cs=[('既知',iv(0)),('誤差2%',iv(.02)),('誤差5%',iv(.05)),('誤差10%',iv(.10)),('重さは既知，ばね・ダンパーは範囲全体',[(1,1),(.4,.4),(.5,.5)]+[(0,t) for t in TOP[3:]])]
  for nm,Q in cs:
    f,y=best(Q,[x,x-.6,x-1.3])
    if f>15:print(nm,'見つからない',flush=True);continue
    s=np.degrees(np.exp(-f/2));print(nm,f'同じ向き {s:.2f} 逆向き {.3*s:.2f}',flush=True)
