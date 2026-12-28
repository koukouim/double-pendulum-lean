# 比 (p1=ρ/M, μ=(m1+m2)/M, ν=m2/(m1+m2)) が相対誤差 d まで不確かなとき，1つの W で保証できる範囲
import numpy as np,cvxpy as cp,sys,warnings;warnings.filterwarnings('ignore')
from scipy.optimize import minimize
K=np.array([10,-248,354,16,-8,58.]);e=np.eye(9);l,g=.5,9.8
def terms(box,d):
  A,B,D,Wa,Wb=box;p1,mu,nu=1.,.4,.5;h1,hm,hn=d*p1,d*mu,d*nu
  def iv(lo,hi):return (lo+hi)/2,(hi-lo)/2
  ca,cb,cd=(1-A*A/2,1),(1-B*B/2,1),(1-D*D/2,1);m=(mu-hm,mu+hm);n=(nu-hn,nu+hn);m2=(m[0]*n[0],m[1]*n[1]);pr=lambda a,b:(a[0]*b[0],a[1]*b[1]);sy=lambda b,w:(-b[1]*w,b[1]*w)
  one=(1.,1.);T=[(0,-1,(1+m[0],1+m[1]),e[6]),(0,-l,pr(m,ca),e[7]),(0,-l,pr(m2,cb),e[8]),(0,l,sy(m,Wa*A),e[4]),(0,l,sy(m2,Wb*B),e[5]),(0,1,(p1-h1,p1+h1),np.r_[-K,0,0,0]),
   (1,-1,ca,e[6]),(1,-l,one,e[7]),(1,-l,pr(n,cd),e[8]),(1,g,(1-A*A/6,1),e[1]),(1,l,sy(n,Wb*D),e[5]),
   (2,-1,cb,e[6]),(2,-l,cd,e[7]),(2,-l,one,e[8]),(2,g,(1-B*B/6,1),e[2]),(2,l,sy(one,Wa*D),e[4])]
  E=np.zeros((3,9));O=[]
  for i,c,(lo,hi),v in T:
    c0,h=iv(lo,hi);E[i]+=c*c0*v
    if h>1e-12:O.append((i,abs(c)*h,v))
  return E,O
def solve(box,d,rho=.3,kap=.2,full=False):
  E0,T=terms(box,d);P=cp.Variable((6,6),symmetric=True);G=cp.Variable((9,3));s=cp.Variable(len(T));t=cp.Variable()
  Ph=np.zeros((9,6));Ph[:6]=np.eye(6);Vh=np.zeros((6,9));Vh[:3,3:6]=np.eye(3);Vh[3:,6:]=np.eye(3)
  X=Ph@P@Vh;Q=X+X.T+kap*Ph@P@Ph.T+G@E0+E0.T@G.T+sum(s[j]*h*np.outer(v,v) for j,(i,h,v) in enumerate(T))
  L=cp.vstack([np.sqrt(h)*G[:,i] for i,h,v in T]);c=[cp.bmat([[Q,L.T],[L,-cp.diag(s)]])<<-1e-7*np.eye(9+len(T))];ee=np.eye(6)
  for v,b in((ee[1],box[0]),(ee[2],box[1]),(ee[1]-ee[2],box[2]),(ee[4],box[3]),(ee[5],box[4]),(K,20),(ee[0],1)):c.append(P>>np.outer(v,v)/b**2)
  for v in([0,1,1,0,0,0],[0,rho,-rho,0,0,0]):c.append(cp.quad_form(np.array(v,float),P)<=t)
  p=cp.Problem(cp.Minimize(t),c)
  try:p.solve(solver=cp.CLARABEL)
  except Exception:return 1e9
  return t.value if p.status in('optimal','optimal_inaccurate') else 1e9
if __name__=='__main__':
  x=np.log([.22,.15,.11,1.7,.8])
  for d in(0,.01,.02,.05,.08,.12):
    best=(1e9,x)
    for x0 in(x,x-.5,x-1.2):
      r=minimize(lambda y:np.log(min(solve(np.exp(y),d),1e12)),x0,method='Nelder-Mead',options=dict(maxfev=110,xatol=1e-2,fatol=1e-2))
      if r.fun<best[0]:best=(r.fun,r.x)
    if best[0]>20:print(d,'なし',flush=True);continue
    x=best[1];s=np.degrees(np.exp(-best[0]/2));print(f'誤差±{d:.0%}: 同じ向き {s:.2f}°, 逆向き {.3*s:.2f}°',flush=True)
