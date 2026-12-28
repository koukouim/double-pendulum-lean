# 変数 zeta=(x,z), z=加速度. M(θ)z = N(θ)x - e0 Kx を満たすとき 2x'P[vel;z] <= -k x'Px を，乗数 G と AM-GM で1つの行列不等式にする
import numpy as np,cvxpy as cp
from scipy.optimize import minimize
K=np.array([10,-248,354,16,-8,58.])
e=np.eye(9)
def terms(A,B,D,Wa,Wb):
  # (式, 係数中心, 半幅, 座標ベクトル) : 式の右辺-左辺 に c*θ*coord が入る
  cA,cB,cD=1-A*A/4,1-B*B/4,1-D*D/4;hA,hB,hD=A*A/4,B*B/4,D*D/4
  sA,sB=1-A*A/12,1-B*B/12;qA,qB=A*A/12,B*B/12
  T=[(0,-.2,cA,hA,e[7]),(0,-.1,cB,hB,e[8]),(0,.2,0,Wa*A,e[4]),(0,.1,0,Wb*B,e[5]),
     (1,-.2,cA,hA,e[6]),(1,-.05,cD,hD,e[8]),(1,1.96,sA,qA,e[1]),(1,-.05,0,Wb*D,e[5]),
     (2,-.1,cB,hB,e[6]),(2,-.05,cD,hD,e[7]),(2,.98,sB,qB,e[2]),(2,.05,0,Wa*D,e[4])]
  E0=np.zeros((3,9));E0[0,6]=-1.4;E0[0,:6]=-K;E0[1,7]=-.1;E0[2,8]=-.05
  for i,c,m,h,v in T:E0[i]+=c*m*v
  return E0,[(i,abs(c)*h,v) for i,c,m,h,v in T]
def solve(box,kap=.2,dirs=None,full=False):
  A,B,D,Wa,Wb=box;E0,T=terms(*box)
  P=cp.Variable((6,6),symmetric=True);G=cp.Variable((9,3));s=cp.Variable(len(T));t=cp.Variable()
  Ph=np.zeros((9,6));Ph[:6]=np.eye(6);Vh=np.zeros((6,9));Vh[:3,3:6]=np.eye(3);Vh[3:,6:]=np.eye(3)
  X=Ph@P@Vh;Q=X+X.T+kap*Ph@P@Ph.T+G@E0+E0.T@G.T
  r=np.array([h for _,h,_ in T])
  Q=Q+sum(s[j]*r[j]*np.outer(v,v) for j,(i,h,v) in enumerate(T))
  L=cp.vstack([np.sqrt(r[j])*G[:,i] for j,(i,h,v) in enumerate(T)])
  c=[cp.bmat([[Q,L.T],[L,-cp.diag(s)]])<<-1e-6*np.eye(9+len(T))]
  ee=np.eye(6)
  for v,b in((ee[1],A),(ee[2],B),(ee[1]-ee[2],D),(ee[4],Wa),(ee[5],Wb),(K,20),(ee[0],1)):c.append(P>>np.outer(v,v)/b**2)
  for d in dirs:c.append(cp.quad_form(np.array(d,float),P)<=t)
  p=cp.Problem(cp.Minimize(t),c)
  try:p.solve(solver=cp.CLARABEL)
  except Exception:return (1e9,None) if full else 1e9
  if p.status not in('optimal','optimal_inaccurate'):return (1e9,None) if full else 1e9
  return (t.value,(P.value,G.value,s.value)) if full else t.value
if __name__=='__main__':
  for nm,dirs in(('same',[[0,1,1,0,0,0]]),('both',[[0,1,1,0,0,0],[0,2.35,-2.35,0,0,0]]),('opp',[[0,1,-1,0,0,0]])):
    best=(1e9,None)
    for x0 in(np.log([.1,.08,.1,.6,.4]),np.log([.15,.1,.15,.9,.5]),np.log([.05,.04,.05,.3,.2])):
      g=lambda y:np.log(min(solve(np.exp(y),dirs=dirs),1e12))
      r=minimize(g,x0,method='Nelder-Mead',options=dict(maxfev=220,xatol=1e-2,fatol=1e-3))
      if r.fun<best[0]:best=(r.fun,r.x)
    t,_=solve(np.exp(best[1]),dirs=dirs,full=True);print(nm,'tilt deg',np.degrees(1/np.sqrt(t)),'box',np.round(np.exp(best[1]),3),flush=True)
