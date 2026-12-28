# 学んだモデルに合わせてゲイン K を作り直したときの，保証できる範囲（数値の見込み）
import sys;sys.path.insert(0,'.')
import robust_region_sd as R, learn_sd as S,numpy as np
from scipy.linalg import solve_continuous_are as care
import casadi as ca
q=R.MID;J=ca.Function('J',[S._x,S._u,S._q],[ca.jacobian(S._f(S._x,S._u,S._q),S._x),ca.jacobian(S._f(S._x,S._u,S._q),S._u)]);A,B=[np.array(v) for v in J(np.zeros(6),0,q)]
print('第1回の K の固有値 実部max',np.linalg.eigvals(A-B@R.K[None]).real.max().round(3))
cand={}
for nm,(Q,r) in dict(same=([10,100,100,1,1,1],.1),soft=([10,100,100,1,1,1],1.),mid=([1,300,300,1,10,10],.3)).items():
  P=care(A,B,np.diag(np.array(Q,float)),[[r]]);cand[nm]=(B.T@P/r).ravel()
for nm,K in cand.items():
  R.K=np.round(K);print(nm,R.K,'実部max',np.linalg.eigvals(A-B@R.K[None]).real.max().round(3),flush=True)
  x=np.log([.12,.09,.07,1.,.5])
  for d in(0,.02,.05,.1):
    f,y=R.best(R.iv(d),[x,x-1.])
    if f>15:print('  誤差',d,'見つからない',flush=True);break
    s=np.degrees(np.exp(-f/2));x=y;print(f'  誤差 {d:.0%} 同じ {s:.2f} 逆 {.3*s:.2f}',flush=True)
