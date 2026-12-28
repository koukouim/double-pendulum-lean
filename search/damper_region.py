# 第 5 回の試作：ヒンジにダンパーが加わると，第 4 回の保証が成り立たなくなること，作り直した範囲の大きさ（数値の見込み）
from learn_sd import *
from learn_sd import _x,_u,_q,_f
from scipy.linalg import solve_continuous_are as care
import robust_region_sd as R
KI=np.array([10,-248,354,16,-8,58.]);J=ca.Function('J',[_x,_u,_q],[ca.jacobian(_f(_x,_u,_q),_x),ca.jacobian(_f(_x,_u,_q),_u)])
def AB(c):q=NOM.copy();q[5]=q[6]=c;return [np.array(v) for v in J(np.zeros(6),0,q)]
def mx(c,K):A,B=AB(c);return np.linalg.eigvals(A-B@K[None]).real.max()
lo,hi=0,.1
for _ in range(40):
  m=(lo+hi)/2;lo,hi=(m,hi) if mx(m,KI)<0 else (lo,m)
print('第1回ゲインが線形で不安定になる c1=c2',lo,flush=True)
for c in(0,.01,.02,.03,.04):   # W<1000 の中（2本とも同じ向き 5度, 1度）から LQR だけ
  q=NOM.copy();q[5]=q[6]=c;r=[]
  for d in(1,5):
    x=np.zeros((6,1));x[1:3]=np.radians(d)
    for k in range(6000):
      x=step(x,-KI@x,q,.002)
      if abs(x[1:3]).max()>1.5 or not np.isfinite(x).all():break
    r.append((d,'倒れた %.1f秒'%(k*.002) if abs(x[1:3]).max()>1.5 or not np.isfinite(x).all() else '戻る'))
  print(c,r,flush=True)
c0=.05;A,B=AB(c0);P=care(A,B,np.diag([1.,300,300,1,10,10]),[[.3]]);R.K=np.round((B.T@P/.3).ravel());print('c=.05 用のゲイン',R.K,'実部',mx(c0,R.K),flush=True)
x=np.log([.15,.1,.08,1.2,.6])
for dc in(0,.0025,.005,.01):
  for dm in(0,.02):
    Q=[(1-dm,1+dm),(.4-.4*dm,.4+.4*dm),(.5-.5*dm,.5+.5*dm),(0,0),(0,0),(c0-dc,c0+dc),(c0-dc,c0+dc),(0,0)]
    f,y=R.best(Q,[x,x-.7]);print(f'c=0.05±{dc} 質量・力±{dm:.0%}', '見つからない' if f>15 else '同じ %.2f 逆 %.2f'%(np.degrees(np.exp(-f/2)),.3*np.degrees(np.exp(-f/2))),flush=True)
