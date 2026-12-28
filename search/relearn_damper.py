# 第 5 回の試作：第 4 回の振子のヒンジに，あとからダンパー c1, c2 が加わった場合（学習器は c1, c2 と 3 つの比を学ぶ。ばねと台車のダンパーは 0）
import sys
from learn_sd import *
def fit5(data,q0):
  A=np.concatenate([Y[:-1] for Y,_ in data]).T;B=np.concatenate([Y[1:] for Y,_ in data]).T;V=np.concatenate([V[:-1] for _,V in data]);sc=np.array([1,.4,.5,.02,.02]);ix=[0,1,2,5,6]
  def full(w):q=np.zeros(8);q[ix]=w*sc;return q
  def res(w):
    x=A
    for _ in range(2):x=step(x,V,full(w),.01)
    return ((x-B)[3:]/np.array([[.02],[.05],[.05]])).ravel()
  return full(least_squares(res,np.clip(q0[ix]/sc,[.11,.11,.11,1e-3,1e-3],9),bounds=([.1,.1,.1,0,0],[5,5,1.9,10,10]),loss='soft_l1').x)
if __name__=='__main__':
  D=np.load('swingup.npz');X0,U0=D['X2'],D['U2'];cnt={};E=[];O={}
  for w in range(40):
    r=np.random.default_rng(900+w);q=NOM.copy();q[5],q[6]=r.uniform(.02,.08,2);X,U=X0,U0;qe=NOM.copy();data=[];z=1
    Ks0,K0=gains(NOM,X0,U0);O[sum(trial(X0,U0,Ks0,K0,q,r)[0] for _ in range(3))]=O.get(0,0)+1
    for t in range(6):
      Ks,K=gains(qe,X,U);ok,Y,V=trial(X,U,Ks,K,q,r);data.append((Y,V))
      if ok:break
      qe=fit5(data,qe);z=plan(qe,X,U)
      if t==0:E.append(np.r_[np.abs(qe-q)[:3]/NOM[:3],np.abs(qe-q)[5:7]/q[5:7]])
      if z is None:break
      X,U=z
    k=t+1 if ok else ('計画なし' if z is None else '失敗');cnt[k]=cnt.get(k,0)+1;print(w,q[5:7].round(3),k,flush=True)
  print('学ばない振子が3回中に立てた回数の内訳',O);print('学ぶ振子 何回目で成功',cnt);print('1 回の失敗のあとの相対誤差（p1,mu,nu,c1,c2）中央値',np.median(E,0).round(3),'最大',np.max(E,0).round(3))
