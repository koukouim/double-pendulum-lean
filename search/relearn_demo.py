# 第 5 回：抵抗が加わった振子の，失敗 -> 学習 -> 計画し直し -> 2 つの検査 -> 引き継ぎ（全体のシミュレーション）
import json,sys,time
from damper_learn import *
PN=np.array(json.load(open('damper.json'))['new']['P'],float);KN=np.array([3,-541,615,8,-12,77.])
CAND=[([1,0,0,0,0],.99,1.01),([0,1,0,0,0],.392,.408),([0,-.51,1,0,0],-9,0),([0,-.49,1,0,0],0,9),([0,0,0,1,0],.038,.062),([0,0,0,0,1],.038,.062)]
SIGN=np.array([[int(b) for b in f'{i:06b}'] for i in range(64)])*2-1
ETA=np.sqrt(max((s*NB)@PN@(s*NB) for s in SIGN));LINE=(np.sqrt(1000)-ETA)**2   # 測定誤差の分だけ検査の線を下げる（第 4 回の定理 6 と同じ考え方）
BND=[(.2,3),(.05,2),(.02,1.5),(0,1),(0,1)]
def bound(A,b,v):
  """max v·phi を解く。使う式を少しずつ足す（最後に全部の式を満たすことを確かめるので，結果は全部を使った場合と同じ）"""
  idx=set(range(0,len(b),max(1,len(b)//150)))
  for _ in range(60):
    i=np.array(sorted(idx));r=linprog(-np.array(v,float),A_ub=A[i],b_ub=b[i],bounds=BND,method='highs')
    if r.status!=0:return np.nan
    g=A@r.x-b;w=np.argsort(-g)[:25];w=w[g[w]>1e-9]
    if len(w)==0:return -r.fun
    idx|=set(w.tolist())
  return np.nan
def check1(rows):
  A=np.concatenate([r[0] for r in rows]);b=np.concatenate([r[1] for r in rows]);n=np.linalg.norm(A*np.array([1,.4,.2,.05,.05]),axis=1);k=n>1e-9;A,b=A[k]/n[k,None],b[k]/n[k]
  L=np.array([(-bound(A,b,-np.array(c[0],float)),bound(A,b,c[0])) for c in CAND]);return all(lo>=c[1] and hi<=c[2] for (lo,hi),c in zip(L,CAND)),L
def attempt(X,U,Ks,K,q,rng,d0,old,handoff=True,T=9.,sub=10):
  x=np.zeros((6,1));x[1:3]=np.pi+np.radians(d0);Y=[];V=[];H=[];on=None;ok=True;N=len(U);L=None;log=[];wait=0
  for k in range(round(T/DT)):
    y=x[:,0]+NB*rng.uniform(-1,1,6);Y.append(y)
    if handoff and on is None and k>=wait and y@PN@y<LINE:
      c,L=check1(old+[candidates(np.array(Y),np.array(V))]);log.append((k*DT,bool(c)))
      wait=k+10   # 検査1 に落ちたら 0.2 秒後にもう一度
      if c:on=k*DT
    u=(U[k]-Ks[k]@(y-X[:,k]) if k<N else -K@y);u=float(np.clip(u,-20,20))
    for _ in range(sub):
      if on is not None:u=float(np.clip(-KN@(x[:,0] if handoff=='ideal' else y),-20,20))
      H.append(np.r_[x[:,0],u]);x=step(x,u,q,DT/sub)
    V.append(u)
    if abs(x[0,0])>1 or abs(x[3:]).max()>60:ok=False;Y.append(x[:,0]+NB*rng.uniform(-1,1,6));break
  else:Y.append(x[:,0]+NB*rng.uniform(-1,1,6))
  return dict(ok=bool(ok and abs(x[1:3]).max()<.1),Y=np.array(Y),V=np.array(V),H=np.array(H),on=on,L=L,log=log)
def story(c,seed,verbose=False,mode=True):
  D=np.load('swingup.npz');X,U=D['X2'],D['U2'];q=NOM.copy();q[5],q[6]=c;rng=np.random.default_rng(seed);est=NOM.copy();data=[];rows=[];out=[]
  for t in range(6):
    Ks,K=gains(est,X,U);o=attempt(X,U,Ks,K,q,rng,rng.uniform(-1,1,(2,1)),rows,handoff=mode if t else False);o['est']=est.copy();o['plan']=(X,U);out.append(o)
    if o['on'] is not None:break
    # 立っても検査 1 を通らなければ保証はない。最初の 4 秒のデータを足して，もう一度振り上げる
    n=min(len(o['V']),200);data.append((o['Y'][:n],o['V'][:n]));rows.append(candidates(o['Y'][:n+1],o['V'][:n]));est=fit5(data,est);o['after']=check1(rows)
    z=plan(est,X,U)
    if z is None:break
    X,U=z
  return out
if __name__=='__main__':
  print('検査の線',LINE,'eta',ETA)
  t0=time.time();o=story((.05,.05),1);print('時間',time.time()-t0)
  for i,a in enumerate(o):print(i+1,'立てた',a['ok'],'終わり',len(a['V'])*DT,'引き継ぎ',a['on'],a['log'][:3],'推定',a['est'][[0,1,2,5,6]].round(4));print('   失敗後の検査1',a.get('after',(None,))[0],(a['after'][1].round(4).tolist() if 'after' in a else ''));print('   引き継ぎ時の候補',None if a['L'] is None else a['L'].round(4).tolist())
  a=o[-1];h=a['H'];print('最大力',abs(h[:,6]).max(),'台車',abs(h[:,0]).max(),'最後',h[-1].round(4))
