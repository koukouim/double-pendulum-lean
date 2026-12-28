# 第 5 回：抵抗が加わると第 4 回の制御器がどうなるか（雑音なし）-> damper_break.json
from learn_sd import *
from learn_sd import _x,_u,_q,_f
PO=np.array(json.load(open('region.json'))['P'],float);KI=np.array([10,-248,354,16,-8,58.]);KN=np.array([3,-541,615,8,-12,77.])
J=ca.Function('J',[_x,_u,_q],[ca.jacobian(_f(_x,_u,_q),_x),ca.jacobian(_f(_x,_u,_q),_u)])
def par(c):q=NOM.copy();q[5]=q[6]=c;return q
def rate(c,K):A,B=[np.array(v) for v in J(np.zeros(6),0,par(c))];return float(np.linalg.eigvals(A-B@K[None]).real.max())
def catch(c,d,K,T=20.):
  x=np.zeros((6,1));x[1:3]=np.radians(d);H=[x[:,0].copy()]
  for k in range(round(T/.002)):
    x=step(x,-K@x,par(c),.002);H.append(x[:,0].copy())
    if not np.isfinite(x).all() or abs(x[1:3]).max()>1.5:return np.array(H),(k+1)*.002
  return np.array(H),None
def swing(c,B,X,U,Ks,K,rng):  # 第 4 回の手順：W < 1000 で LQR に切り替え
  x=np.zeros((6,B));x[1:3]=np.pi+np.radians(rng.uniform(-1,1,(2,B)));on=np.zeros(B,bool);dead=on.copy()
  for k in range(450):
    on|=(np.einsum('ib,ij,jb->b',x,PO,x)<1000)&~dead;v=np.clip(U[k]-Ks[k]@(x-X[:,[k]]) if k<len(U) else -K@x,-20,20)
    for _ in range(10):
      x=step(x,np.where(on,np.clip(-KI@x,-20,20),v),par(c),.002);bad=~np.isfinite(x).all(0)|(abs(x[0])>1)|(abs(x[3:]).max(0)>60);dead|=bad;x[:,bad]=0
  return int((~dead&(abs(x[1:3]).max(0)<.05)).sum())
if __name__=='__main__':
  D=np.load('swingup.npz');X,U=D['X2'],D['U2'];Ks,K=gains(NOM,X,U);out={}
  lo,hi=0,.1
  for _ in range(40):m=(lo+hi)/2;lo,hi=(m,hi) if rate(m,KI)<0 else (lo,m)
  out['境目']=lo;out['catch']={str(c):{str(d):catch(c,d,KI)[1] for d in(.1,1,3,5)} for c in(0,.02,.03,.04,.05)};out['catch_new']={str(c):{str(d):catch(c,d,KN)[1] for d in(1,3)} for c in(.038,.05,.062)}
  out['swing']={str(c):swing(c,200,X,U,Ks,K,np.random.default_rng(0)) for c in(0,.005,.01,.015,.02,.03,.05)};print(json.dumps(out,ensure_ascii=False,indent=1));json.dump(out,open('damper_break.json','w'),ensure_ascii=False)
