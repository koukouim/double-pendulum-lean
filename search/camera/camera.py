"""第 6 回の実験: カメラの画像だけで、失敗から物体の値（質量・力の効き方・抵抗）を学び、HJB の制御則を作り直して振り上げる。

知っているもの: 運動方程式の形、棒の長さ、重力、加えた力、カメラの位置と部品の見た目
知らないもの  : 5 個の値 φ=(ρ, μ, ν, c1, c2)、振子の位置・角度・速度
使い方: python camera.py story 100 | eye | clips | review
"""
import sys,os,json,time,warnings;warnings.filterwarnings('ignore')
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from multiprocessing import Pool
from hjb_par import *
W=2.2;DT=.02;SIG=.02;N=64      # 写る範囲 ±W m、画像の間隔、画素の雑音（標準偏差）、画素数
VS=np.array([3.,1,1]);K=20       # 台車の位置の重み（1 m を 3 rad 相当とみる）、推定に使う区間の枚数
R64=np.array([.00053,.0013,.00155])  # 1 枚から読む姿勢の誤差（m, rad, rad）。eye で測る
# ---- カメラ ----
def seg(px,X,Y,ax,ay,bx,by,r):
  dx,dy=bx-ax,by-ay;k=np.clip(((X-ax)*dx+(Y-ay)*dy)/(dx*dx+dy*dy),0,1);d=np.sqrt((X-ax-k*dx)**2+(Y-ay-k*dy)**2);return np.clip(.5+(r-d)/px,0,1)
def draw(q,n=N):  # 姿勢 (x, θ1, θ2) を絵にする。赤=台車、緑=下の棒、青=上の棒
  px=2*W/n;t=-W+(np.arange(n)+.5)*px;X,Y=t[None],-t[:,None];p,a,b=q;x1,y1=p+L*np.sin(a),L*np.cos(a);x2,y2=x1+L*np.sin(b),y1+L*np.cos(b)
  return np.stack([seg(px,X,Y,p-.1,0,p+.1,0,.06),seg(px,X,Y,p,0,x1,y1,.04),seg(px,X,Y,x1,y1,x2,y2,.04)])
def picture(x,rng,n=N):I=draw(x[:3],n);return np.clip(I+rng.normal(0,SIG,I.shape),0,1)
def read(I,q,it=3):  # 画像全体にいちばん合う姿勢を探す（ガウス・ニュートン法）
  n=I.shape[-1]
  for _ in range(it):
    J=np.stack([(draw(q+d,n)-draw(q-d,n)).ravel()/2e-3 for d in np.eye(3)*1e-3],1);q=q+np.clip(np.linalg.solve(J.T@J+1e-6*np.eye(3),J.T@(I-draw(q,n)).ravel()),-.15,.15)
  return q
def centres(I):  # 比較用の粗い読み方: 色ごとの中心から姿勢を計算する
  t=-W+(np.arange(I.shape[-1])+.5)*2*W/I.shape[-1];J=np.where(I>.1,I,0);m=J.sum((1,2));x=(J.sum(1)@t)/m;y=-(J.sum(2)@t)/m
  a=np.arctan2(x[1]-x[0],y[1]);return np.array([x[0],a,np.arctan2(x[2]-x[0]-L*np.sin(a),y[2]-L*np.cos(a))])
# ---- 運動方程式（まとめて計算。x は 6×n）----
def acc(x,u,q):
  M,h,rho=terms(x,u,q,np);(s,o,t),(_,d,e),(_,_,f)=M;f=f+0*o;d=d+0*o;s=s+0*o;r0,r1,r2=h[0]+rho*u,h[1],h[2];D=s*(d*f-e*e)-o*(o*f-e*t)+t*(o*e-d*t)
  return np.concatenate([x[3:],np.array([(r0*(d*f-e*e)-o*(r1*f-e*r2)+t*(r1*e-d*r2))/D,(s*(r1*f-e*r2)-r0*(o*f-e*t)+t*(o*r2-r1*t))/D,(s*(d*r2-r1*e)-o*(o*r2-r1*t)+r0*(o*e-d*t))/D])])
def nxt(x,u,q,k=2):
  h=DT/k
  for _ in range(k):a=acc(x,u,q);b=acc(x+h/2*a,u,q);c=acc(x+h/2*b,u,q);d=acc(x+h*c,u,q);x=x+h/6*(a+2*b+2*c+d)
  return x
# ---- 速度の推定: 信じているモデルで先を予測し、画像で直す（拡張カルマンフィルタ）----
class Eyes:
  def __init__(s,phi,q,trust,R=R64):s.q=np.array(phi);s.x=np.r_[q,0,0,0];s.P=np.diag([1e-4,1e-3,1e-3,.05,.2,.2]);s.R=np.diag(R)**2;s.Q=np.diag([1e-8]*3+[4e-4,4e-3,4e-3])*trust
  def look(s,q):G_=s.P[:,:3]@np.linalg.inv(s.P[:3,:3]+s.R);s.x=s.x+G_@(q-s.x[:3]);s.P=s.P-G_@s.P[:3];return s.x.copy()
  def go(s,u):Z=nxt(np.c_[s.x,s.x[:,None]+np.eye(6)*1e-5],u,s.q);F=(Z[:,1:]-Z[:,[0]])/1e-5;s.x=Z[:,0];s.P=F@s.P@F.T+s.Q
# ---- 物体の値の推定: 記録を K 枚ずつに区切り、各区間の最初の状態と 5 個の値を同時に合わせる ----
SC=np.array([1,.4,.5,.05,.05]);HS=np.array([1e-4]*3+[1e-3]*3)
def fit(runs,k=K,q0=NOM5,it=40):
  Y,U=[],[]
  for y,u in runs:
    for i in range(0,len(y)-k+1,k):Y.append(y[i:i+k]*VS);U.append(u[i:i+k-1])
  Y=np.array(Y).transpose(1,2,0);U=np.array(U).reshape(-1,k-1).T;n=Y.shape[2];P=Y[:min(k,3)]/VS[None,:,None];x=np.concatenate([P[0],np.diff(P,axis=0).mean(0)/DT]);q=np.clip(np.array(q0,float),[.3,.1,.1,1e-4,1e-4],None);lam=1e-3;sig=.004;view=lambda x:x[:3]*VS.reshape(3,*[1]*(x.ndim-1))
  def sim(x,q):
    o=[view(x)]
    for j in range(k-1):x=nxt(x,U[j],q);o.append(view(x))
    return np.array(o)
  def lin(x,q):
    r0=sim(x,q);A=np.stack([(sim(x+np.eye(6)[:,[i]]*HS[i],q)-r0)/HS[i] for i in range(6)],-1);B=np.stack([(sim(x,q+np.eye(5)[i]*SC[i]*1e-4)-r0)/1e-4 for i in range(5)],-1);f=lambda z:z.transpose(2,0,1,3).reshape(n,-1,z.shape[-1])/sig
    return ((Y-r0)/sig).transpose(2,0,1).reshape(n,-1),f(A),f(B)
  cost=lambda x,q:float((np.nan_to_num((Y-sim(x,q))/sig,nan=1e3)**2).sum());c=cost(x,q)
  for _ in range(it):
    r,A,B=lin(x,q);AA=np.einsum('nki,nkj->nij',A,A);AA+=lam*np.eye(6)*np.trace(AA,axis1=1,axis2=2)[:,None,None]/6+1e-6*np.eye(6);AB=np.einsum('nki,nkj->nij',A,B);Ar=np.einsum('nki,nk->ni',A,r);Ai=np.linalg.inv(AA);S=np.einsum('nki,nkj->ij',B,B)-np.einsum('nki,nkl,nlj->ij',AB,Ai,AB);g=np.einsum('nki,nk->i',B,r)-np.einsum('nki,nkl,nl->i',AB,Ai,Ar)
    d=np.linalg.solve(S+lam*np.diag(np.diag(S))+1e-9*np.eye(5),g);dx=np.einsum('nij,nj->ni',Ai,Ar-np.einsum('nij,j->ni',AB,d));q2=np.clip(q+d*SC,[.3,.05,.05,0,0],[3,2,1.8,.5,.5]);x2=x+dx.T;c2=cost(x2,q2)
    if c2<c:
      done=c-c2<1e-6*c;x,q,c=x2,q2,c2;lam=max(lam/5,1e-9)
      if done:break
    else:
      lam*=6
      if lam>1e6:break
  return q
# ---- 1 回の挑戦 ----
def attempt(phi,p,rng,trust=.03,T=10.,eye='fit',n=N,R=R64,maxbad=10**9,truth=False):
  c=controller(phi)
  if c is None:return None
  x=X0+rng.normal(0,1,6)*np.array([.01,.02,.02,.01,.02,.02]);e=None;X,Y,U,Z=[],[],[],[];bad=0;ok=True;look=(lambda I,g,it=3:read(I,g,it)) if eye=='fit' else (lambda I,g,it=3:g+(centres(I)-g+np.pi)%(2*np.pi)-np.pi)
  for k in range(round(T/DT)):
    I=picture(x,rng,n)
    if e is None:e=Eyes(phi,look(I,np.array([0,np.pi,np.pi]),6),trust,R)
    q=look(I,e.x[:3]);z=e.look(q);z=x if truth else z;V_,gV=c.V(z,DT if k else 0.);bad+=not np.isfinite(V_);u=c.u(z,gV);X.append(x.copy());Y.append(q);U.append(u);Z.append(z.copy());e.go(u)
    for _ in range(4):x=rk(x,u,p,.005)
    if abs(x[0])>1 or abs(x[3:]).max()>60 or bad>maxbad:ok=False;break
  X=np.array(X);w=np.degrees(np.abs((X[-100:,1:3]+np.pi)%(2*np.pi)-np.pi).max());Z=np.array(Z);return dict(ok=bool(ok and w<8.6),t=len(X)*DT,X=X,Y=np.array(Y),U=np.array(U),Z=Z,bad=bad,sway=float(w),cart=float(abs(X[:,0]).max()),err=np.sqrt(np.mean((Z-X)[25:]**2,0)))
def body(seed):r=np.random.default_rng(5000+seed);return np.array([r.uniform(.95,1.05),r.uniform(.34,.46),r.uniform(.44,.56),*r.uniform(.02,.05,2)]),r
def gap(o,phi):  # 信じていたモデルの予測と、映像から読んだ姿勢の食い違い（K 枚の区間ごと。最大の角度, 度）。区間の最初の状態は、映像にいちばん合うように選ぶ
  from scipy.optimize import least_squares
  g=[]
  for i in range(0,len(o['Y'])-K+1,K):
    y=o['Y'][i:i+K];u=o['U'][i:i+K-1]
    def f(s):
      z=s;r=[(z[:3]-y[0])*VS]
      for v in range(K-1):z=nxt(z,u[v],phi);r.append((z[:3]-y[v+1])*VS)
      return np.array(r).ravel()/.0015
    s=least_squares(f,np.r_[y[0],(y[2]-y[0])/2/DT]);g.append(np.degrees(np.abs(f(s.x)*.0015).reshape(K,3)[:,1:].max()))
  return float(max(g))
def story(seed,full=False,tries=6):
  p,rng=body(seed);phi=NOM5.copy();runs=[];o=[];t0=time.time()
  for k in range(tries):
    a=attempt(phi,p,rng,1. if k==0 else .03)
    if a is None:o.append(dict(plan=False));break
    a|=dict(plan=True,phi=phi.tolist(),est=(100*(phi/p-1)).tolist(),gap=gap(a,phi),gap_true=gap(a,p));o.append(a)
    if a['ok']:break
    runs.append((a['Y'],a['U'][:-1]));phi=fit(runs,K,phi)
  if not full:o=[{k:(v.tolist() if isinstance(v,np.ndarray) else v) for k,v in a.items() if k not in('X','Y','U','Z')} for a in o]
  return dict(seed=seed,p=p.tolist(),tries=o,s=time.time()-t0)
BOX=np.array([[.95,1.05],[.34,.46],[.44,.56],[0,.05],[0,.05]])  # 候補の範囲。どの値の幅も 1 になるようにそろえて距離を測る
def clips(o):n=len(o['Y'])-K+1;return [(o['Y'][i:i+K],o['U'][i:i+K-1]) for i in range(0,n,K)]
def roll(S,u,phi):  # S: 6×m（m 通りの最初の状態）-> K×3×m（台車は 1 m を 3 rad とみなす）
  z=S;o=[z[:3]*VS[:,None]]
  for v in range(K-1):z=nxt(z,u[v],phi);o.append(z[:3]*VS[:,None])
  return np.array(o)
def mismatch(o,phi):  # 食い違い: 各区間で最初の状態をいちばん都合よく選んだときの、最大のずれ（線形計画をくり返す）。全区間の最大（度）
  from scipy.optimize import linprog,least_squares
  g=[]
  for y,u in clips(o):
    Y=y*VS;s=least_squares(lambda s:(roll(s[:,None],u,phi)[...,0]-Y).ravel(),np.r_[y[0],(y[2]-y[0])/2/DT]).x;best=np.abs(roll(s[:,None],u,phi)[...,0]-Y).max()
    for _ in range(4):
      h=1e-5;R=roll(np.c_[s,s[:,None]+np.eye(6)*h],u,phi);e=(R[...,0]-Y).ravel();J=((R[...,1:]-R[...,:1])/h).reshape(-1,6);one=np.ones((len(e),1))
      q=linprog(np.r_[np.zeros(6),1],np.r_[np.c_[J,-one],np.c_[-J,-one]],np.r_[-e,e],bounds=[(-.3,.3)]*3+[(-3,3)]*3+[(0,None)])
      if q.status:break
      t=s+q.x[:6];b=np.abs(roll(t[:,None],u,phi)[...,0]-Y).max()
      if b>=best-1e-7:break
      s,best=t,b
    g.append(best)
  return float(np.degrees(max(g)))
def slope(o,p,rng,m=20):  # 値を動かしたときの予測の変わりやすさ L（度）。記録に現れた最初の状態から、候補の範囲の値を m 通りずつ調べた最大
  w=BOX[:,1]-BOX[:,0];L_=0
  for i,(y,u) in enumerate(clips(o)):
    s=o['X'][i*K]
    for _ in range(m):
      phi=rng.uniform(BOX[:,0],BOX[:,1]);d=np.array([(roll(s[:,None],u,phi+w*e*1e-4)-roll(s[:,None],u,phi-w*e*1e-4))[...,0]/2e-4 for e in np.eye(5)]);L_=max(L_,np.abs(d).sum(0).max())
  return float(np.degrees(L_))
def review_job(seed):
  p,rng=body(seed);a=attempt(NOM5,p,rng,1.);phi=fit([(a['Y'],a['U'][:-1])],K,NOM5);v=dict(seed=seed,first=a['ok'],eps=mismatch(a,p),fail=mismatch(a,NOM5),updated=mismatch(a,phi),L=slope(a,p,np.random.default_rng(seed)))
  o=attempt(phi,p,np.random.default_rng(8000+seed),1.,maxbad=25);v|=dict(values_only=o['ok'],vt=o['t'],vsway=o['sway']);o=attempt(NOM5,p,np.random.default_rng(8000+seed),.03,maxbad=25);v|=dict(filter_only=o['ok'],ft=o['t']);return v
PT=np.array([1,.44,.46,.045,.045]);EST=PT*np.array([1.0093,1.0105,1.0052,.9934,.9969])
def eye_job(a):  # 制御の計算が解けない時刻が 25 回（0.5 秒分）を超えたら、失敗として打ち切る
  name,phi,eye,n,s,R,trust,truth=a;o=attempt(phi,PT,np.random.default_rng(100+s),trust,eye=eye,n=n,R=R,truth=truth,maxbad=25);return name,o['ok'],round(o['t'],2),round(o['sway'],1),o['err'].round(4).tolist()
if __name__=='__main__':
  m=sys.argv[1];n=int(sys.argv[2]) if len(sys.argv)>2 else 0;np.set_printoptions(suppress=True)
  with Pool(int(os.environ.get('CPU',2))) as P:
    if m=='story':
      A=[]
      for r in P.imap(story,range(n or 100)):A.append(r);l=r['tries'];print(r['seed'],' -> '.join('no plan' if not a['plan'] else f"{'OK' if a['ok'] else 'fail'} {a['t']:.1f}s gap {a['gap']:.1f}/{a['gap_true']:.2f}" for a in l),'est %',np.round(l[-1].get('est',[]),2),'sway',round(l[-1].get('sway',-1),1),flush=True);json.dump(A,open('story.json','w'))
    if m=='eye':
      def acc_of(n,how):
        r=np.random.default_rng(0);E=[]
        for _ in range(300):x=np.r_[r.uniform(-1,1),r.uniform(-np.pi,np.pi,2)];I=picture(x,r,n);q=read(I,x+r.normal(0,.03,3)) if how=='fit' else centres(I);E.append((q-x+np.pi)%(2*np.pi)-np.pi)
        return np.sqrt(np.median(np.square(E),0))/.6745
      RR={(h,n):acc_of(n,h) for h,n in(('centre',64),('fit',64),('fit',128))};print({str(k):v.round(5).tolist() for k,v in RR.items()},flush=True);J=[]
      for s in range(10):
        J+=[('estimated body, true state',EST,'fit',64,s,R64,.03,True)]
        for b,phi in(('true body',PT),('estimated body',EST)):J+=[(f'{b}, {h} {q}px',phi,h,q,s,np.maximum(RR[h,q],2e-4),.03,False) for h,q in(('centre',64),('fit',64))]
      A=[]
      for r in P.imap_unordered(eye_job,J):A.append(r);json.dump(dict(read={str(k):v.tolist() for k,v in RR.items()},runs=A),open('eye.json','w'))
      for k in dict.fromkeys(a[0] for a in A):print(k,sum(a[1] for a in A if a[0]==k),'/',sum(a[0]==k for a in A))
    if m=='clips':
      F=[attempt(NOM5,body(s)[0],np.random.default_rng(300+s),1.) for s in range(10)];R={}
      for k in(3,4,5,7,10,20,40):R[k]=[(100*np.abs(fit([(o['Y'],o['U'][:-1])],k)/body(s)[0]-1)).tolist() for s,o in enumerate(F)];print(k,'median error %',np.median(R[k],0).round(1),'worst value, median',round(float(np.median(np.max(R[k],1))),1),flush=True)
      json.dump(R,open('clips.json','w'))
    if m=='review':  # 定理 1 の ε, L, r の見積もり、候補の検査、2 回目に変えた 2 つの設定の切り分け
      A=[]
      for r in P.imap_unordered(review_job,range(n or 40)):A.append(r);print(json.dumps(r),flush=True);json.dump(A,open('result_review.json','w'))
      e=max(max(a['eps'],0) for a in A);f=min(a['fail'] for a in A);l=max(a['L'] for a in A);print('eps',e,'smallest failure',f,'L',l,'r',(f-e)/l,'bound',(int(l/(f-e))+1)**5,'| updated value passes',sum(a['updated']<=e for a in A),'| values only',sum(a['values_only'] for a in A),'filter only',sum(a['filter_only'] for a in A))
