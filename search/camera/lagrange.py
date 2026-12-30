"""運動方程式の型を知らない場合との比較。
known   : 型を知っていて、5 個の値だけを学ぶ（camera.py の fit）
lagrange: 「ラグランジュの運動方程式に従う」ことだけを知っているネットワーク（質量行列、位置エネルギー、抵抗を学ぶ）
plain   : 加速度をそのまま当てるネットワーク
使い方: python lagrange.py data ; python lagrange.py all | tee lagrange.log
"""
import sys,os,pickle,json,time,numpy as np,torch
from torch import nn
from torch.func import vmap,jvp,grad
from multiprocessing import Pool
from camera import *
torch.set_num_threads(1)
def fail(seed):  # でたらめな 5 個の値を信じて挑戦し、失敗した記録
  r=np.random.default_rng(9000+seed)
  for _ in range(12):
    phi=NOM5.copy() if seed==0 else np.array([r.uniform(.95,1.05),r.uniform(.34,.46),r.uniform(.44,.56),*r.uniform(0,.02,2)]);o=attempt(phi,PT,r,1.,4.,maxbad=25)
    if o and not o['ok'] and len(o['X'])>100:return dict(kind='fail',**{k:o[k] for k in('X','Y','U')})
def good(seed):o=attempt(PT,PT,np.random.default_rng(9900+seed),.03,6.);return dict(kind='good',**{k:o[k] for k in('X','Y','U')})
mlp=lambda i,o,w:nn.Sequential(nn.Linear(i,w),nn.Softplus(),nn.Linear(w,w),nn.Softplus(),nn.Linear(w,o))
feat=lambda q:torch.stack([0*q[...,0],q[...,1].sin(),q[...,1].cos(),q[...,2].sin(),q[...,2].cos()],-1)  # 台車の位置によらない
IL=torch.tril_indices(3,3)
class Lag(nn.Module):
  def __init__(s):super().__init__();s.m=mlp(5,6,64);s.v=mlp(5,1,64);s.d=nn.Parameter(.1*torch.eye(3))
  def M(s,q):A=torch.zeros(3,3,dtype=q.dtype).index_put((IL[0],IL[1]),s.m(feat(q)));return A@A.T+.01*torch.eye(3)
  def one(s,q,v,u):
    Mv,dMv=jvp(lambda z:s.M(z)@v,(q,),(v,));g=grad(lambda z:.5*v@s.M(z)@v-10*s.v(feat(z))[0])(q);return torch.linalg.solve(s.M(q),g-dMv-s.d@s.d.T@v+torch.stack([u,0*u,0*u]))
  def forward(s,q,v,u):return vmap(s.one)(q,v,u)
class Plain(nn.Module):
  def __init__(s):super().__init__();s.n=mlp(9,3,128);s.k=torch.tensor([10.,40.,60.])
  def forward(s,q,v,u):return s.n(torch.cat([feat(q),v*torch.tensor([.5,.15,.1]),u[:,None]/10],-1))*s.k
def smooth(Y,w=9):
  h=w//2;t=np.arange(-h,h+1)*DT;P=np.linalg.pinv(np.stack([t**0,t,t*t/2,t**3/6],1));return np.stack([np.stack([P[k]@Y[i-h:i+h+1] for i in range(h,len(Y)-h)]) for k in range(3)]),h
def tstep(f,q,v,u):
  h=DT;a1=f(q,v,u);q2,v2=q+h/2*v,v+h/2*a1;a2=f(q2,v2,u);q3,v3=q+h/2*v2,v+h/2*a2;a3=f(q3,v3,u);q4,v4=q+h*v3,v+h*a3;a4=f(q4,v4,u);return q+h/6*(v+2*v2+2*v3+v4),v+h/6*(a1+2*a2+2*a3+a4)
def score(f,H):  # 本当の状態から始めて 0.5 秒先の角度のずれ（中央値, 度）
  Q,V,UU,T,g=[],[],[],[],[]
  for h in H:
    for i in range(0,len(h['X'])-26,5):Q.append(h['X'][i,:3]);V.append(h['X'][i,3:]);UU.append(h['U'][i:i+25]);T.append(h['X'][i+25,1:3]);g.append(h['kind']=='good')
  q,v,U=[torch.tensor(np.array(a),dtype=torch.float32) for a in(Q,V,UU)]
  with torch.no_grad():
    for k in range(25):q,v=tstep(f,q,v,U[:,k]);v=v.nan_to_num(0).clamp(-80,80);q=q.nan_to_num(0)
  e=np.degrees(np.abs(q.numpy()[:,1:]-np.array(T)).max(1));g=np.array(g);return float(np.median(e[~g])),float(np.median(e[g]))
def known(phi):return lambda q,v,u:torch.tensor(acc(np.concatenate([q.numpy().T,v.numpy().T]).astype(float),u.numpy().astype(float),phi)[3:].T,dtype=torch.float32)
def train(kind,R,seed,it1=15000,it2=2500,w=15):
  torch.manual_seed(seed);S=[smooth(r['Y']) for r in R];q,v,a=[np.concatenate([z[k] for z,h in S]) for k in range(3)]
  u=np.concatenate([r['U'][h:h+len(z[0])] for r,(z,h) in zip(R,S)]);up=np.concatenate([np.r_[r['U'][:1],r['U']][h:h+len(z[0])] for r,(z,h) in zip(R,S)])
  q,v,a,u,up=[torch.tensor(np.ascontiguousarray(z),dtype=torch.float32) for z in(q,v,a,u,up)];um=(u+up)/2;sd=torch.tensor([3.,12.,20.]);f=Lag() if kind=='lagrange' else Plain();o=torch.optim.AdamW(f.parameters(),3e-3,weight_decay=1e-4);st=[];b=0
  for z,h in S:st+=list(range(b,b+len(z[0])-w));b+=len(z[0])
  st=torch.tensor(st)
  for i in range(it1+it2):
    one=i<it1
    for g in o.param_groups:g['lr']=3e-3*(.5+.5*np.cos(np.pi*i/it1))+1e-4 if one else 5e-4*(.5+.5*np.cos(np.pi*(i-it1)/it2))+1e-5
    if one:j=torch.randint(len(q),(256,));l=nn.functional.smooth_l1_loss(f(q[j],v[j],um[j])/sd,a[j]/sd)   # まず加速度を合わせる
    else:                                                                                                # 次に、0.3 秒先までの動きを合わせる
      j=st[torch.randint(len(st),(64,))];x,y=q[j],v[j];l=0
      for k in range(w):x,y=tstep(f,x,y,u[j+k]);l=l+nn.functional.smooth_l1_loss((x-q[j+k+1])/.02,0*x)/w
    o.zero_grad();l.backward();nn.utils.clip_grad_norm_(f.parameters(),1.);o.step()
  return f
def job(a):
  kind,n,seed=a;F,H=pickle.load(open('lagrange_data.pkl','rb'));f=known(fit([(r['Y'],r['U'][:len(r['Y'])-1]) for r in F[:n]])) if kind=='known' else train(kind,F[:n],seed);s=score(f,H);return dict(kind=kind,n=n,seed=seed,similar=s[0],unseen=s[1])
if __name__=='__main__':
  with Pool(int(os.environ.get('CPU',4))) as P:
    if sys.argv[1]=='data':F=P.map(fail,range(20),chunksize=1);pickle.dump((F[:16],F[16:]+P.map(good,range(4),chunksize=1)),open('lagrange_data.pkl','wb'))
    else:
      for r in P.imap_unordered(job,[('known',n,0) for n in(1,4,16)]+[(k,n,s) for k in('lagrange','plain') for n in(1,4,16) for s in(0,1)]):print(json.dumps(r),flush=True)
