# 第 5 回: 抵抗があるときの検査用の関数 Vn = eta'P eta を探し、整数に丸めて有理数で検査する。sin はそのまま変数
# 5 個の値 (ρ, μ, n=μν, c1, c2) が候補の範囲のどこにあっても、比較用の力 w=-K eta で  Vn' + q(x) <= 0
import sys,json,warnings;warnings.filterwarnings('ignore')
import numpy as np,cvxpy as cp
from math import isqrt
from fractions import Fraction as F
from hjb_cert import ldl
MID=[F(1),F(2,5),F(1,5),F(1,20),F(1,20)];QC=[F(60),F(2),F(2),F(1),F(1,10),F(1,10)];UM,XM=F(20),F(19,20)
def low(v):return F(isqrt(int((1-v*v)*10**8)),10**4)
def geo(box):
  A,B,D,Wa,Wb=box;mA,mB=low(A),low(B);SD=F(int(D*(1+B*(A+B)/(2*min(mA,mB)))*10**5)+1,10**5);return mA,mB,SD,low(SD)
def vec(**k):r=[F(0)]*9;[r.__setitem__(int(i[1]),F(v)) for i,v in k.items()];return r
def terms3(box,wid,K):
  """運動方程式 3 本を Σ θ (w·式) v = 0 の形で書く。fix: 動かない部分 (w, v)。mov: |θ|<=h の部分 (h, w, v, 名前)"""
  A,B,D,Wa,Wb=box;mA,mB,SD,mD=geo(box);h=F(1,2);g=F(49,10);r0,m0,n0,c0,d0=MID;wr,wm,wn,wc,wd=wid;m1,n1=m0+wm,n0+wn;ca,cb,cd=(1+mA)/2,(1+mB)/2,(1+mD)/2;ha,hb,hd=(1-mA)/2,(1-mB)/2,(1-mD)/2;Kv=[F(k) for k in K]+[F(0)]*3;w=lambda i:[F(int(i==j)) for j in range(3)]
  M=[(w(0),vec(x6=1,x7=h*ca)),(w(1),vec(x6=h*ca,x7=F(1,4),x1=-g))];Nn=[(w(0),vec(x8=h*cb)),(w(1),vec(x8=cd/4)),(w(2),vec(x6=h*cb,x7=cd/4,x8=F(1,4),x2=-g))];rel=vec(x4=1,x5=-1);w12=[F(0),F(1),F(-1)]
  sc=lambda c,v:[c*t for t in v]
  fix=[(w(0),vec(x6=1)),(w(0),sc(r0,Kv)),(w(1),vec(x4=c0)),(w12,sc(d0,rel))]+[(a,sc(m0,v)) for a,v in M]+[(a,sc(n0,v)) for a,v in Nn]
  mov=[(wr,w(0),Kv,'ρ'),(wc,w(1),vec(x4=1),'c1'),(wd,w12,rel,'c2')]+[(wm,a,v,'μ') for a,v in M]+[(wn,a,v,'n') for a,v in Nn]
  mov+=[(h*m1*ha,w(0),vec(x7=1),'μca'),(h*n1*hb,w(0),vec(x8=1),'ncb'),(h*m1*Wa*A,w(0),vec(x4=1),'μω1 sa'),(h*n1*Wb*B,w(0),vec(x5=1),'nω2 sb'),
   (h*m1*ha,w(1),vec(x6=1),'μca'),(n1*hd/4,w(1),vec(x8=1),'ncd'),(n1*Wb*SD/4,w(1),vec(x5=1),'nω2 sd'),(h*n1*hb,w(2),vec(x6=1),'ncb'),(n1*hd/4,w(2),vec(x7=1),'ncd'),(n1*Wa*SD/4,w(2),vec(x4=1),'nω1 sd')]
  return fix,[t for t in mov if t[0]>0]
def rate(box):mA,mB,_,_=geo(box);return [(1,(1+mA)/2,(1-mA)/2,4),(2,(1+mB)/2,(1-mB)/2,5)]
def qbar(box):mA,mB,_,_=geo(box);q=list(QC);q[1]=2*QC[1]/(1+mA);q[2]=2*QC[2]/(1+mB);return q
def E0of(fix):
  E=[[F(0)]*9 for _ in range(3)]
  for w,v in fix:
    for i in range(3):
      if w[i]:
        for j in range(9):E[i][j]+=w[i]*v[j]
  return E
def matrix(P,G,s,box,wid,K,N):  # -(U' + N q) >= 0 を示す行列（U=N Vn）
  fix,O=terms3(box,wid,K);E0=E0of(fix);RT=rate(box);cf={0:(3,F(1)),1:(4,RT[0][1]),2:(5,RT[1][1]),3:(6,F(1)),4:(7,F(1)),5:(8,F(1))};q=qbar(box);M=[[F(0)]*9 for _ in range(9)];n=len(O)
  for i in range(6):
    for j in range(6):v,c=cf[j];M[i][v]-=c*P[i][j];M[v][i]-=c*P[i][j]
    M[i][i]-=N*q[i]
  gw=[[sum(G[a][i]*w[i] for i in range(3)) for a in range(9)] for _,w,_,_ in O]
  for a in range(9):
    for b in range(9):
      M[a][b]-=sum(G[a][i]*E0[i][b]+G[b][i]*E0[i][a] for i in range(3))
      for (h,w,v,_),y,sj in zip(O,gw,s):M[a][b]-=h*(sj*v[a]*v[b]+y[a]*y[b]/sj)
      for (k,_,h,v),sj in zip(RT,s[n:]):
        if a<6 and b<6:M[a][b]-=h*P[a][k]*P[b][k]/sj
        if a==b==v:M[a][b]-=h*sj
  return M
def lmi(box,wid,K,tilts,C=None,mode='tau',solver=cp.CLARABEL,corners=None):
  """tau: V<1 に正規化して、コストに掛かる数 tau=1/C を最大にする。margin: 高さ C を決めて余裕を最大にする"""
  fix,O=terms3(box,wid,K);E0=np.array(E0of(fix),float);h=np.array([float(o[0]) for o in O]);Vv=np.array([[float(t) for t in o[2]] for o in O]);Ww=np.array([[float(t) for t in o[1]] for o in O]);RT=rate(box);n=len(O)
  P=cp.Variable((6,6),symmetric=True);G=cp.Variable((9,3));s=cp.Variable(n+2);t=cp.Variable();Ph=np.eye(9,6);Vh=np.zeros((6,9));Vh[0,3]=1;Vh[1,4]=float(RT[0][1]);Vh[2,5]=float(RT[1][1]);Vh[3:,6:]=np.eye(3)
  Z=Ph@P@Vh;Q=Ph@np.diag([float(v) for v in qbar(box)])@Ph.T;hr=[float(r[2]) for r in RT];I=np.eye(9);lev=1. if mode=='tau' else float(C)
  M=Z+Z.T+G@E0+E0.T@G.T+Vv.T@cp.diag(cp.multiply(s[:n],h))@Vv+sum(hr[k]*s[n+k]*np.outer(I[RT[k][3]],I[RT[k][3]]) for k in(0,1))+(t*Q+1e-7*I if mode=='tau' else Q+(t if corners is None else .05)*np.diag(1/np.array([1,.12,.1,1,.9,.45,8,15,15]))**2)
  Lm=cp.vstack([np.sqrt(h[j])*(G@Ww[j]) for j in range(n)]+[np.sqrt(hr[k])*(Ph@P)[:,RT[k][0]] for k in(0,1)]);c=[cp.bmat([[M,Lm.T],[Lm,-cp.diag(s)]])<<0];ee=np.eye(6);b=[float(q) for q in box]
  for v,r in((ee[1],b[0]),(ee[2],b[1]),(ee[1]-ee[2],b[2]),(ee[4],b[3]),(ee[5],b[4]),(np.array(K,float),20),(ee[0],float(XM))):c.append(P>>1.002*lev*np.outer(v,v)/r**2)
  for v,a in zip(([0,1,1,0,0,0],[0,1,-1,0,0,0]),tilts):c.append(cp.quad_form(np.array(v,float),P)*np.sin(np.radians(a))**2<=.997*lev)
  if corners is not None:  # 本物の HJB の制御則（直立での傾き）も通りやすい P を選ぶ
    D=np.diag(1/np.array([1,.12,.1,1,.9,.45]))**2;q_=np.diag([float(v) for v in QC]);c+=[A.T@P+P@A+(1.3*t*q_ if mode=='tau' else q_+t*D)<<0 for A in corners]
  p=cp.Problem(cp.Maximize(t),c)
  try:p.solve(solver=solver)
  except Exception:return None
  if p.status not in('optimal','optimal_inaccurate') or t.value is None:return None
  return float(t.value),P.value,G.value,s.value
WID=[F(1,200),F(3,500),F(1,250),F(1,100),F(1,100)]   # 候補の範囲: 中心 MID からの幅 (ρ, μ, μν, c1, c2)
KN=[7,-403,476,11,-7,61];N=1000;TILT=(1.502,.1902)
BOX=[F(49,500),F(9,100),F(19,500),F(31,50),F(19,50)]   # |sin θ1|, |sin θ2|, その差, |ω1|, |ω2| の上限
def LIM(BOX):return [('a',[0,1,0,0,0,0],BOX[0]),('b',[0,0,1,0,0,0],BOX[1]),('d',[0,1,-1,0,0,0],BOX[2]),('α',[0,0,0,0,1,0],BOX[3]),('β',[0,0,0,0,0,1],BOX[4]),('u',KN,UM),('p',[1,0,0,0,0,0],XM)]
def pd(M):return min(ldl(M)[0])>0
def certificate(C,out='relearn.json'):
  import itertools
  from hjb_par import controller,Ctl,FG,f0,x,ph,gx,ca
  J=ca.Function('J',[x,ph],[ca.jacobian(f0,x),gx]);A0=[]
  c0=Ctl([1,.4,.5,.05,.05]);k=np.zeros(6)
  for i in range(6):
    e=np.zeros(6);e[i]=1e-4;c0.w=np.zeros((12,c0.M+1));g=c0.V(e)[1];k[i]=(np.array(FG(e,c0.phi)[1]).ravel()@g)/2/1e-4
  print('HJB の直立での傾き',k.round(1))
  for r,m,n,c,d in itertools.product(*[(float(a-b),float(a+b)) for a,b in zip(MID,WID)]):
    A,B=[np.array(v) for v in J(np.zeros(6),np.array([r,m,n/m,c,d]))];A0.append(A-B@k[None,:])
  o=lmi(BOX,WID,KN,TILT,C,'margin',corners=A0);print('余裕',o and o[0])
  _,P,G,s=o;P=[[F(int(round(N*v))) for v in r] for r in P];G=[[F(int(round(100*N*v)),100) for v in r] for r in G];s=[F(int(round(100*N*v)),100) for v in s]
  ok=[pd(matrix(P,G,s,BOX,WID,KN,N))]+[pd([[P[i][j]-N*C*F(v[i])*v[j]/b**2 for j in range(6)] for i in range(6)]) for nm,v,b in LIM(BOX)];print('検査（減る, 範囲）',ok)
  Pn=np.array(P,float);q=lambda v:float(np.degrees(np.arcsin(np.sqrt(N*C/(np.array(v)@Pn@np.array(v))))));print('同じ向き',q([0,1,1,0,0,0]),'逆向き',q([0,1,-1,0,0,0]));print(Pn.astype(int))
  json.dump(dict(C=str(C),P=[[int(v) for v in r] for r in P],G=[[str(v) for v in r] for r in G],s=[str(v) for v in s]),open(out,'w'));return all(ok)
if __name__=='__main__':certificate(F(sys.argv[1]))
