# 第 5 回：ヒンジに抵抗があるときの証明書。(1) 候補全体で成り立つ受け止め範囲 (2) 第 4 回の制御器では離れていくこと
import numpy as np,cvxpy as cp,json,sys,warnings;warnings.filterwarnings('ignore')
from fractions import Fraction as F
from region_cert import ldl
X=['p','a','b','v','α','β'];e=lambda *k:[int(i in k) for i in range(9)]
def rel():r=[0]*9;r[4]=1;r[5]=-1;return r
def entries(box,par,K):
  """運動方程式（3 本）を sum 係数*ベクトル = 0 の形で書く。各項 (式, 下限, 上限, ベクトル, 名前)。l=1/2, g=49/5"""
  A,B,D,Wa,Wb=box;(p0,p1),(m0,m1),(n0,n1),(c0,c1),(d0,d1)=par;ca,cb,cd=1-A*A/2,1-B*B/2,1-D*D/2;h=F(1,2);g=F(49,5);sy=lambda t:(-t,t);neg=lambda lo,hi:(-hi,-lo);Kv=[-F(k) for k in K]+[0]*3
  return [(0,*neg(1+m0,1+m1),e(6),'mass'),(0,*neg(h*m0*ca,h*m1),e(7),'μca'),(0,*neg(h*m0*n0*cb,h*m1*n1),e(8),'μνcb'),(0,*sy(h*m1*Wa*A),e(4),'μαsa'),(0,*sy(h*m1*n1*Wb*B),e(5),'μνβsb'),(0,p0,p1,Kv,'ρ'),
   (1,*neg(ca,F(1)),e(6),'ca'),(1,-h,-h,e(7),''),(1,*neg(h*n0*cd,h*n1),e(8),'νcd'),(1,g*(1-A*A/6),g,e(1),'sinc a'),(1,*sy(h*n1*Wb*D),e(5),'νβsd'),(1,*neg(2*c0/m1,2*c1/m0),e(4),'c1'),(1,*neg(2*d0/m1,2*d1/m0),rel(),'c2'),
   (2,*neg(cb,F(1)),e(6),'cb'),(2,*neg(h*cd,h),e(7),'cd'),(2,-h,-h,e(8),''),(2,g*(1-B*B/6),g,e(2),'sinc b'),(2,*sy(h*Wa*D),e(4),'αsd'),(2,2*d0/(m1*n1),2*d1/(m0*n0),rel(),'c2/m2')]
def split(T):
  E0=[[F(0)]*9 for _ in range(3)];O=[]
  for i,lo,hi,v,nm in T:
    c=(lo+hi)/2
    for j in range(9):E0[i][j]+=c*v[j]
    if hi>lo:O.append((i,c,(hi-lo)/2,v,nm))
  return E0,O
def matrix(P,G,s,E0,O,kap,sign):
  """sign=+1: -(V' + kap V) >= 0 を示す行列。sign=-1: V' - kap V >= 0 を示す行列"""
  M=[[F(0)]*9 for _ in range(9)]
  for i in range(6):
    for j in range(6):M[i][j+3]-=sign*P[i][j];M[j+3][i]-=sign*P[i][j];M[i][j]-=kap*P[i][j]
  for a in range(9):
    for b in range(9):
      M[a][b]-=sum(G[a][i]*E0[i][b]+G[b][i]*E0[i][a] for i in range(3))
      for (i,c,h,v,nm),sj in zip(O,s):M[a][b]-=h*(sj*v[a]*v[b]+G[a][i]*G[b][i]/sj)
  return M
def lmi(box,par,K,kap,sign,goal,scale,lim=None,dirs=()):
  E0,O=split(entries(box,par,K));E0=np.array(E0,float);h=np.array([float(o[2]) for o in O]);Vv=np.array([o[3] for o in O],float)
  P=cp.Variable((6,6),symmetric=True);G=cp.Variable((9,3));s=cp.Variable(len(O));t=cp.Variable();Ph=np.eye(9,6);Vh=np.zeros((6,9));Vh[:3,3:6]=np.eye(3);Vh[3:,6:]=np.eye(3)
  Z=Ph@P@Vh;M=sign*(Z+Z.T)+kap*Ph@P@Ph.T+G@E0+E0.T@G.T+Vv.T@cp.diag(cp.multiply(s,h))@Vv;L=cp.vstack([np.sqrt(h[j])*G[:,O[j][0]] for j in range(len(O))]);S=np.diag(1/np.array(scale))
  c=[];ee=np.eye(6)
  if sign>0:
    if goal=='size':marg=1e-7*np.eye(9);obj=cp.Minimize(t);c+=[cp.quad_form(np.array(v,float)/np.degrees(1)*0+np.array(v,float),P)<=t for v in dirs]
    else:marg=t*S@S;obj=cp.Maximize(t);c+=[cp.quad_form(np.array(v,float),P)<=.997 for v in dirs]
    b=[float(q) for q in box]
    for v,r in((ee[1],b[0]),(ee[2],b[1]),(ee[1]-ee[2],b[2]),(ee[4],b[3]),(ee[5],b[4]),(np.array(K,float),20),(ee[0],.9)):c.append(P>>1.002*np.outer(v,v)/r**2)
  else:marg=t*S@S;obj=cp.Maximize(t);c+=[P<<5e3*np.eye(6),P>>-5e3*np.eye(6)]+[cp.quad_form(np.array(v,float),P)>=1 for v in dirs]
  c.append(cp.bmat([[M+marg,L.T],[L,-cp.diag(s)]])<<0);p=cp.Problem(obj,c)
  try:p.solve(solver=cp.CLARABEL)
  except Exception:return None
  if p.status not in('optimal','optimal_inaccurate'):return None
  return t.value,P.value,G.value,s.value
def roundall(P,G,s,N,q=1000):
  return [[F(int(round(N*v))) for v in r] for r in P],[[F(int(round(q*N*v)),q) for v in r] for r in G],[F(int(round(q*N*v)),q) for v in s]
KN=[3,-541,615,8,-12,77];KO=[10,-248,354,16,-8,58]
PAR=[(F(99,100),F(101,100)),(F(49,125),F(51,125)),(F(49,100),F(51,100)),(F(19,500),F(31,500)),(F(19,500),F(31,500))]
BOXN=[F(124,1000),F(107,1000),F(53,1000),F(932,1000),F(451,1000)]   # 新しい範囲で角度などが動ける幅（Nelder-Mead で探した）
BOXO=[F(22,100),F(15,100),F(11,100),F(17,10),F(8,10)]               # 第 4 回の範囲（W < 1000）で動ける幅
ONE=[(F(1),F(1)),(F(2,5),F(2,5)),(F(1,2),F(1,2)),(F(1,20),F(1,20)),(F(1,20),F(1,20))]
def pd(M):return min(ldl(M)[0])>0
if __name__=='__main__':
  r1,r2=np.radians(3.0)*1.0005,np.radians(.4)*1.0005;kap=F(1,10)
  t,P,G,s=lmi(BOXN,PAR,KN,kap,1,'margin',[1,.124,.107,1,.932,.451,10,20,20],dirs=[[0,r1,r1,0,0,0],[0,r2,-r2,0,0,0]]);print('余裕',t);N=1000
  P,G,s=roundall(P,G,s,N);E0,O=split(entries(BOXN,PAR,KN));print('減る行列',pd(matrix(P,G,s,E0,O,kap,1)))
  for nm,v,b in(('a',[0,1,0,0,0,0],BOXN[0]),('b',[0,0,1,0,0,0],BOXN[1]),('d',[0,1,-1,0,0,0],BOXN[2]),('α',[0,0,0,0,1,0],BOXN[3]),('β',[0,0,0,0,0,1],BOXN[4]),('u',KN,F(20)),('p',[1,0,0,0,0,0],F(9,10))):
    assert pd([[P[i][j]-N*F(v[i])*v[j]/b**2 for j in range(6)] for i in range(6)]),nm
  q=lambda v:float(np.degrees(np.sqrt(N/float(sum(v[i]*v[j]*P[i][j] for i in range(6) for j in range(6))))));print('同じ向き',q([0,1,1,0,0,0]),'逆向き',q([0,1,-1,0,0,0]))
  new=dict(P=[[int(v) for v in r] for r in P],G=[[str(v) for v in r] for r in G],s=[str(v) for v in s])
  kap=F(1,10);t,P,G,s=lmi(BOXO,ONE,KO,kap,-1,'',[1,.2,.15,1,1.7,.8,10,20,20],dirs=[[0,1,1,0,0,0]]);sc=float(np.abs(P).max());print('離れる余裕',t,sc);P,G,s=P/sc,G/sc,s/sc
  P,G,s=roundall(P,G,s,10**5);E0,O=split(entries(BOXO,ONE,KO));print('増える行列',pd(matrix(P,G,s,E0,O,kap,-1)),'同じ向きの値',sum(P[i][j] for i in(1,2) for j in(1,2)))
  PO=json.load(open('region.json'))['P']
  C=next(c for c in (10**k for k in range(1,9)) if pd([[c*F(PO[i][j])-P[i][j] for j in range(6)] for i in range(6)]));print('Q <= C W, C =',C);print(np.array([[int(v) for v in r] for r in P]))
  json.dump(dict(new=new,old=dict(P=[[int(v) for v in r] for r in P],G=[[str(v) for v in r] for r in G],s=[str(v) for v in s],C=C)),open('damper.json','w'))
