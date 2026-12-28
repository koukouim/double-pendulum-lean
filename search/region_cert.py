# 範囲の証明書を整数に丸め，有理数で厳密に検査して書き出す
import numpy as np,json,warnings;warnings.filterwarnings('ignore')
from fractions import Fraction as F
import region_lmi
from region_lmi import *
box=[F(22,100),F(15,100),F(11,100),F(17,10),F(8,10)]
A,B,D,Wa,Wb=box;KI=[10,-248,354,16,-8,58];kap=F(1,5)
def build(P,G,s):
  cA,cB,cD=1-A*A/4,1-B*B/4,1-D*D/4;sA,sB=1-A*A/12,1-B*B/12
  T=[(0,F(-1,5),cA,A*A/4,7),(0,F(-1,10),cB,B*B/4,8),(0,F(1,5),F(0),Wa*A,4),(0,F(1,10),F(0),Wb*B,5),
     (1,F(-1,5),cA,A*A/4,6),(1,F(-1,20),cD,D*D/4,8),(1,F(49,25),sA,A*A/12,1),(1,F(-1,20),F(0),Wb*D,5),
     (2,F(-1,10),cB,B*B/4,6),(2,F(-1,20),cD,D*D/4,7),(2,F(49,50),sB,B*B/12,2),(2,F(1,20),F(0),Wa*D,4)]
  E0=[[F(0)]*9 for _ in range(3)];E0[0][6]=F(-7,5)
  for j in range(6):E0[0][j]=F(-KI[j])
  E0[1][7]=F(-1,10);E0[2][8]=F(-1,20)
  for i,c,m,h,v in T:E0[i][v]+=c*m
  M=[[F(0)]*9 for _ in range(9)]
  vel=lambda j:j+3   # d/dt x_j = zeta_{j+3}
  for i in range(6):
    for j in range(6):
      M[i][vel(j)]-=P[i][j];M[vel(j)][i]-=P[i][j];M[i][j]-=kap*P[i][j]
  for a in range(9):
    for b in range(9):
      M[a][b]-=sum(G[a][i]*E0[i][b]+G[b][i]*E0[i][a] for i in range(3))
      for (i,c,m,h,v),sj in zip(T,s):
        r=abs(c)*h;M[a][b]-=r*G[a][i]*G[b][i]/sj
        if a==b==v:M[a][b]-=r*sj
  return M,T
def ldl(M):
  n=len(M);W=[r[:] for r in M];U=[[F(int(i==j)) for j in range(n)] for i in range(n)];d=[]
  for k in range(n):
    d.append(W[k][k])
    if d[-1]<=0:return d,None
    for j in range(k+1,n):U[k][j]=W[k][j]/d[k]
    for i in range(k+1,n):
      for j in range(k+1,n):W[i][j]-=U[k][i]*U[k][j]*d[k]
  return d,U
if __name__=='__main__':
  # 余裕を持たせて解く：傾きの条件を固定し，行列の余裕を最大化
  bf=[float(v) for v in box];E0,T=terms(*bf);r=np.array([h for _,h,_ in T])
  P=cp.Variable((6,6),symmetric=True);G=cp.Variable((9,3));s=cp.Variable(12);mg=cp.Variable()
  Ph=np.zeros((9,6));Ph[:6]=np.eye(6);Vh=np.zeros((6,9));Vh[:3,3:6]=np.eye(3);Vh[3:,6:]=np.eye(3)
  X=Ph@P@Vh;sc=np.diag(1/np.array([1,.2,.15,1,1.7,.8,10,20,20]))
  Q=X+X.T+.2*Ph@P@Ph.T+G@E0+E0.T@G.T+sum(s[j]*r[j]*np.outer(v,v) for j,(i,h,v) in enumerate(T))+mg*sc@sc
  L=cp.vstack([np.sqrt(r[j])*G[:,i] for j,(i,h,v) in enumerate(T)]);c=[cp.bmat([[Q,L.T],[L,-cp.diag(s)]])<<0]
  ee=np.eye(6)
  for v,b in((ee[1],bf[0]),(ee[2],bf[1]),(ee[1]-ee[2],bf[2]),(ee[4],bf[3]),(ee[5],bf[4]),(K,20),(ee[0],.9)):c.append(P>>1.002*np.outer(v,v)/b**2)
  import sys
  a1,a2=float(sys.argv[1]),float(sys.argv[2])
  for v,t in((np.array([0,1,1,0,0,0.]),a1),(np.array([0,1,-1,0,0,0.]),a2)):c.append(cp.quad_form(v,P)*t*t<=.998)
  p=cp.Problem(cp.Maximize(mg),c);p.solve(solver=cp.CLARABEL);print(p.status,mg.value,'P eig',np.linalg.eigvalsh(P.value))
  if mg.value is None or mg.value<=0:sys.exit()
  N=1000
  Pi=[[F(int(round(N*v))) for v in r] for r in P.value];Gi=[[F(int(round(1000*N*v)),1000) for v in r] for r in G.value];si=[F(int(round(1000*N*v)),1000) for v in s.value]
  M,T=build(Pi,Gi,si);d,U=ldl(M);print('LDL min',float(min(d)),'U ok',U is not None)
  def chk(v,b):  # N^{-1}... P >= N vv'/b^2
    W=[[Pi[i][j]-N*F(v[i])*F(v[j])/b**2 for j in range(6)] for i in range(6)];return min(ldl(W)[0])>0
  for nm,v,b in(('a',[0,1,0,0,0,0],A),('b',[0,0,1,0,0,0],B),('d',[0,1,-1,0,0,0],D),('wa',[0,0,0,0,1,0],Wa),('wb',[0,0,0,0,0,1],Wb),('u',KI,F(20)),('cart',[1,0,0,0,0,0],F(9,10))):print(nm,chk(v,b))
  json.dump(dict(P=[[int(v) for v in r] for r in Pi],G=[[str(v) for v in r] for r in Gi],s=[str(v) for v in si],N=N),open('region.json','w'))
  Pn=np.array([[int(v) for v in r] for r in Pi]);print(Pn);q=lambda v:np.degrees(np.sqrt(N/(np.array(v)@Pn@np.array(v))));print('same',q([0,1,1,0,0,0]),'opp',q([0,1,-1,0,0,0]),'cart rest',np.sqrt(N/Pn[0,0]))
  print(max(len(str(x)) for r in U for x in r))
