# 直立の近くの V = eta'P eta（eta=(p, sin t1, sin t2, v, w1, w2)）を探し，整数に丸め，有理数で厳密に検査する
# 条件: |cos| の幅の中のどこでも，比較用の入力 û=-K eta で  V' + l(x,û) <= 0（HJB の最小値はこれ以下になる）
import numpy as np,json,cvxpy as cp
from fractions import Fraction as F
from math import isqrt
A,B,D,Wa,Wb=BOX=[F(37,250),F(101,1000),F(37,500),F(28,25),F(2,5)]
K=[8,-200,265,11,-9,42];Q=[60,2,2,1,F(1,10),F(1,10)];C=F(9);N=1000;UM=F(20);XM=F(19,20)
def low(v):return F(isqrt(int((1-v*v)*10**8)),10**4)-F(0)   # sqrt(1-v^2) の下側の有理数
mA,mB=low(A),low(B);m=min(mA,mB)
SD=F(int(D*(1+B*(A+B)/(2*m))*10**5)+1,10**5);mD=low(SD)
cc=lambda q:((1+q)/2,(1-q)/2)
(cA,hA),(cB,hB),(cD,hD)=cc(mA),cc(mB),cc(mD)
# (式, 係数, 中心, 半幅, 変数)
T=[(0,F(-1,5),cA,hA,7),(0,F(-1,10),cB,hB,8),(0,F(1,5),F(0),Wa*A,4),(0,F(1,10),F(0),Wb*B,5),(1,F(-1,5),cA,hA,6),(1,F(-1,20),cD,hD,8),(1,F(-1,20),F(0),Wb*SD,5),(2,F(-1,10),cB,hB,6),(2,F(-1,20),cD,hD,7),(2,F(1,20),F(0),Wa*SD,4)]
E0=[[F(0)]*9 for _ in range(3)]
for j in range(6):E0[0][j]=F(-K[j])
E0[0][6]=F(-7,5);E0[1][7]=F(-1,10);E0[2][8]=F(-1,20);E0[1][1]=F(49,25);E0[2][2]=F(49,50)
for i,c,mm,h,v in T:E0[i][v]+=c*mm
qb=[F(v) for v in Q];qb[1]=2*F(Q[1])/(1+mA);qb[2]=2*F(Q[2])/(1+mB)
RT=[(1,cA,hA,4),(2,cB,hB,5)]  # d sin t/dt = cos t * w
def build(P,G,s,num=False):
  Z=F(0);M=[[Z]*9 for _ in range(9)];rate={0:(3,F(1)),1:(4,cA),2:(5,cB),3:(6,F(1)),4:(7,F(1)),5:(8,F(1))}
  for i in range(6):
    for j in range(6):
      v,cf=rate[j];M[i][v]-=cf*P[i][j];M[v][i]-=cf*P[i][j];M[i][j]-=N*F(K[i]*K[j])
    M[i][i]-=N*qb[i]
  for a in range(9):
    for b in range(9):
      M[a][b]-=sum(G[a][i]*E0[i][b]+G[b][i]*E0[i][a] for i in range(3))
      for (i,c,mm,h,v),sj in zip(T,s):
        r=abs(c)*h;M[a][b]-=r*G[a][i]*G[b][i]/sj
        if a==b==v:M[a][b]-=r*sj
      for (k,_,h,v),sj in zip(RT,s[10:]):
        if a<6 and b<6:M[a][b]-=h*P[a][k]*P[b][k]/sj
        if a==b==v:M[a][b]-=h*sj
  return M
def ldl(M):
  n=len(M);W=[r[:] for r in M];U=[[F(int(i==j)) for j in range(n)] for i in range(n)];d=[]
  for k in range(n):
    d.append(W[k][k])
    if d[-1]<=0:return d,None
    for j in range(k+1,n):U[k][j]=W[k][j]/d[k]
    for i in range(k+1,n):
      for j in range(k+1,n):W[i][j]-=U[k][i]*U[k][j]*d[k]
  return d,U
BD=[('a',[0,1,0,0,0,0],A),('b',[0,0,1,0,0,0],B),('d',[0,1,-1,0,0,0],D),('α',[0,0,0,0,1,0],Wa),('β',[0,0,0,0,0,1],Wb),('u',K,UM),('p',[1,0,0,0,0,0],XM)]
if __name__=='__main__':
  fl=lambda M:np.array([[float(v) for v in r] for r in M]);I9=np.eye(9);P=cp.Variable((6,6),symmetric=True);G=cp.Variable((9,3));s=cp.Variable(12);mg=cp.Variable()
  Ph=np.zeros((9,6));Ph[:6]=np.eye(6);V0=np.zeros((6,9));V0[0,3]=1;V0[1,4]=float(cA);V0[2,5]=float(cB);V0[3:,6:]=np.eye(3)
  X=Ph@P@V0;Kf=np.array(K,float);sc=np.diag(1/np.array([1,.15,.1,1,1.1,.5,8,15,15]))
  S=X+X.T+G@fl(E0)+fl(E0).T@G.T+Ph@(np.diag([float(v) for v in qb])+np.outer(Kf,Kf))@Ph.T+mg*sc@sc
  r=[float(abs(c)*h) for i,c,mm,h,v in T]+[float(hA),float(hB)];vs=[v for *_,v in T]+[4,5]
  S=S+sum(s[j]*r[j]*np.outer(I9[v],I9[v]) for j,v in enumerate(vs))
  L=cp.vstack([np.sqrt(r[j])*G[:,T[j][0]] for j in range(10)]+[np.sqrt(r[10])*(Ph@P)[:,1],np.sqrt(r[11])*(Ph@P)[:,2]])
  c=[cp.bmat([[S,L.T],[L,-cp.diag(s)]])<<0]
  for _,v,b in BD:c.append(P>>1.003*float(C)*np.outer(np.array(v,float),np.array(v,float))/float(b)**2)
  for v,t in(([0,1,1,0,0,0],3.005),([0,1,-1,0,0,0],1.005)):c.append(cp.quad_form(np.array(v,float),P)*np.sin(np.radians(t))**2<=.998*float(C))
  p=cp.Problem(cp.Maximize(mg),c);p.solve(solver=cp.CLARABEL);print(p.status,mg.value)
  if mg.value is None or mg.value<=0:raise SystemExit
  Pi=[[F(int(round(N*v))) for v in r] for r in P.value];Gi=[[F(int(round(100*N*v)),100) for v in r] for r in G.value];si=[F(int(round(100*N*v)),100) for v in s.value]
  d,U=ldl(build(Pi,Gi,si));print('LDL min',float(min(d)),U is not None)
  for nm,v,b in BD:print(nm,min(ldl([[Pi[i][j]-N*C*F(v[i])*F(v[j])/b**2 for j in range(6)] for i in range(6)])[0])>0,end=' ')
  Pn=np.array([[int(v) for v in r] for r in Pi],float);print(Pn);q=lambda v:np.degrees(np.arcsin(np.sqrt(float(N*C)/(np.array(v)@Pn@np.array(v)))));print('same',q([0,1,1,0,0,0]),'opp',q([0,1,-1,0,0,0]))
  json.dump(dict(P=[[int(v) for v in r] for r in Pi],G=[[str(v) for v in r] for r in Gi],s=[str(v) for v in si]),open('hjb.json','w'))
  g0=np.linalg.solve([[1.4,.2,.1],[.2,.1,.05],[.1,.05,.05]],[1,0,0]);print('gain at upright',(g0@Pn[3:]/N).round(1))
