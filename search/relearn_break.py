# 第 4 回の検査が、抵抗のある振子では、どんな力を使っても通らない状態を探す（2 本ともまっすぐ立ち、速度だけがある状態）
import json,numpy as np
from fractions import Fraction as F
from scipy.linalg import eigh,null_space
P=[[F(v) for v in r] for r in json.load(open('hjb.json'))['P']];QC=[60,2,2,1,F(1,10),F(1,10)];IX=[0,3,4,5]
def inv3(M):
  import sympy as sp
  return [[F(int(v.p),int(v.q)) for v in r] for r in sp.Matrix(3,3,[sp.Rational(t.numerator,t.denominator) for r in M for t in r]).inv().tolist()]
MI=inv3([[F(7,5),F(1,5),F(1,10)],[F(1,5),F(1,10),F(1,20)],[F(1,10),F(1,20),F(1,20)]])
def quad(c):  # θ=0 のとき  Vh' + q の 2 次式の行列（力の項は別）と、力に掛かるベクトル
  c=F(c);A=[[F(0)]*4 for _ in range(6)];A[0][1]=F(1)
  A[1][2]=F(1);A[2][3]=F(1)   # sin θ の変化率 = cos θ·ω = ω
  T=[[0,0,0,0],[0,0,-2*c,c],[0,0,c,-c]]
  for i in range(3):
    for j in range(4):A[3+i][j]=sum(MI[i][k]*T[k][j] for k in range(3))
  Pr=[P[i] for i in IX];M=[[sum(Pr[a][i]*A[i][b] for i in range(6))+sum(Pr[b][i]*A[i][a] for i in range(6)) for b in range(4)] for a in range(4)]
  for a,i in enumerate(IX):M[a][a]+=1000*F(QC[i])
  g=[2*sum(Pr[a][3+k]*MI[k][0] for k in range(3)) for a in range(4)];return M,g
if __name__=='__main__':
  P4=np.array([[float(P[i][j]) for j in IX] for i in IX])
  for c in(0,F(1,200),F(1,100),F(3,200),F(1,50),F(1,20)):
    M,g=quad(c);N=null_space(np.array([[float(v) for v in g]]));Mf=np.array(M,float);w,v=eigh(N.T@Mf@N,N.T@P4@N);print('c',float(c),'最大の増え方/V',w[-1].round(4),(N@v[:,-1]/abs(N@v[:,-1]).max()).round(4))
  M,g=quad(F(1,20));k=1/1
  for y in([None,F(7,10),F(-1),F(-7,20)],):
    y[0]=-(g[1]*y[1]+g[2]*y[2]+g[3]*y[3])/g[0];val=sum(y[a]*y[b]*M[a][b] for a in range(4) for b in range(4));V4=sum(y[a]*y[b]*P[i][j] for a,i in enumerate(IX) for b,j in enumerate(IX));print(y,'Vh*1000',float(V4),V4,'変化+コスト',float(val),val,'比',float(val/V4))
