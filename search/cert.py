import numpy as np,json
from fractions import Fraction as F
from scipy.linalg import solve_continuous_lyapunov as lyap
z=np.load('d.npz');s=json.load(open('sys.json'));A=[[F(v) for v in r] for r in s['A']];B=[F(v) for v in s['B']]
mul=lambda X,Y:[[sum(a*b for a,b in zip(r,c)) for c in zip(*Y)] for r in X]
T=lambda X:[list(r) for r in zip(*X)];add=lambda X,Y,k=1:[[a+k*b for a,b in zip(r,q)] for r,q in zip(X,Y)]
def ldl(P):
  n=len(P);S=[r[:] for r in P];U=[[F(int(i==j)) for j in range(n)] for i in range(n)];D=[]
  for k in range(n):
    d=S[k][k];D.append(d)
    if d<=0:return None
    for j in range(k+1,n):U[k][j]=S[k][j]/d
    for i in range(k+1,n):
      for j in range(k+1,n):S[i][j]-=S[i][k]*S[k][j]/d
  return U,D
fl=lambda X:np.array([[float(v) for v in r] for r in X])
K=[F(int(round(v))) for v in z['K'][0]];Acl=[[A[i][j]-B[i]*K[j] for j in range(6)] for i in range(6)]
print('K',[int(k) for k in K],np.round(np.linalg.eigvals(fl(Acl)),3))
L=[[F(int(round(v))) for v in r] for r in z['L']];Ao=[[A[i][j]-(L[i][j] if j<3 else 0) for j in range(6)] for i in range(6)]
print('L',[[int(v) for v in r] for r in L],np.round(np.linalg.eigvals(fl(Ao)),3))
def cert(Ac,name):
  Acf=fl(Ac);best=None
  for q in ([1]*6,[10,100,100,1,1,1],[1,10,10,.1,.1,.1],[5,50,50,1,1,1]):
    P0=lyap(Acf.T,-np.diag(q).astype(float));P0=(P0+P0.T)/2
    for sc in (1,2,5,10,20,50,100,200,500,1000,3000,10000):
      P=[[F(int(round(v*sc/ np.abs(P0).max()*10))) for v in r] for r in P0]
      a=ldl(P)
      if not a:continue
      M=add(mul(T(Ac),P),mul(P,Ac));M=[[-v for v in r] for r in M];b=ldl(M)
      if b:
        dg=max(len(str(v.numerator))+len(str(v.denominator)) for X in(a,b) for v in [x for r in X[0] for x in r]+X[1])
        m=max(abs(int(v)) for r in P for v in r);cand=(m,dg,q,P,M,a,b)
        if best is None or m<best[0]:best=cand
        break
  m,dg,q,P,M,a,b=best;print(name,'max entry',m,'digits',dg,'Q',q);print(np.array([[int(v) for v in r] for r in P]))
  Pf,Mf=fl(P),fl(M);print('eig P',np.linalg.eigvalsh(Pf).round(3),'eig M',np.linalg.eigvalsh(Mf).round(3));return P,M,a,b
c=cert(Acl,'LQR');o=cert(Ao,'OBS')
st=lambda X:[[str(v) for v in r] for r in X]
json.dump(dict(A=st(A),B=[str(v) for v in B],K=[str(v) for v in K],L=st(L),Acl=st(Acl),Ao=st(Ao),
  P=st(c[0]),M=st(c[1]),UP=st(c[2][0]),DP=[str(v) for v in c[2][1]],UM=st(c[3][0]),DM=[str(v) for v in c[3][1]],
  S=st(o[0]),N=st(o[1]),US=st(o[2][0]),DS=[str(v) for v in o[2][1]],UN=st(o[3][0]),DN=[str(v) for v in o[3][1]]),open('cert.json','w'),indent=0)
