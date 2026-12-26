import re,json,numpy as np
src=open('cert.py').read().split("fl=lambda")[0]
exec(src)
from scipy.linalg import solve_continuous_are as care
Af=np.array([[float(v) for v in r] for r in A]);Bf=np.array([[float(v)] for v in B])
P0=care(Af,Bf,np.diag([10,100,100,1,1,1.]),np.array([[.1]]))
K=[F(v) for v in (10,-248,354,16,-8,58)]
P=[[F(int(round(v*100))) for v in r] for r in P0]
def inv(U):
    n=len(U);M=[r[:]+[F(int(i==j)) for j in range(n)] for i,r in enumerate(U)]
    for k in range(n-1,-1,-1):
        for i in range(k):
            f=M[i][k];M[i]=[a-f*b for a,b in zip(M[i],M[k])]
    return [r[n:] for r in M]
o=[]
mt=lambda X:'!!['+';\n     '.join(', '.join(str(v) for v in r) for r in X)+']'
D=lambda n,t,b,doc:o.append(f'/-- {doc} -/\ndef {n} : {t} :=\n  {b}\n')
S='Matrix (Fin 6) (Fin 6) ℚ'
D('PR',S,mt(P),'リカッチ方程式の解を 100 倍して整数に丸めたもの')
def put(sfx,X,doc):
    U,d=ldl(X);D('U'+sfx,S,mt(U),doc);D('U'+sfx+'i',S,mt(inv(U)),f'`U{sfx}` の逆行列');D('D'+sfx,'Fin 6 → ℚ','!['+', '.join(map(str,d))+']',f'`U{sfx}` に対応する対角成分（すべて正）')
put('R',P,'`PR = Uᵀ D U`')
for sfx,r in (('lo',F(3,5)),('hi',F(3))):
    Ac=[[A[i][j]-r*B[i]*K[j] for j in range(6)] for i in range(6)]
    M=add(mul(T(Ac),P),mul(P,Ac));M=[[-v for v in q] for q in M]
    put(sfx,M,f'モータの力が {r} 倍のときの減少分の分解')
print(max(abs(int(v)) for r in P for v in r))
open('../RobustData.lean','w').write('import Data\n\n/-! # モータの力が変わっても使える証明書のデータ -/\n\nopen Matrix\n\nnamespace Pendulum\n\n'+'\n'.join(o)+'\nend Pendulum\n')
