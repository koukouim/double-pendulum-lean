"""制御器 K と証明書 P を探し、有理数に丸め、8 つの頂点で厳密に検査して AdaptiveData.lean に書き出す"""
from adaptive_model import *
D,_=nominal(.5)
for e in (.01,.03,.05,.08,.1,.12):  # 誤差を少しずつ広げる
    r=synth(.5,pbox(e),.995,D);D=np.linalg.cholesky(r[0]).T
r=synth(.5,np.array([[float(x) for x in s] for s in simple]),.995,D);P,K=r[0]/r[0].max(),r[1]
Kq=[Fr(round(float(k)*10),10) for k in K];mu=Fr(199,200)
Pq=[[Fr(round(float((P[i,j]+P[j,i])/2)*10**6)) for j in range(8)] for i in range(8)]
def cl(p):
    F_=Aq(p)
    for j in range(8):
        F_[6][j]+=Ga_[0]*Kq[j];F_[7][j]+=Ga_[1]*Kq[j]
    return F_
V=list(itertools.product(*simple))
def inv(a):
    n=len(a);m=[r[:]+[Fr(i==j) for j in range(n)] for i,r in enumerate(a)]
    for k in range(n):
        q=m[k][k];m[k]=[x/q for x in m[k]]
        for i in range(n):
            if i!=k and m[i][k]:
                f=m[i][k];m[i]=[x-f*y for x,y in zip(m[i],m[k])]
    return [r[n:] for r in m]
assert pd(Pq) and all(pd([[mu*Pq[i][j]-w for j,w in enumerate(r)] for i,r in enumerate(mm(tr(cl(p)),mm(Pq,cl(p))))]) for p in V)
def fmt(x):return str(x.numerator) if x.denominator==1 else f'{x.numerator}/{x.denominator}'
def mat(M):return '!!['+';\n     '.join(', '.join(fmt(x) for x in r) for r in M)+']'
Z3=(Fr(0),)*3;e=[tuple(Fr(i==j) for i in range(3)) for j in range(3)]
sub=lambda a,b:[[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
A0=cl(Z3);Ai=[sub(cl(q),A0) for q in e];X0=Xq(Z3);Xi=[sub(Xq(q),X0) for q in e]
Pi=inv(Pq)
o=['import Mathlib.LinearAlgebra.Matrix.Notation','','/-! # 自動生成：未知パラメータつき二重倒立振子の制御器と証明書（`search/adaptive_cert.py`） -/','','set_option linter.all false','','namespace Adaptive.Data','']
def d(n,t,b,doc=None):
    if doc:o.append(f'/-- {doc} -/')
    o.append(f'def {n} : {t} :=\n  {b}\n')
M8='Matrix (Fin 8) (Fin 8) ℚ';M6='Matrix (Fin 6) (Fin 8) ℚ'
d('A0',M8,mat(A0),'閉ループの行列 `F(p) = A0 + p₁A1 + p₂A2 + p₃A3`（制御器 `u = Kz` を含む）')
for i in range(3):d(f'A{i+1}',M8,mat(Ai[i]))
d('X0',M6,mat(X0),'状態の推定 `X(p) = X0 + p₁X1 + p₂X2 + p₃X3`')
for i in range(3):d(f'X{i+1}',M6,mat(Xi[i]))
d('K','Fin 8 → ℚ','!['+', '.join(map(fmt,Kq))+']','制御器のゲイン')
d('P',M8,mat(Pq),'リアプノフの証明書')
d('Pi',M8,mat(Pi),'`P` の逆行列')
# unit upper LDL
def ldl(Mx):
    a=[r[:] for r in Mx];n=8;U=[[Fr(0)]*n for _ in range(n)];dd=[]
    for k in range(n):
        dd.append(a[k][k])
        for j in range(k,n):U[k][j]=a[k][j]/a[k][k]
        for i in range(k+1,n):
            f=a[i][k]/a[k][k]
            for j in range(n):a[i][j]-=f*a[k][j]
    return U,dd
U,dd=ldl(Pq);d('UP',M8,mat(U));d('DP','Fin 8 → ℚ','!['+', '.join(map(fmt,dd))+']')
Us=[];Ds=[]
for n,p in enumerate(V):
    F_=cl(p);W=mm(tr(F_),mm(Pq,F_));U,dd=ldl([[mu*Pq[i][j]-W[i][j] for j in range(8)] for i in range(8)])
    d(f'U{n}',M8,mat(U));d(f'D{n}','Fin 8 → ℚ','!['+', '.join(map(fmt,dd))+']')
o.append('end Adaptive.Data')
open(LEAN,'w').write('\n'.join(o)+'\n')
print('K =',[str(k) for k in Kq])
