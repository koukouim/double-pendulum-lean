import sympy as sp,json
R=sp.Rational
A=sp.Matrix(6,6,lambda i,j:0)
for i in range(3):A[i,i+3]=1
A[3,1]=R(-98,25);A[4,1]=R(1176,25);A[4,2]=R(-98,5);A[5,1]=R(-196,5);A[5,2]=R(196,5)
b=sp.Matrix([0,0,0,1,-2,0]);c=sp.Matrix([[1,0,0,0,0,0]])
def chain(A,b):
    v=[b]
    for _ in range(5):v.append(A*v[-1])
    return v
v=chain(A,b);w=chain(A.T,c.T)
CT=sp.Matrix.hstack(*v);OB=sp.Matrix.hstack(*w).T
f=lambda M:'!!['+';\n     '.join(', '.join(str(M[i,j]) for j in range(6)) for i in range(6))+']'
g=lambda u:'!['+', '.join(map(str,u))+']'
o=[]
for n,M,doc in (('CT',CT,'可制御性行列 `[b, Ab, …, A⁵b]` を計算した結果'),('CTi',CT.inv(),'`CT` の逆行列'),('OB',OB,'台車の位置センサに対する可観測性行列を計算した結果'),('OBi',OB.inv(),'`OB` の逆行列')):
    o.append(f'/-- {doc} -/\ndef {n} : Matrix (Fin 6) (Fin 6) ℚ :=\n  {f(M)}\n')
s=open('../Data.lean').read()
if 'def CTi' not in s: open('../Data.lean','w').write(s.replace('end Pendulum\n','\n'.join(o)+'\nend Pendulum\n'))
