import json
from fractions import Fraction as F
c=json.load(open('cert.json'));X=lambda k:[[F(v) for v in r] for r in c[k]];v=lambda k:[F(t) for t in c[k]]
def inv(U):
  n=len(U);A=[U[i][:]+[F(int(i==j)) for j in range(n)] for i in range(n)]
  for i in range(n):
    p=A[i][i];A[i]=[t/p for t in A[i]]
    for r in range(n):
      if r!=i:
        f=A[r][i];A[r]=[a-f*b for a,b in zip(A[r],A[i])]
  return [r[n:] for r in A]
q=lambda t:str(t.numerator) if t.denominator==1 else f'{t.numerator}/{t.denominator}'
mat=lambda M,s=';\n     ':'!!['+s.join(', '.join(q(t) for t in r) for r in M)+']'
vec=lambda V:'!['+', '.join(q(t) for t in V)+']'
def d(n,ty,b,doc=''):return (f'/-- {doc} -/\n' if doc else '')+f'def {n} : {ty} :=\n  {b}\n\n'
S6='Matrix (Fin 6) (Fin 6) ℚ'
o='''import Separation

/-! # 二重倒立振子のデータと証明書

このファイルの数値は Python が探した。正しさは Lean が検査するので、探し方は信頼しなくてよい。
状態は (台車の位置, 下の振子の角度, 上の振子の角度, それぞれの速度)。角度は鉛直上向きから測る。 -/

open Matrix

namespace Pendulum

'''
o+=d('A',S6,mat(X('A')),'線形化したモデルの `A`（台車 1 kg、振子の質点 0.2 kg・長さ 0.5 m が 2 個、g = 9.8）')
o+=d('B','Matrix (Fin 6) (Fin 1) ℚ','!!['+'; '.join(q(t) for t in v('B'))+']','入力は台車を押す力')
o+=d('C','Matrix (Fin 3) (Fin 6) ℚ',mat([[int(i==j)*F(1) for j in range(6)] for i in range(3)]),'センサ：台車の位置と 2 つの角度だけを測る')
o+=d('K','Matrix (Fin 1) (Fin 6) ℚ',mat([v('K')]),'LQR のゲインを整数に丸めたもの')
o+=d('L','Matrix (Fin 6) (Fin 3) ℚ',mat(X('L')),'定常カルマンゲインを整数に丸めたもの')
o+=d('P',S6,mat(X('P')),'制御器側の証明書')
o+=d('S',S6,mat(X('S')),'オブザーバ側の証明書')
for n,u,dd,doc in(('UP','UP','DP','`P = Uᵀ D U`'),('UM','UM','DM','`-(AₖᵀP + PAₖ) = Uᵀ D U`'),('US','US','DS','`S = Uᵀ D U`'),('UN','UN','DN','オブザーバ側の `-(AₗᵀS + SAₗ) = Uᵀ D U`')):
  o+=d(n,S6,mat(X(u)),doc)+d(n+'i',S6,mat(inv(X(u))),f'`{n}` の逆行列')+d(dd,'Fin 6 → ℚ',vec(v(dd)))
o+='end Pendulum\n';open('../Data.lean','w').write(o);print(len(o))
from cert import ldl
P=X('P');Q=[r[:] for r in P];Q[0][0]-=282;U,D=ldl(Q)
s=open('../Data.lean').read().replace('end Pendulum\n',d('UQ',S6,mat(U),'`P - 282 e₀e₀ᵀ = Uᵀ D U`（台車の移動範囲の証明書）')+d('UQi',S6,mat(inv(U)),'`UQ` の逆行列')+d('DQ','Fin 6 → ℚ',vec(D))+'end Pendulum\n')
open('../Data.lean','w').write(s)
