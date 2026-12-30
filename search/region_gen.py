# region.json（整数に丸めた証明書）から RegionData.lean を作る
import json
from fractions import Fraction as F
from region_cert import *
d=json.load(open('region.json'));N=d['N'];P=[[F(v) for v in r] for r in d['P']];G=[[F(v) for v in r] for r in d['G']];s=[F(v) for v in d['s']]
M,T=build(P,G,s);D9,U9=ldl(M);assert min(D9)>0
X=['p','a','b','v','α','β'];Z=X+['z₀','z₁','z₂']
def q(f,par=True):
  f=F(f);t=str(f.numerator) if f.denominator==1 else f'{f.numerator}/{f.denominator}'
  return f'({t})' if (f<0 or f.denominator!=1) and par else t
def lin(c,vs):return ' + '.join(f'{q(k)} * {v}' for k,v in zip(c,vs) if k!=0) or '0'
def V(vs):return ' + '.join(f'{q(P[i][j]*(1 if i==j else 2))} * ({vs[i]} * {vs[j]})' for i in range(6) for j in range(i,6))
def sq(D,U,vs):return ' +\n      '.join(f'{q(D[k])} * ({lin(U[k],vs)}) ^ 2' for k in range(len(D)))
o=['import Mathlib.Tactic.FieldSimp','import Mathlib.Tactic.Ring','import Mathlib.Tactic.Positivity','import Mathlib.Tactic.Linarith','import Mathlib.Tactic.LinearCombination','import Mathlib.Basic.Real.Basic','',
'/-! # 受け止める範囲の証明書（`search/region_gen.py` による自動生成）','','数値は Python が探した。正しさは Lean が検査するので、探し方は信頼しなくてよい。 -/','','set_option linter.style.longLine false','set_option maxHeartbeats 4000000','','namespace Pendulum.Region','',
'/-- 範囲を測る関数 `V`（2 次式） -/','def V (p a b v α β : ℝ) : ℝ :=\n  '+V(X),'',
'/-- 動く係数が 1 つ入る項の上界（相加・相乗平均の不等式） -/',
'theorem amgm {θ r s : ℝ} (l m : ℝ) (hθ : |θ| ≤ r) (hs : 0 < s) :\n    2 * (l * (θ * m)) ≤ r * (s * m ^ 2 + l ^ 2 / s) := by',
'  have h1 : 2 * (l * (θ * m)) ≤ |θ| * (2 * (|l| * |m|)) := by',
'    refine (le_abs_self _).trans (le_of_eq ?_)','    rw [abs_mul, abs_mul, abs_mul, abs_two]; ring',
'  have h2 : 2 * (|l| * |m|) ≤ s * m ^ 2 + l ^ 2 / s := by',
'    have e : s * m ^ 2 + l ^ 2 / s - 2 * (|l| * |m|) = (s * |m| - |l|) ^ 2 / s := by',
'      rw [← sq_abs m, ← sq_abs l]; field_simp; ring',
'    have : 0 ≤ (s * |m| - |l|) ^ 2 / s := by positivity','    linarith',
'  have h3 : 0 ≤ s * m ^ 2 + l ^ 2 / s := by positivity',
'  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (abs_nonneg θ)).trans (mul_le_mul_of_nonneg_right hθ h3))','']
KK=[F(k) for k in KI]
for nm,v,b,ds in(('a',[0,1,0,0,0,0],A,'下の振子の角度'),('b',[0,0,1,0,0,0],B,'上の振子の角度'),('d',[0,1,-1,0,0,0],D,'2 本の角度の差'),('α',[0,0,0,0,1,0],Wa,'下の振子の角速度'),('β',[0,0,0,0,0,1],Wb,'上の振子の角速度'),('u',KK,F(20),'LQR の力'),('p',[1,0,0,0,0,0],F(9,10),'台車の位置')):
  v=[F(t) for t in v];W=[[P[i][j]-N*v[i]*v[j]/b**2 for j in range(6)] for i in range(6)];Dv,Uv=ldl(W);assert min(Dv)>0
  o+=[f'/-- {ds}は、範囲の中で {b} を超えない -/',f'theorem bound_{nm} {{p a b v α β : ℝ}} (h : V p a b v α β < {N}) : |{lin(v,X)}| < {q(b)} := by',
  f'  have h1 : 0 ≤ {sq(Dv,Uv,X)} := by positivity',
  f'  have h2 : ({lin(v,X)}) ^ 2 < {q(b)} ^ 2 := by','    unfold V at h',f'    linear_combination {q(b*b/N)} * h + {q(b*b/N)} * h1','  exact abs_lt_of_sq_lt_sq h2 (by norm_num)','']
DP,UP=ldl(P)
o+=['theorem V_nonneg (p a b v α β : ℝ) : 0 ≤ V p a b v α β := by',f'  have h1 : 0 ≤ {sq(DP,UP,X)} := by positivity','  unfold V','  linear_combination h1','']
mn=F(1,10);DQ,UQ=ldl([[P[i][j]-(mn if i==j else 0) for j in range(6)] for i in range(6)]);assert min(DQ)>0
o+=['theorem V_pos (p a b v α β : ℝ) (h : p ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ v ≠ 0 ∨ α ≠ 0 ∨ β ≠ 0) :','    0 < V p a b v α β := by',f'  have h1 : 0 ≤ {sq(DQ,UQ,X)} := by positivity',
'  have h2 : 0 < p ^ 2 + a ^ 2 + b ^ 2 + v ^ 2 + α ^ 2 + β ^ 2 := by','    rcases h with h | h | h | h | h | h <;> positivity','  unfold V','  linear_combination h1 + 1 / 10 * h2','']
y=[lin(P[i],X) for i in range(6)];rate=['v','α','β','z₀','z₁','z₂']
dV=' +\n      '.join(f'({y[i]}) * {rate[i]}' for i in range(6))
o+=['/-- `V` の時間変化率。`z` は加速度 -/','def dV (p a b v α β z₀ z₁ z₂ : ℝ) : ℝ :=\n  2 * ('+dV+')','']
nm=['δ%d'%j for j in range(12)]
eq=[]
for i in range(3):
  E={6:F(-7,5)} if i==0 else ({7:F(-1,10)} if i==1 else {8:F(-1,20)})
  t=[f'{q(c)} * {Z[k]}' for k,c in E.items()]
  if i==0:t+=[f'{q(-k)} * {X[j]}' for j,k in enumerate(KK)]
  t+=[f'{q(c)} * (({q(m)} + {nm[j]}) * {Z[v]})' for j,(ii,c,m,h,v) in enumerate(T) if ii==i]
  eq.append(' + '.join(t))
hy='\n    '.join(f'(h{j} : |{nm[j]}| ≤ {q(h)})' for j,(i,c,m,h,v) in enumerate(T))
o+=['/-- **核心**：12 個の係数が決められた幅のどこにあっても、運動方程式を満たす限り `V` は減る。\n`δ` は係数の中心からのずれ -/',
 f'theorem core (p a b v α β z₀ z₁ z₂ {" ".join(nm)} : ℝ)\n    {hy}',
 '    '+'\n    '.join(f'(e{i} : {eq[i]} = 0)' for i in range(3))+' :','    dV p a b v α β z₀ z₁ z₂ ≤ -(1 / 5) * V p a b v α β := by']
l=[lin([G[r][i] for r in range(9)],Z) for i in range(3)]
for i in range(3):o.append(f'  obtain ⟨l{i}, hl{i}⟩ : ∃ l, l = {l[i]} := ⟨_, rfl⟩')
for j,(i,c,m,h,v) in enumerate(T):
  o.append(f'  have k{j} := amgm (θ := {q(c)} * {nm[j]}) (r := {q(abs(c)*h)}) (s := {q(s[j])}) l{i} {Z[v]}\n    (by rw [abs_mul]; norm_num [abs_of_pos, abs_of_neg]; linarith) (by norm_num)')
o.append(f'  have hM : 0 ≤ {sq(D9,U9,Z)} := by positivity')
o.append('  subst hl0 hl1 hl2')
o.append('  unfold dV V')
o.append('  linear_combination hM + '+' + '.join(f'k{j}' for j in range(12))+' - '+' - '.join(f'2 * ({l[i]}) * e{i}' for i in range(3)))
o+=['','end Pendulum.Region','']
open('../RegionData.lean','w').write('\n'.join(o))
print([(i,str(c),str(m),str(h),Z[v]) for i,c,m,h,v in T])
