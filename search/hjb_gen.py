# hjb.json（整数に丸めた証明書）から HjbData.lean を作る
from hjb_cert import *
d=json.load(open('hjb.json'));P=[[F(v) for v in r] for r in d['P']];G=[[F(v) for v in r] for r in d['G']];s=[F(v) for v in d['s']]
D9,U9=ldl(build(P,G,s));assert U9 and min(D9)>0
X=['p','a','b','v','α','β'];Z=X+['z₀','z₁','z₂'];NC=N*C
def q(f,par=True):
  f=F(f);t=str(f.numerator) if f.denominator==1 else f'{f.numerator}/{f.denominator}'
  return f'({t})' if (f<0 or f.denominator!=1) and par else t
def lin(c,vs):return ' + '.join(f'{q(k)} * {v}' for k,v in zip(c,vs) if k!=0) or '0'
def sq(D,U,vs):return ' +\n      '.join(f'{q(D[k])} * ({lin(U[k],vs)}) ^ 2' for k in range(len(D)))
quadV=' + '.join(f'{q(P[i][j]*(1 if i==j else 2))} * ({X[i]} * {X[j]})' for i in range(6) for j in range(i,6))
o=['import RegionData','','/-! # 直立の近くの HJB の証明書（`search/hjb_gen.py` による自動生成）','','`a`, `b` は `sin θ₁`, `sin θ₂`。数値は Python が探した。正しさは Lean が検査する。 -/','','set_option linter.style.longLine false','set_option maxHeartbeats 4000000','','namespace Pendulum.HjbCert','',
'/-- 残りコスト `V` の 1000 倍（`p`, `sin θ₁`, `sin θ₂` と速度の 2 次式） -/','def U (p a b v α β : ℝ) : ℝ :=\n  '+quadV,'']
for nm,v,b in BD:
  v=[F(t) for t in v];W=[[P[i][j]-NC*v[i]*v[j]/b**2 for j in range(6)] for i in range(6)];Dv,Uv=ldl(W);assert min(Dv)>0
  o+=[f'theorem bound_{nm} {{p a b v α β : ℝ}} (h : U p a b v α β < {NC}) : |{lin(v,X)}| < {q(b)} := by',
  f'  have h1 : 0 ≤ {sq(Dv,Uv,X)} := by positivity',f'  have h2 : ({lin(v,X)}) ^ 2 < {q(b)} ^ 2 := by','    unfold U at h',f'    linear_combination {q(b*b/NC)} * h + {q(b*b/NC)} * h1','  exact abs_lt_of_sq_lt_sq h2 (by norm_num)','']
DQ,UQ=ldl([[P[i][j]-(F(100) if i==j else 0) for j in range(6)] for i in range(6)]);assert min(DQ)>0
o+=['theorem U_ge (p a b v α β : ℝ) :','    100 * (p ^ 2 + a ^ 2 + b ^ 2 + v ^ 2 + α ^ 2 + β ^ 2) ≤ U p a b v α β := by',f'  have h1 : 0 ≤ {sq(DQ,UQ,X)} := by positivity','  unfold U','  linear_combination h1','']
y=[lin(P[i],X) for i in range(6)]
o+=['/-- `U` の時間変化率。`ra`, `rb` は `sin θ₁`, `sin θ₂` の変化率、`z` は加速度 -/','def dU (p a b v α β ra rb z₀ z₁ z₂ : ℝ) : ℝ :=\n  2 * ('+' +\n      '.join(f'({y[i]}) * {r}' for i,r in enumerate(['v','ra','rb','z₀','z₁','z₂']))+')','']
nm=['δ%d'%j for j in range(12)];eq=[]
for i in range(3):
  t=[f'{q({0:F(-7,5),1:F(-1,10),2:F(-1,20)}[i])} * {Z[6+i]}']
  if i==0:t+=[f'{q(-F(k))} * {X[j]}' for j,k in enumerate(K)]
  if i==1:t+=['(49/25) * a']
  if i==2:t+=['(49/50) * b']
  t+=[f'{q(c)} * (({q(m_)} + {nm[j]}) * {Z[v]})' for j,(ii,c,m_,h,v) in enumerate(T) if ii==i];eq.append(' + '.join(t))
hw=[h for i,c,m_,h,v in T]+[hA,hB];hy='\n    '.join(f'(h{j} : |{nm[j]}| ≤ {q(h)})' for j,h in enumerate(hw))
cost=' + '.join(f'{q(qb[i])} * {X[i]} ^ 2' for i in range(6))+f' + ({lin([F(k) for k in K],X)}) ^ 2'
o+=['/-- **核心**：比較用の入力 `-(8p - 200 sin θ₁ + …)` で、`V` の変化率とコストの和は 0 以下。\n`δ` は、cos などが中心からずれる量。`sin` は近似せず、そのまま変数として扱う -/',
 f'theorem core (p a b v α β z₀ z₁ z₂ {" ".join(nm)} : ℝ)\n    {hy}','    '+'\n    '.join(f'(e{i} : {eq[i]} = 0)' for i in range(3))+' :',
 f'    dU p a b v α β (({q(cA)} + δ10) * α) (({q(cB)} + δ11) * β) z₀ z₁ z₂ +\n      1000 * ({cost}) ≤ 0 := by']
l=[lin([G[r][i] for r in range(9)],Z) for i in range(3)]+[y[1],y[2]]
for i in range(5):o.append(f'  obtain ⟨l{i}, hl{i}⟩ : ∃ l, l = {l[i]} := ⟨_, rfl⟩')
for j,(i,c,m_,h,v) in enumerate(T):o.append(f'  have k{j} := Region.amgm (θ := {q(c)} * {nm[j]}) (r := {q(abs(c)*h)}) (s := {q(s[j])}) l{i} {Z[v]}\n    (by rw [abs_mul]; norm_num [abs_of_pos, abs_of_neg]; linarith) (by norm_num)')
for j,v in((10,'α'),(11,'β')):o.append(f'  have k{j} := Region.amgm (θ := {nm[j]}) (r := {q(hw[j])}) (s := {q(s[j])}) l{j-7} {v} h{j} (by norm_num)')
o+=[f'  have hM : 0 ≤ {sq(D9,U9,Z)} := by positivity','  subst hl0 hl1 hl2 hl3 hl4','  unfold dU','  linear_combination hM + '+' + '.join(f'k{j}' for j in range(12))+' - '+' - '.join(f'2 * ({l[i]}) * e{i}' for i in range(3)),'','end Pendulum.HjbCert','']
open('../HjbData.lean','w').write('\n'.join(o))
print(dict(mA=mA,mB=mB,SD=SD,mD=mD,cA=cA,hA=hA,cB=cB,hB=hB,cD=cD,hD=hD,q1=qb[1],q2=qb[2]));print([str(h) for h in hw])
