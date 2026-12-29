# relearn.json（整数に丸めた証明書）から RelearnData.lean を作る
from relearn_cert import *
d=json.load(open('relearn.json'));C=F(d['C']);P=[[F(v) for v in r] for r in d['P']];G=[[F(v) for v in r] for r in d['G']];s=[F(v) for v in d['s']];NC=N*C;K=KN
fix,O=terms3(BOX,WID,K);RT=rate(BOX);qb=qbar(BOX);D9,U9=ldl(matrix(P,G,s,BOX,WID,K,N));assert U9 and min(D9)>0
X=['p','a','b','v','α','β'];Z=X+['z₀','z₁','z₂']
def q(f):
  f=F(f);t=str(f.numerator) if f.denominator==1 else f'{f.numerator}/{f.denominator}';return f'({t})' if (f<0 or f.denominator!=1) else t
def lin(c,vs):return ' + '.join(f'{q(k)} * {v}' for k,v in zip(c,vs) if k!=0) or '0'
def sq(D,U,vs):return ' +\n      '.join(f'{q(D[k])} * ({lin(U[k],vs)}) ^ 2' for k in range(len(D)))
o=['import RegionData','','/-! # 抵抗のある振子の検査に使う証明書（`search/relearn_gen.py` による自動生成）','','`a`, `b` は `sin θ₁`, `sin θ₂`。数値は Python が探した。正しさは Lean が検査する。 -/','','set_option linter.style.longLine false','set_option maxHeartbeats 8000000','','namespace Damper.Cert','',
'/-- 新しい検査に使う関数の 1000 倍（`p`, `sin θ₁`, `sin θ₂` と速度の 2 次式） -/','def U (p a b v α β : ℝ) : ℝ :=\n  '+' + '.join(f'{q(P[i][j]*(1 if i==j else 2))} * ({X[i]} * {X[j]})' for i in range(6) for j in range(i,6)),'']
for nm,v,b in LIM(BOX):
  v=[F(t) for t in v];Dv,Uv=ldl([[P[i][j]-NC*v[i]*v[j]/b**2 for j in range(6)] for i in range(6)]);assert min(Dv)>0
  o+=[f'theorem bound_{nm} {{p a b v α β : ℝ}} (h : U p a b v α β < {NC}) : |{lin(v,X)}| < {q(b)} := by',f'  have h1 : 0 ≤ {sq(Dv,Uv,X)} := by positivity',f'  have h2 : ({lin(v,X)}) ^ 2 < {q(b)} ^ 2 := by','    unfold U at h',f'    linear_combination {q(b*b/NC)} * h + {q(b*b/NC)} * h1','  exact abs_lt_of_sq_lt_sq h2 (by norm_num)','']
DQ,UQ=ldl([[P[i][j]-(F(100) if i==j else 0) for j in range(6)] for i in range(6)]);assert min(DQ)>0
o+=['theorem U_ge (p a b v α β : ℝ) :','    100 * (p ^ 2 + a ^ 2 + b ^ 2 + v ^ 2 + α ^ 2 + β ^ 2) ≤ U p a b v α β := by',f'  have h1 : 0 ≤ {sq(DQ,UQ,X)} := by positivity','  unfold U','  linear_combination h1','']
y=[lin(P[i],X) for i in range(6)]
o+=['/-- `U` の時間変化率。`ra`, `rb` は `sin θ₁`, `sin θ₂` の変化率、`z` は加速度 -/','def dU (p a b v α β ra rb z₀ z₁ z₂ : ℝ) : ℝ :=\n  2 * ('+' +\n      '.join(f'({y[i]}) * {r}' for i,r in enumerate(['v','ra','rb','z₀','z₁','z₂']))+')','']
n=len(O);nm=[f'δ{j}' for j in range(n+2)];hw=[t[0] for t in O]+[r[2] for r in RT];E0=E0of(fix);eq=[]
for i in range(3):eq.append(lin(E0[i],Z)+''.join(f' + {q(w[i])} * ({nm[j]} * ({lin(v,Z)}))' for j,(h,w,v,_) in enumerate(O) if w[i]))
hy='\n    '.join(f'(h{j} : |{nm[j]}| ≤ {q(h)})' for j,h in enumerate(hw));cost=' + '.join(f'{q(qb[i])} * {X[i]} ^ 2' for i in range(6))
o+=['/-- **核心**：5 個の値が候補のどこにあっても、比較用の力で、`U` の変化率とコストの和は 0 以下。\n`δ` は、5 個の値や cos などが中心からずれる量 -/',f'theorem core (p a b v α β z₀ z₁ z₂ {" ".join(nm)} : ℝ)\n    {hy}','    '+'\n    '.join(f'(e{i} : {eq[i]} = 0)' for i in range(3))+' :',f'    dU p a b v α β (({q(RT[0][1])} + δ{n}) * α) (({q(RT[1][1])} + δ{n+1}) * β) z₀ z₁ z₂ +\n      1000 * ({cost}) ≤ 0 := by']
l=[lin([G[r][i] for r in range(9)],Z) for i in range(3)]+[y[1],y[2]]
for i in range(5):o.append(f'  obtain ⟨l{i}, hl{i}⟩ : ∃ l, l = {l[i]} := ⟨_, rfl⟩')
for j,(h,w,v,_) in enumerate(O):o.append(f'  have k{j} := Pendulum.Region.amgm (θ := {nm[j]}) (r := {q(h)}) (s := {q(s[j])}) ({lin(w,["l0","l1","l2"])}) ({lin(v,Z)}) h{j} (by norm_num)')
for k,v in((0,'α'),(1,'β')):o.append(f'  have k{n+k} := Pendulum.Region.amgm (θ := {nm[n+k]}) (r := {q(hw[n+k])}) (s := {q(s[n+k])}) l{3+k} {v} h{n+k} (by norm_num)')
o+=[f'  have hM : 0 ≤ {sq(D9,U9,Z)} := by positivity','  subst hl0 hl1 hl2 hl3 hl4','  unfold dU','  linear_combination hM + '+' + '.join(f'k{j}' for j in range(n+2))+' - '+' - '.join(f'2 * ({l[i]}) * e{i}' for i in range(3)),'','end Damper.Cert','']
open('../RelearnData.lean','w').write('\n'.join(o))
mA,mB,SD,mD=geo(BOX);print(dict(mA=str(mA),mB=str(mB),SD=str(SD),mD=str(mD),ca=[str((1+mA)/2),str((1-mA)/2)],cb=[str((1+mB)/2),str((1-mB)/2)],cd=[str((1+mD)/2),str((1-mD)/2)],q1=str(qb[1]),q2=str(qb[2])))
for j,(h,w,v,t) in enumerate(O):print(j,t,h,[str(i) for i in w],lin(v,Z))
print([str(h) for h in hw[-2:]]);print([[int(v) for v in r] for r in P])
