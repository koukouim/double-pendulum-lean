# damper.json（整数に丸めた証明書）から DamperData.lean を作る
import json
from damper_cert import *
d=json.load(open('damper.json'));Z=X+['z₀','z₁','z₂']
def q(f):
  f=F(f);t=str(f.numerator) if f.denominator==1 else f'{f.numerator}/{f.denominator}';return f'({t})' if f<0 or f.denominator!=1 else t
def lin(c,vs):return ' + '.join(f'{q(k)} * {v}' for k,v in zip(c,vs) if k!=0) or '0'
def quad(P,vs):return ' + '.join(f'{q(P[i][j]*(1 if i==j else 2))} * ({vs[i]} * {vs[j]})' for i in range(6) for j in range(i,6) if P[i][j]!=0)
def sq(M,vs):
  D,U=ldl(M);assert min(D)>0;return ' +\n      '.join(f'{q(D[k])} * ({lin(U[k],vs)}) ^ 2' for k in range(len(D)))
o=['import RegionData','','/-! # ヒンジに抵抗があるときの証明書（`search/damper_gen.py` による自動生成）','','数値は Python が探した。正しさは Lean が検査するので、探し方は信頼しなくてよい。 -/','','set_option linter.style.longLine false','set_option maxHeartbeats 4000000','','namespace Damper.Data','','open Pendulum.Region (amgm)','']
def funcs(nm,P,doc):
  y=[lin(P[i],X) for i in range(6)];r=['v','α','β','z₀','z₁','z₂'];g=' +\n      '.join(f'({y[i]}) * {r[i]}' for i in range(6))
  return [f'/-- {doc} -/',f'def {nm} (p a b v α β : ℝ) : ℝ :=\n  {quad(P,X)}','',f'/-- `{nm}` の時間変化率。`z` は加速度 -/',f'def d{nm} (p a b v α β z₀ z₁ z₂ : ℝ) : ℝ :=\n  2 * ({g})','']
def core(name,V,P,G,s,box,par,K,kap,sign,doc):
  E0,O=split(entries(box,par,K));M=matrix(P,G,s,E0,O,kap,sign);n=len(O);T=entries(box,par,K);fix=[(i,lo,v) for i,lo,hi,v,_ in T if lo==hi]
  eq=[]
  for i in range(3):eq.append(' + '.join([f'k{j} * ({lin(v,Z)})' for j,(ii,c,h,v,_) in enumerate(O) if ii==i]+[f'{q(c)} * ({lin(v,Z)})' for ii,c,v in fix if ii==i]))
  hy='\n    '.join(f'(h{j} : |k{j} - {q(c)}| ≤ {q(h)})' for j,(i,c,h,v,_) in enumerate(O))
  goal=f'd{V} p a b v α β z₀ z₁ z₂ ≤ -{q(kap)} * {V} p a b v α β' if sign>0 else f'{q(kap)} * {V} p a b v α β ≤ d{V} p a b v α β z₀ z₁ z₂'
  r=[f'/-- {doc} -/',f'theorem {name} (p a b v α β z₀ z₁ z₂ {" ".join(f"k{j}" for j in range(n))} : ℝ)\n    {hy}','    '+'\n    '.join(f'(e{i} : {eq[i]} = 0)' for i in range(3))+' :',f'    {goal} := by']
  l=[lin([G[a][i] for a in range(9)],Z) for i in range(3)]
  for i in range(3):r.append(f'  obtain ⟨l{i}, hl{i}⟩ : ∃ l, l = {l[i]} := ⟨_, rfl⟩')
  for j,(i,c,h,v,_) in enumerate(O):r.append(f'  have m{j} := amgm (θ := k{j} - {q(c)}) (s := {q(s[j])}) l{i} ({lin(v,Z)}) h{j} (by norm_num)')
  r+=[f'  have hM : 0 ≤ {sq(M,Z)} := by positivity','  subst hl0 hl1 hl2',f'  unfold d{V} {V}','  linear_combination hM + '+' + '.join(f'm{j}' for j in range(n))+' - '+' - '.join(f'2 * ({l[i]}) * e{i}' for i in range(3)),''];return r,O
get=lambda t:([[F(v) for v in r] for r in t['P']],[[F(v) for v in r] for r in t['G']],[F(v) for v in t['s']])
P,G,s=get(d['new']);N=1000
o+=funcs('V',P,'新しい範囲を測る 2 次式')
for nm,v,b,ds in(('a',[0,1,0,0,0,0],BOXN[0],'下の振子の角度'),('b',[0,0,1,0,0,0],BOXN[1],'上の振子の角度'),('d',[0,1,-1,0,0,0],BOXN[2],'2 本の角度の差'),('α',[0,0,0,0,1,0],BOXN[3],'下の振子の角速度'),('β',[0,0,0,0,0,1],BOXN[4],'上の振子の角速度'),('u',KN,F(20),'新しい制御器の力'),('p',[1,0,0,0,0,0],F(9,10),'台車の位置')):
  v=[F(t) for t in v];o+=[f'/-- {ds}は、新しい範囲の中で {b} を超えない -/',f'theorem bound_{nm} {{p a b v α β : ℝ}} (h : V p a b v α β < {N}) : |{lin(v,X)}| < {q(b)} := by',f'  have h1 : 0 ≤ {sq([[P[i][j]-N*v[i]*v[j]/b**2 for j in range(6)] for i in range(6)],X)} := by positivity',f'  have h2 : ({lin(v,X)}) ^ 2 < {q(b)} ^ 2 := by','    unfold V at h',f'    linear_combination {q(b*b/N)} * h + {q(b*b/N)} * h1','  exact abs_lt_of_sq_lt_sq h2 (by norm_num)','']
o+=['theorem V_nonneg (p a b v α β : ℝ) : 0 ≤ V p a b v α β := by',f'  have h1 : 0 ≤ {sq(P,X)} := by positivity','  unfold V','  linear_combination h1','']
mn=F(1,10);o+=['theorem V_lower (p a b v α β : ℝ) :','    1 / 10 * (p ^ 2 + a ^ 2 + b ^ 2 + v ^ 2 + α ^ 2 + β ^ 2) ≤ V p a b v α β := by',f'  have h1 : 0 ≤ {sq([[P[i][j]-(mn if i==j else 0) for j in range(6)] for i in range(6)],X)} := by positivity','  unfold V','  linear_combination h1','']
r,O1=core('core','V',P,G,s,BOXN,PAR,KN,F(1,10),1,'**核心**：抵抗と比が候補のどこにあっても、`V` は減る。`k` は運動方程式の、動く係数');o+=r
Q,G,s=get(d['old']);o+=funcs('Q',Q,'古い制御器で、直立から離れていく度合いを測る 2 次式（正にも負にもなる）')
PO=[[F(v) for v in r] for r in json.load(open('region.json'))['P']];C=d['old']['C']
o+=['/-- `Q` は、第 4 回の範囲を測る `V` で上から押さえられる -/',f'theorem Q_le (p a b v α β : ℝ) : Q p a b v α β ≤ {C} * Pendulum.Region.V p a b v α β := by',f'  have h1 : 0 ≤ {sq([[C*PO[i][j]-Q[i][j] for j in range(6)] for i in range(6)],X)} := by positivity','  unfold Q Pendulum.Region.V','  linear_combination h1','']
r,O2=core('core_old','Q',Q,G,s,BOXO,ONE,KO,F(1,10),-1,'第 4 回の範囲の中では、抵抗が 0.05 のとき、古い制御器で `Q` は増え続ける');o+=r+['end Damper.Data','']
open('../DamperData.lean','w').write('\n'.join(o))
for O in(O1,O2):
  print('---')
  for j,(i,c,h,v,nm) in enumerate(O):print(j,i,nm,c,h,float(h))
print(sum(Q[i][j] for i in(1,2) for j in(1,2)))
