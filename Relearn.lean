import RelearnRegion

/-! # 失敗から学ぶ：ありえない候補だけを消す。残った候補で、同じ制御則を作り直す -/

open Matrix Set Real Filter Topology Control Pendulum

namespace Damper

/-! ## 3 つの運動量の収支 -/

/-- 台車の方向の運動量。`φ` について 1 次式 -/
noncomputable def momCart (φ : Par) (x : Fin 6 → ℝ) : ℝ :=
  x 3 + φ.μ * (x 3 + cos (x 1) * x 4 / 2) + φ.μ * φ.ν * (cos (x 2) * x 5 / 2)

/-- 下の振子の角運動量 -/
noncomputable def momLower (φ : Par) (x : Fin 6 → ℝ) : ℝ :=
  φ.μ * (cos (x 1) * x 3 / 2 + x 4 / 4) + φ.μ * φ.ν * (cos (x 1 - x 2) * x 5 / 4)

/-- 上の振子の角運動量 -/
noncomputable def momUpper (φ : Par) (x : Fin 6 → ℝ) : ℝ :=
  φ.μ * φ.ν * (cos (x 2) * x 3 / 2 + cos (x 1 - x 2) * x 4 / 4 + x 5 / 4)

/-- 下の振子の収支で、時間について積分する量（`μ` と `μν` に掛かる） -/
noncomputable def intLower (x : Fin 6 → ℝ) : ℝ := 49 / 10 * sin (x 1) - sin (x 1) * x 4 * x 3 / 2
noncomputable def intBoth (x : Fin 6 → ℝ) : ℝ := -(sin (x 1 - x 2) * x 4 * x 5) / 4
/-- 上の振子の収支で、時間について積分する量 -/
noncomputable def intUpper (x : Fin 6 → ℝ) : ℝ :=
  49 / 10 * sin (x 2) - sin (x 2) * x 5 * x 3 / 2 + sin (x 1 - x 2) * x 4 * x 5 / 4

section Balance
variable {φ : Par} {x : ℝ → Fin 6 → ℝ} {z : ℝ → Fin 3 → ℝ} {u U I₁ I₂ I₃ : ℝ → ℝ} {s t : ℝ}

/-- 区間 `[s, t]` の運動の記録。`U` は力の積分、`I₁, I₂, I₃` は上の量の積分。
入力は 20 ミリ秒ごとに値が飛んでもよい（右微分だけを使う） -/
structure Record (φ : Par) (x : ℝ → Fin 6 → ℝ) (z : ℝ → Fin 3 → ℝ) (u U I₁ I₂ I₃ : ℝ → ℝ)
    (s t : ℝ) : Prop where
  cont : ContinuousOn x (Icc s t)
  deriv : ∀ r ∈ Ico s t, HasDerivWithinAt x ![x r 3, x r 4, x r 5, z r 0, z r 1, z r 2] (Ici r) r
  eom : ∀ r ∈ Ico s t, EOM φ (x r) (u r) (z r)
  contU : ContinuousOn U (Icc s t)
  dU : ∀ r ∈ Ico s t, HasDerivWithinAt U (u r) (Ici r) r
  cont₁ : ContinuousOn I₁ (Icc s t)
  d₁ : ∀ r ∈ Ico s t, HasDerivWithinAt I₁ (intLower (x r)) (Ici r) r
  cont₂ : ContinuousOn I₂ (Icc s t)
  d₂ : ∀ r ∈ Ico s t, HasDerivWithinAt I₂ (intBoth (x r)) (Ici r) r
  cont₃ : ContinuousOn I₃ (Icc s t)
  d₃ : ∀ r ∈ Ico s t, HasDerivWithinAt I₃ (intUpper (x r)) (Ici r) r

private theorem coords {x : ℝ → Fin 6 → ℝ} {z : Fin 3 → ℝ} {r : ℝ} {S : Set ℝ}
    (hx : HasDerivWithinAt x ![x r 3, x r 4, x r 5, z 0, z 1, z 2] S r) :
    HasDerivWithinAt (fun q => x q 1) (x r 4) S r ∧ HasDerivWithinAt (fun q => x q 2) (x r 5) S r ∧
      HasDerivWithinAt (fun q => x q 3) (z 0) S r ∧ HasDerivWithinAt (fun q => x q 4) (z 1) S r ∧
      HasDerivWithinAt (fun q => x q 5) (z 2) S r := by
  have hi := hasDerivWithinAt_pi.mp hx
  exact ⟨hi 1, hi 2, hi 3, hi 4, hi 5⟩

/-- **収支 1（台車）**：運動量の変化は、力の積分に等しい -/
theorem balance_cart (h : Record φ x z u U I₁ I₂ I₃ s t) (hst : s ≤ t) :
    momCart φ (x t) - momCart φ (x s) = φ.ρ * (U t - U s) := by
  have hc : ContinuousOn (fun r => momCart φ (x r) - φ.ρ * U r) (Icc s t) := by
    have : Continuous (momCart φ) := by unfold momCart; fun_prop
    exact (this.comp_continuousOn h.cont).sub (h.contU.const_smul φ.ρ)
  have key := constant_of_has_deriv_right_zero hc (fun r hr => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := coords (h.deriv r hr)
    have H := ((h3.fun_add ((h3.fun_add ((h1.cos.fun_mul h4).div_const 2)).const_mul φ.μ)).fun_add
      (((h2.cos.fun_mul h5).div_const 2).const_mul (φ.μ * φ.ν))).fun_sub ((h.dU r hr).const_mul φ.ρ)
    refine H.congr_deriv ?_
    linear_combination (h.eom r hr).cart) t (right_mem_Icc.mpr hst)
  linarith [key]

/-- **収支 2（下の振子）**：抵抗は「角度の変化 × 抵抗」としてだけ現れる -/
theorem balance_lower (h : Record φ x z u U I₁ I₂ I₃ s t) (hst : s ≤ t) :
    momLower φ (x t) - momLower φ (x s) = φ.μ * (I₁ t - I₁ s) + φ.μ * φ.ν * (I₂ t - I₂ s)
      - φ.c₁ * (x t 1 - x s 1) - φ.c₂ * ((x t 1 - x t 2) - (x s 1 - x s 2)) := by
  have hc : ContinuousOn (fun r => momLower φ (x r) - (φ.μ * I₁ r + φ.μ * φ.ν * I₂ r)
      + (φ.c₁ * x r 1 + φ.c₂ * (x r 1 - x r 2))) (Icc s t) := by
    have h1 : Continuous (momLower φ) := by unfold momLower; fun_prop
    have h2 : Continuous (fun y : Fin 6 → ℝ => φ.c₁ * y 1 + φ.c₂ * (y 1 - y 2)) := by fun_prop
    exact ((h1.comp_continuousOn h.cont).sub
      ((h.cont₁.const_smul φ.μ).add (h.cont₂.const_smul (φ.μ * φ.ν)))).add (h2.comp_continuousOn h.cont)
  have key := constant_of_has_deriv_right_zero hc (fun r hr => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := coords (h.deriv r hr)
    have H := ((((((h1.cos.fun_mul h3).div_const 2).fun_add (h4.div_const 4)).const_mul φ.μ).fun_add
      ((((h1.fun_sub h2).cos.fun_mul h5).div_const 4).const_mul (φ.μ * φ.ν))).fun_sub
      (((h.d₁ r hr).const_mul φ.μ).fun_add ((h.d₂ r hr).const_mul (φ.μ * φ.ν)))).fun_add
      ((h1.const_mul φ.c₁).fun_add ((h1.fun_sub h2).const_mul φ.c₂))
    refine H.congr_deriv ?_
    simp only [intLower, intBoth]
    linear_combination (h.eom r hr).lower) t (right_mem_Icc.mpr hst)
  linarith [key]

/-- **収支 3（上の振子）** -/
theorem balance_upper (h : Record φ x z u U I₁ I₂ I₃ s t) (hst : s ≤ t) :
    momUpper φ (x t) - momUpper φ (x s) = φ.μ * φ.ν * (I₃ t - I₃ s)
      + φ.c₂ * ((x t 1 - x t 2) - (x s 1 - x s 2)) := by
  have hc : ContinuousOn (fun r => momUpper φ (x r) - φ.μ * φ.ν * I₃ r - φ.c₂ * (x r 1 - x r 2))
      (Icc s t) := by
    have h1 : Continuous (momUpper φ) := by unfold momUpper; fun_prop
    have h2 : Continuous (fun y : Fin 6 → ℝ => φ.c₂ * (y 1 - y 2)) := by fun_prop
    exact ((h1.comp_continuousOn h.cont).sub (h.cont₃.const_smul (φ.μ * φ.ν))).sub
      (h2.comp_continuousOn h.cont)
  have key := constant_of_has_deriv_right_zero hc (fun r hr => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := coords (h.deriv r hr)
    have H := (((((h2.cos.fun_mul h3).div_const 2).fun_add
      (((h1.fun_sub h2).cos.fun_mul h4).div_const 4)).fun_add (h5.div_const 4)).const_mul
      (φ.μ * φ.ν)).fun_sub ((h.d₃ r hr).const_mul (φ.μ * φ.ν)) |>.fun_sub
      ((h1.fun_sub h2).const_mul φ.c₂)
    refine H.congr_deriv ?_
    simp only [intUpper]
    linear_combination (h.eom r hr).upper) t (right_mem_Icc.mpr hst)
  linarith [key]
end Balance

/-! ## 候補を消す規則 -/

/-- 5 個の値を、収支の式に 1 次で入る形に並べたもの -/
def Par.vec (φ : Par) : Fin 5 → ℝ := ![φ.ρ, φ.μ, φ.μ * φ.ν, φ.c₁, φ.c₂]

/-- 測定から得た 1 本の式。`a₀ + Σ φⱼ aⱼ = 0` の係数が、それぞれ区間に入ることだけがわかる -/
structure Row where
  (lo₀ hi₀ : ℝ)
  (lo hi : Fin 5 → ℝ)

/-- 本当の係数 `a₀, a` が、測定誤差を見込んだ区間に入っていること -/
def Row.Contains (R : Row) (a₀ : ℝ) (a : Fin 5 → ℝ) : Prop :=
  a₀ ∈ Icc R.lo₀ R.hi₀ ∧ ∀ j, a j ∈ Icc (R.lo j) (R.hi j)

/-- 候補を残す条件：区間のどこかの係数で、収支の式が成り立ちうること -/
def Row.Keeps (R : Row) (φ : Par) : Prop :=
  R.lo₀ + ∑ j, φ.vec j * R.lo j ≤ 0 ∧ 0 ≤ R.hi₀ + ∑ j, φ.vec j * R.hi j

/-- **定理 5（本当の値は消えない）**：収支の式が成り立ち、係数が区間に入っているなら、
本当の値はその式で消されない -/
theorem Row.true_kept {R : Row} {φ : Par} {a₀ : ℝ} {a : Fin 5 → ℝ} (hφ : ∀ j, 0 ≤ φ.vec j)
    (hR : R.Contains a₀ a) (h : a₀ + ∑ j, φ.vec j * a j = 0) : R.Keeps φ := by
  have h1 : ∑ j, φ.vec j * R.lo j ≤ ∑ j, φ.vec j * a j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hR.2 j).1 (hφ j)
  have h2 : ∑ j, φ.vec j * a j ≤ ∑ j, φ.vec j * R.hi j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hR.2 j).2 (hφ j)
  exact ⟨by linarith [hR.1.1], by linarith [hR.1.2]⟩

/-- 残っている候補の集合 -/
def Remaining (D : Set Row) : Set Par := {φ | ∀ R ∈ D, R.Keeps φ}

/-- 失敗のデータが増えても、候補は増えない -/
theorem remaining_antitone {D D' : Set Row} (h : D ⊆ D') : Remaining D' ⊆ Remaining D :=
  fun _ hφ R hR => hφ R (h hR)

/-- 3 つの収支は、どれも `a₀ + Σ φⱼ aⱼ = 0` の形をしている -/
theorem balances_linear {φ : Par} {x : ℝ → Fin 6 → ℝ} {z : ℝ → Fin 3 → ℝ} {u U I₁ I₂ I₃ : ℝ → ℝ}
    {s t : ℝ} (h : Record φ x z u U I₁ I₂ I₃ s t) (hst : s ≤ t) :
    let d (f : (Fin 6 → ℝ) → ℝ) := f (x t) - f (x s)
    (d (· 3) + ∑ j, φ.vec j * ![-(U t - U s), d fun y => y 3 + cos (y 1) * y 4 / 2,
        d fun y => cos (y 2) * y 5 / 2, 0, 0] j = 0) ∧
    (0 + ∑ j, φ.vec j * ![0, (d fun y => cos (y 1) * y 3 / 2 + y 4 / 4) - (I₁ t - I₁ s),
        (d fun y => cos (y 1 - y 2) * y 5 / 4) - (I₂ t - I₂ s), d (· 1), d fun y => y 1 - y 2] j = 0) ∧
    (0 + ∑ j, φ.vec j * ![0, 0, (d fun y => cos (y 2) * y 3 / 2 + cos (y 1 - y 2) * y 4 / 4 + y 5 / 4)
        - (I₃ t - I₃ s), 0, -(d fun y => y 1 - y 2)] j = 0) := by
  have b1 := balance_cart h hst
  have b2 := balance_lower h hst
  have b3 := balance_upper h hst
  simp only [momCart, momLower, momUpper] at b1 b2 b3
  refine ⟨?_, ?_, ?_⟩ <;> simp [Par.vec, Fin.sum_univ_succ] <;> linarith

/-! ## 学び直したあとの保証 -/

/-- **定理 7（学び直したあとの保証）**：何回失敗したあとでもよい。
(1) 本当の値 `φ` は、どの式でも消されていない（定理 4 と定理 5）。
(2) 作り直した制御則 `k` は、残った候補のどれが本当でも、新しい検査に通る。
(3) 時刻 `s` に、2 本とも水平より上で `Vn < 6` である。
このとき、同じ制御則のまま、振子は `Vn < 6` の範囲から出ず、直立に近づく -/
theorem safe_relearn {φ : Par} {D : Set Row} {k : (Fin 6 → ℝ) → ℝ} {x : ℝ → Fin 6 → ℝ}
    {z : ℝ → Fin 3 → ℝ} {s : ℝ} (hp : φ.Pos) (htrue : φ ∈ Remaining D)
    (hk : ∀ ψ ∈ Remaining D, NewPasses ψ k)
    (hx : Loop φ k (fun t => x (s + t)) (fun t => z (s + t))) (h0 : x s ∈ above)
    (hV : Vn (x s) < 6) :
    (∀ t, s ≤ t → x t ∈ above ∧ Vn (x t) ≤ Vn (x s) ∧ |x t 0| < 19 / 20) ∧
      Tendsto x atTop (𝓝 0) := by
  have h := new_upright hp (hk φ htrue) hx (by simpa using h0) (by simpa using hV)
  refine ⟨fun t ht => ?_, ?_⟩
  · have := h.1 (t - s) (by linarith)
    simpa using this
  · refine (h.2.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)).congr fun t => ?_
    simp

/-- 残った候補がすべて `Cand` に入っていれば、(2) の条件を満たす制御則が実際にある -/
theorem exists_law {D : Set Row} (h : ∀ ψ ∈ Remaining D, Cand ψ) :
    ∃ k, ∀ ψ ∈ Remaining D, NewPasses ψ k := ⟨wn, fun ψ hψ => passes_wn (h ψ hψ)⟩

end Damper
