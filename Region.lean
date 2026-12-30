import Jacobian
import Energy
import RegionData
import Mathlib.Analysis.Real.Pi.Bounds

/-! # 受け止める範囲：非線形モデルのまま、「ここに入れば必ず立つ」を数値で示す -/

open Matrix Set Real Filter Topology Control
open scoped Real

namespace Control
variable {n : Type*} [Fintype n]

/-- **リアプノフの直接法（範囲版）**：`V < c` の範囲で `V' ≤ -κV` なら、その範囲から始まった解は
範囲にとどまり、`V` は指数関数的に減る。範囲の大きさ `c` が、そのまま結論に残る -/
theorem lyapunov_region {f : (n → ℝ) → (n → ℝ)} {P : Matrix n n ℝ} {κ c : ℝ} (hκ : 0 ≤ κ)
    (hnn : ∀ y, 0 ≤ quad P y)
    (hdec : ∀ y, quad P y < c → f y ⬝ᵥ (P *ᵥ y) + y ⬝ᵥ (P *ᵥ f y) ≤ -κ * quad P y)
    {x : ℝ → n → ℝ} (hx : IsSolution f x) (h0 : quad P (x 0) < c) :
    ∀ t, 0 ≤ t → quad P (x t) ≤ quad P (x 0) * exp (-κ * t) := by
  have hVc : ContinuousOn (fun t => quad P (x t)) (Ici 0) :=
    (continuous_quad P).comp_continuousOn hx.cont
  have key : ∀ T, 0 ≤ T → (∀ t, 0 ≤ t → t < T → quad P (x t) < c) →
      quad P (x T) * exp (κ * T) ≤ quad P (x 0) := by
    intro T hT hin
    have hanti : AntitoneOn (fun t => quad P (x t) * exp (κ * t)) (Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      · exact (hVc.mono Icc_subset_Ici_self).mul (by fun_prop)
      · intro t ht
        rw [interior_Icc] at ht
        exact (((hasDerivAt_quad P (hx.deriv t ht.1)).mul
          ((hasDerivAt_id t).const_mul κ).exp).differentiableAt).differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h1 := (hasDerivAt_quad P (hx.deriv t ht.1)).mul ((hasDerivAt_id t).const_mul κ).exp
        have h2 := hdec (x t) (hin t ht.1.le ht.2)
        have h3 := exp_pos (κ * t)
        have h4 : deriv (fun t => quad P (x t) * exp (κ * t)) t = _ := h1.deriv
        rw [h4]
        simp only [id, mul_one]
        nlinarith
    have := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
    simpa using this
  have hin : ∀ t, 0 ≤ t → quad P (x t) < c := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hT, hTc⟩ := hcon
    have hclosed : IsClosed (Icc 0 T ∩ (fun t => quad P (x t)) ⁻¹' Ici c) :=
      (hVc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hcomp := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    obtain ⟨s, hs, hleast⟩ := hcomp.exists_isLeast ⟨T, ⟨hT, le_rfl⟩, hTc⟩
    have h1 := key s hs.1.1 fun t ht hts => by
      by_contra hge
      exact absurd (hleast ⟨⟨ht, hts.le.trans hs.1.2⟩, not_lt.mp hge⟩) (not_le.mpr hts)
    have h2 : 1 ≤ exp (κ * s) := one_le_exp (mul_nonneg hκ hs.1.1)
    have h4 : c ≤ quad P (x s) := hs.2
    nlinarith [hnn (x s)]
  intro t ht
  have h1 := key t ht fun s hs _ => hin s hs
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact h1

end Control

namespace Pendulum

/-- 範囲を測る行列（整数）。第 1 回の証明書とは別のもの -/
def PW : Matrix (Fin 6) (Fin 6) ℚ :=
  !![2437, -5824, 16475, 2281, 592, 4151;
     -5824, 203451, -307208, -13991, 1554, -46303;
     16475, -307208, 541914, 30914, 1993, 84573;
     2281, -13991, 30914, 5423, 1596, 8937;
     592, 1554, 1993, 1596, 1524, 126;
     4151, -46303, 84573, 8937, 126, 23982]

/-- 範囲を測る関数。`W x < 1000` が「受け止める範囲」 -/
noncomputable def W (x : Fin 6 → ℝ) : ℝ := quad (toR PW) x

theorem W_eq (x : Fin 6 → ℝ) : W x = Region.V (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp [W, quad, toR, PW, mulVec, dotProduct, Fin.sum_univ_succ, Region.V]
  ring

theorem dW_eq (x z : Fin 6 → ℝ) (h0 : z 0 = x 3) (h1 : z 1 = x 4) (h2 : z 2 = x 5) :
    z ⬝ᵥ (toR PW *ᵥ x) + x ⬝ᵥ (toR PW *ᵥ z) =
      Region.dV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (z 3) (z 4) (z 5) := by
  simp [toR, PW, mulVec, dotProduct, Fin.sum_univ_succ, Region.dV, h0, h1, h2]
  ring

/-- `sin a = σ a`、`σ` は `1 - A²/6` と 1 の間 -/
theorem exists_sinc {a A : ℝ} (h : |a| ≤ A) :
    ∃ σ, sin a = σ * a ∧ |σ - (1 - A ^ 2 / 12)| ≤ A ^ 2 / 12 := by
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨1, by simp, ?_⟩
    rw [abs_of_nonneg (by nlinarith [sq_nonneg A])]; linarith
  have h2 : a ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2
  have ha2 : 0 < a ^ 2 := by positivity
  refine ⟨sin a / a, by field_simp, ?_⟩
  have e : sin a / a = sin a * a / a ^ 2 := by field_simp
  have k : a ^ 2 - a ^ 4 / 6 ≤ sin a * a ∧ sin a * a ≤ a ^ 2 := by
    rcases lt_or_gt_of_ne ha with hn | hp
    · have h3 := sin_ge_sub_cube (neg_pos.mpr hn).le
      have h4 := sin_le (neg_pos.mpr hn).le
      rw [sin_neg] at h3 h4
      constructor <;> nlinarith
    · have h3 := sin_ge_sub_cube hp.le
      have h4 := sin_le hp.le
      constructor <;> nlinarith
  have u1 : sin a / a ≤ 1 := by rw [e, div_le_one ha2]; exact k.2
  have u2 : 1 - A ^ 2 / 6 ≤ sin a / a := by
    rw [e, le_div_iff₀ ha2]
    nlinarith [k.1]
  rw [abs_le]; constructor <;> linarith

/-- `1 - A²/2 ≤ cos a ≤ 1` を、中心と幅で書いたもの -/
theorem cos_near {a A : ℝ} (h : |a| ≤ A) : |cos a - (1 - A ^ 2 / 4)| ≤ A ^ 2 / 4 := by
  have h2 : a ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2
  have := one_sub_sq_div_two_le_cos (x := a)
  have := cos_le_one a
  rw [abs_le]; constructor <;> linarith

/-- 角速度と sin の積の上界 -/
theorem mul_sin_le {w a Ω A : ℝ} (hw : |w| ≤ Ω) (ha : |a| ≤ A) : |w * sin a| ≤ Ω * A := by
  rw [abs_mul]
  exact mul_le_mul hw (abs_sin_le_abs.trans ha) (abs_nonneg _) ((abs_nonneg _).trans hw)

/-- 範囲の中での、角度・角速度・力・台車の上限 -/
theorem region_bounds {x : Fin 6 → ℝ} (h : W x < 1000) :
    |x 1| ≤ 11 / 50 ∧ |x 2| ≤ 3 / 20 ∧ |x 1 - x 2| ≤ 11 / 100 ∧ |x 4| ≤ 17 / 10 ∧ |x 5| ≤ 4 / 5 ∧
      |(toR K *ᵥ x) 0| < 20 ∧ |x 0| < 9 / 10 := by
  rw [W_eq] at h
  have hK : (toR K *ᵥ x) 0 = 10 * x 0 + (-248) * x 1 + 354 * x 2 + 16 * x 3 + (-8) * x 4 + 58 * x 5 := by
    simp [toR, K, mulVec, dotProduct, Fin.sum_univ_succ]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (Region.bound_a h).le
  · simpa using (Region.bound_b h).le
  · have := (Region.bound_d h).le
    rwa [show 1 * x 1 + (-1) * x 2 = x 1 - x 2 by ring] at this
  · simpa using (Region.bound_α h).le
  · simpa using (Region.bound_β h).le
  · rw [hK]; exact Region.bound_u h
  · simpa using Region.bound_p h

/-- **定理 4 の核心**：範囲の中では、非線形モデルのまま `W` が 1 秒あたり 20 % 以上の割合で減る -/
theorem region_decrease {x : Fin 6 → ℝ} (h : W x < 1000) :
    lqrLoop x ⬝ᵥ (toR PW *ᵥ x) + x ⬝ᵥ (toR PW *ᵥ lqrLoop x) ≤ -(1 / 5) * W x := by
  obtain ⟨ha, hb, hd, hα, hβ, -, -⟩ := region_bounds h
  obtain ⟨σa, ea, sa⟩ := exists_sinc ha
  obtain ⟨σb, eb, sb⟩ := exists_sinc hb
  have ca := cos_near ha
  have cb := cos_near hb
  have cd := cos_near hd
  have w1 := (mul_sin_le hα ha).trans (b := _) (c := 187 / 500) (by norm_num)
  have w2 := (mul_sin_le hβ hb).trans (b := _) (c := 3 / 25) (by norm_num)
  have w3 := (mul_sin_le hβ hd).trans (b := _) (c := 11 / 125) (by norm_num)
  have w4 := (mul_sin_le hα hd).trans (b := _) (c := 187 / 1000) (by norm_num)
  have hK : (toR K *ᵥ x) 0 = 10 * x 0 + (-248) * x 1 + 354 * x 2 + 16 * x 3 + (-8) * x 4 + 58 * x 5 := by
    simp [toR, K, mulVec, dotProduct, Fin.sum_univ_succ]; ring
  obtain ⟨e0, e1, e2⟩ := plant_eom x (-(toR K *ᵥ x) 0) (den_pos x).ne'
  rw [dW_eq x (lqrLoop x) rfl rfl rfl, W_eq]
  change Region.dV _ _ _ _ _ _ (plant x (-(toR K *ᵥ x) 0) 3) (plant x (-(toR K *ᵥ x) 0) 4)
    (plant x (-(toR K *ᵥ x) 0) 5) ≤ _
  rw [hK] at e0 e1 e2 ⊢
  norm_num at sa sb ca cb cd
  refine Region.core _ _ _ _ _ _ _ _ _ (cos (x 1) - 9879 / 10000) (cos (x 2) - 1591 / 1600)
    (x 4 * sin (x 1)) (x 5 * sin (x 2)) (cos (x 1) - 9879 / 10000)
    (cos (x 1 - x 2) - 39879 / 40000) (σa - 29879 / 30000) (x 5 * sin (x 1 - x 2))
    (cos (x 2) - 1591 / 1600) (cos (x 1 - x 2) - 39879 / 40000) (σb - 1597 / 1600)
    (x 4 * sin (x 1 - x 2)) ca cb w1 w2 ca cd sa w3 cb cd sb w4 ?_ ?_ ?_
  · linear_combination -e0
  · linear_combination -e1 - 49 / 25 * ea
  · linear_combination -e2 - 49 / 50 * eb

theorem W_nonneg (x : Fin 6 → ℝ) : 0 ≤ W x := by
  rw [W_eq]; exact Region.V_nonneg _ _ _ _ _ _

/-- **定理 4（受け止める範囲）**：`W < 1000` から LQR を始めれば、非線形モデルで、いつまでも
`W` は指数関数的に減り、力は 20 N 未満、台車は中央から 0.9 m 未満にとどまる -/
theorem catch_region {x : ℝ → Fin 6 → ℝ} (hx : IsSolution lqrLoop x) (h0 : W (x 0) < 1000) :
    ∀ t, 0 ≤ t → W (x t) ≤ W (x 0) * exp (-(1 / 5) * t) ∧ |(toR K *ᵥ x t) 0| < 20 ∧
      |x t 0| < 9 / 10 := by
  intro t ht
  have h1 := lyapunov_region (c := 1000) (by norm_num) W_nonneg (fun y hy => region_decrease hy) hx h0 t ht
  have h2 : exp (-(1 / 5) * t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h3 : W (x t) < 1000 := by
    have := W_nonneg (x 0)
    have h1' : W (x t) ≤ W (x 0) * exp (-(1 / 5) * t) := h1
    nlinarith
  exact ⟨h1, (region_bounds h3).2.2.2.2.2.1, (region_bounds h3).2.2.2.2.2.2⟩

/-- 範囲から始めれば、状態は直立（0）に近づく -/
theorem catch_upright {x : ℝ → Fin 6 → ℝ} (hx : IsSolution lqrLoop x) (h0 : W (x 0) < 1000) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨α, hα, hlow⟩ := exists_lower_bound (toR PW) fun y hy => by
    have := Region.V_pos (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (by
      by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hc
      exact hy (by ext i; fin_cases i <;> assumption))
    rw [← W_eq] at this; exact this
  have hexp : Tendsto (fun t : ℝ => W (x 0) * exp (-(1 / 5) * t) / α) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(1 / 5) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa using ((tendsto_exp_atBot.comp h1).const_mul (W (x 0))).div_const α
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun t => ‖x t‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hexp
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [le_div_iff₀ hα, mul_comm]
    exact (hlow _).trans (catch_region hx h0 t ht).1
  simpa using hsq.sqrt

/-- **範囲の大きさ (i)**：2 本が同じ向きに 5° 以内で静止していれば、範囲に入っている -/
theorem same_tilt_mem {θ : ℝ} (h : |θ| ≤ 5 * π / 180) : W ![0, θ, θ, 0, 0, 0] < 1000 := by
  have h1 : |θ| ≤ 0.0873 := h.trans (by linarith [pi_lt_d4])
  have h2 : θ ^ 2 ≤ 0.0873 ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2
  rw [W_eq]; simp [Region.V]; nlinarith

/-- **範囲の大きさ (ii)**：2 本がそれぞれ、どちら向きでも 1.5° 以内で静止していれば、範囲に入っている -/
theorem any_tilt_mem {θ₁ θ₂ : ℝ} (h₁ : |θ₁| ≤ 1.5 * π / 180) (h₂ : |θ₂| ≤ 1.5 * π / 180) :
    W ![0, θ₁, θ₂, 0, 0, 0] < 1000 := by
  have b1 := abs_le.mp (h₁.trans (show 1.5 * π / 180 ≤ (0.0262 : ℝ) by linarith [pi_lt_d4]))
  have b2 := abs_le.mp (h₂.trans (show 1.5 * π / 180 ≤ (0.0262 : ℝ) by linarith [pi_lt_d4]))
  have c1 : θ₁ ^ 2 ≤ 0.0262 ^ 2 := sq_le_sq' (by linarith [b1.1]) b1.2
  have c2 : θ₂ ^ 2 ≤ 0.0262 ^ 2 := sq_le_sq' (by linarith [b2.1]) b2.2
  rw [W_eq]; simp [Region.V]; nlinarith [sq_nonneg (θ₁ + θ₂)]

end Pendulum
