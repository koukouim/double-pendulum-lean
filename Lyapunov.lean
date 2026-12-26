import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # リアプノフの安定性定理（二次形式版） -/

open Matrix Set Filter Topology

namespace Control

variable {n : Type*} [Fintype n]

/-- 二次形式 `xᵀ P x` -/
def quad (P : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x)

/-- `P` が、線形系 `x' = A x` の安定性の「証明書」であること -/
structure IsLyapunovCert (A P : Matrix n n ℝ) : Prop where
  symm : Pᵀ = P
  pos : ∀ x, x ≠ 0 → 0 < quad P x
  neg : ∀ x, x ≠ 0 → quad (Aᵀ * P + P * A) x < 0

/-- `x' = f x` の `t ≥ 0` における解 -/
structure IsSolution (f : (n → ℝ) → (n → ℝ)) (x : ℝ → n → ℝ) : Prop where
  cont : ContinuousOn x (Ici 0)
  deriv : ∀ t, 0 < t → HasDerivAt x (f (x t)) t

/-- 原点が局所指数安定であること -/
def LocallyExpStable (f : (n → ℝ) → (n → ℝ)) : Prop :=
  ∃ δ > 0, ∃ C > 0, ∃ c > 0, ∀ x, IsSolution f x → ‖x 0‖ < δ →
    ∀ t, 0 ≤ t → ‖x t‖ ≤ C * Real.exp (-c * t) * ‖x 0‖

/-- 原点が大域指数安定であること -/
def GloballyExpStable (f : (n → ℝ) → (n → ℝ)) : Prop :=
  ∃ C > 0, ∃ c > 0, ∀ x, IsSolution f x →
    ∀ t, 0 ≤ t → ‖x t‖ ≤ C * Real.exp (-c * t) * ‖x 0‖

theorem quad_smul (P : Matrix n n ℝ) (r : ℝ) (x : n → ℝ) :
    quad P (r • x) = r ^ 2 * quad P x := by
  simp only [quad, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

theorem quad_zero (P : Matrix n n ℝ) : quad P 0 = 0 := by simp [quad]

theorem quad_neg_matrix (P : Matrix n n ℝ) (x : n → ℝ) : quad (-P) x = -quad P x := by
  simp [quad, neg_mulVec]

theorem quad_add_matrix (P Q : Matrix n n ℝ) (x : n → ℝ) :
    quad (P + Q) x = quad P x + quad Q x := by
  simp [quad, add_mulVec]

theorem continuous_quad (P : Matrix n n ℝ) : Continuous (quad P) := by
  unfold quad dotProduct mulVec dotProduct
  fun_prop

/-- 双線形形式の上界 -/
theorem exists_bilin_bound (P : Matrix n n ℝ) :
    ∃ γ > 0, ∀ x y : n → ℝ, |x ⬝ᵥ (P *ᵥ y)| ≤ γ * ‖x‖ * ‖y‖ := by
  refine ⟨(∑ i, ∑ j, |P i j|) + 1, by positivity, fun x y => ?_⟩
  have h1 : |x ⬝ᵥ (P *ᵥ y)| ≤ ∑ i, ∑ j, |P i j| * (‖x‖ * ‖y‖) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hx : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    have hy : |y j| ≤ ‖y‖ := norm_le_pi_norm y j
    rw [abs_mul, abs_mul]
    calc |x i| * (|P i j| * |y j|) = |P i j| * (|x i| * |y j|) := by ring
      _ ≤ |P i j| * (‖x‖ * ‖y‖) := by gcongr
  have h2 : ∑ i, ∑ j, |P i j| * (‖x‖ * ‖y‖) = (∑ i, ∑ j, |P i j|) * (‖x‖ * ‖y‖) := by
    simp only [Finset.sum_mul]
  have h3 : 0 ≤ ‖x‖ * ‖y‖ := by positivity
  rw [h2] at h1
  nlinarith

/-- 正定値なら `α‖x‖² ≤ xᵀPx` となる `α > 0` がある（単位球面のコンパクト性） -/
theorem exists_lower_bound (P : Matrix n n ℝ) (h : ∀ x, x ≠ 0 → 0 < quad P x) :
    ∃ α > 0, ∀ x, α * ‖x‖ ^ 2 ≤ quad P x := by
  have hc : IsCompact (Metric.sphere (0 : n → ℝ) 1) := isCompact_sphere _ _
  rcases (Metric.sphere (0 : n → ℝ) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, quad_zero]
    · exfalso
      have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : n → ℝ) 1 := by
        simp [norm_smul, hx']
      simp [he] at this
  · obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn hne (continuous_quad P).continuousOn
    have hy1 : ‖y‖ = 1 := by simpa using hy
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
    refine ⟨quad P y, h y hy0, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, quad_zero]
    · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : n → ℝ) 1 := by simp [norm_smul, hx']
      have h1 : quad P y ≤ quad P (‖x‖⁻¹ • x) := hmin hmem
      rw [quad_smul] at h1
      have h2 : 0 < ‖x‖ ^ 2 := by positivity
      calc quad P y * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * quad P x) * ‖x‖ ^ 2 := by gcongr
        _ = quad P x := by field_simp

/-- 解に沿った二次形式の微分 -/
theorem hasDerivAt_quad (P : Matrix n n ℝ) {x : ℝ → n → ℝ} {x' : n → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => quad P (x s)) (x' ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ x')) t := by
  have hi : ∀ i, HasDerivAt (fun s => x s i) (x' i) t := hasDerivAt_pi.mp hx
  have hP : ∀ i, HasDerivAt (fun s => (P *ᵥ x s) i) ((P *ᵥ x') i) t := fun i => by
    simp only [mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (hi j).const_mul _
  have : HasDerivAt (fun s => ∑ i, x s i * (P *ᵥ x s) i)
      (∑ i, (x' i * (P *ᵥ x t) i + x t i * (P *ᵥ x') i)) t :=
    HasDerivAt.fun_sum fun i _ => (hi i).mul (hP i)
  simpa [quad, dotProduct, Finset.sum_add_distrib] using this

/-- 線形系では、微分は `xᵀ(AᵀP + PA)x` になる -/
theorem quad_deriv_linear (A P : Matrix n n ℝ) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (A *ᵥ x)) = quad (Aᵀ * P + P * A) x := by
  simp only [quad, add_mulVec, dotProduct_add, ← mulVec_mulVec]
  congr 1
  rw [dotProduct_mulVec x Aᵀ, vecMul_transpose]

/-- **リアプノフの直接法（局所版）**
`‖x‖ < δ` で `V' ≤ -c V` なら、十分小さい初期値から出た解はその領域にとどまり、
`V` は指数関数的に減る。`dV` は `f` に沿った `V` の微分。 -/
theorem lyapunov_direct {f : (n → ℝ) → (n → ℝ)} {P : Matrix n n ℝ} {α c δ : ℝ}
    (hα : 0 < α) (hc : 0 ≤ c) (hδ : 0 < δ)
    (hlow : ∀ x, α * ‖x‖ ^ 2 ≤ quad P x)
    (hdec : ∀ x, ‖x‖ < δ → f x ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ f x) ≤ -c * quad P x)
    {x : ℝ → n → ℝ} (hx : IsSolution f x) (hV0 : quad P (x 0) < α * δ ^ 2) :
    ∀ t, 0 ≤ t → ‖x t‖ < δ ∧ quad P (x t) ≤ quad P (x 0) * Real.exp (-c * t) := by
  have hVnn : ∀ y, 0 ≤ quad P y := fun y => le_trans (by positivity) (hlow y)
  have hVc : ContinuousOn (fun t => quad P (x t)) (Ici 0) :=
    (continuous_quad P).comp_continuousOn hx.cont
  -- 領域内にいる間は `V · exp(ct)` が単調に減る
  have key : ∀ T, 0 ≤ T → (∀ t, 0 ≤ t → t < T → ‖x t‖ < δ) →
      quad P (x T) * Real.exp (c * T) ≤ quad P (x 0) := by
    intro T hT hin
    have hanti : AntitoneOn (fun t => quad P (x t) * Real.exp (c * t)) (Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      · exact (hVc.mono Icc_subset_Ici_self).mul (by fun_prop)
      · intro t ht
        rw [interior_Icc] at ht
        exact (((hasDerivAt_quad P (hx.deriv t ht.1)).mul
          ((hasDerivAt_id t).const_mul c).exp).differentiableAt).differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h1 := (hasDerivAt_quad P (hx.deriv t ht.1)).mul ((hasDerivAt_id t).const_mul c).exp
        have h2 := hdec (x t) (hin t ht.1.le ht.2)
        have h3 := Real.exp_pos (c * t)
        have h4 : deriv (fun t => quad P (x t) * Real.exp (c * t)) t = _ := h1.deriv
        rw [h4]
        simp only [id, mul_one]
        nlinarith
    have := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
    simpa using this
  -- 領域の外に出る最初の時刻があると矛盾する
  have hin : ∀ t, 0 ≤ t → ‖x t‖ < δ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hT, hTδ⟩ := hcon
    have hclosed : IsClosed (Icc 0 T ∩ (fun t => ‖x t‖) ⁻¹' Ici δ) :=
      (hx.cont.mono Icc_subset_Ici_self).norm.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hcomp := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    obtain ⟨s, hs, hleast⟩ := hcomp.exists_isLeast ⟨T, ⟨hT, le_rfl⟩, hTδ⟩
    have hsin : ∀ t, 0 ≤ t → t < s → ‖x t‖ < δ := by
      intro t ht hts
      by_contra hge
      exact absurd (hleast ⟨⟨ht, hts.le.trans hs.1.2⟩, not_lt.mp hge⟩) (not_le.mpr hts)
    have h1 := key s hs.1.1 hsin
    have h2 : 1 ≤ Real.exp (c * s) := Real.one_le_exp (mul_nonneg hc hs.1.1)
    have h3 := hlow (x s)
    have h4 : δ ≤ ‖x s‖ := hs.2
    have h5 : α * δ ^ 2 ≤ α * ‖x s‖ ^ 2 := by gcongr
    nlinarith [hVnn (x s)]
  intro t ht
  refine ⟨hin t ht, ?_⟩
  have h1 := key t ht fun s hs _ => hin s hs
  have h2 := Real.exp_pos (c * t)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ h2]
  exact h1

end Control
