import Linear

/-! # 安全性：台車は決められた範囲から出ない -/

open Matrix Control Set

namespace Control
variable {n : Type*} [Fintype n]

/-- **不変集合**：線形系に証明書 `P` があれば、`V = xᵀPx` は初期値を超えない -/
theorem quad_le_initial {A P : Matrix n n ℝ} (h : IsLyapunovCert A P) {x : ℝ → n → ℝ}
    (hx : IsSolution (fun x => A *ᵥ x) x) {t : ℝ} (ht : 0 ≤ t) :
    quad P (x t) ≤ quad P (x 0) := by
  have hc : ContinuousOn (fun s => quad P (x s)) (Icc 0 t) :=
    (continuous_quad P).comp_continuousOn (hx.cont.mono Icc_subset_Ici_self)
  have hanti : AntitoneOn (fun s => quad P (x s)) (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hc
    · intro s hs
      rw [interior_Icc] at hs
      exact (hasDerivAt_quad P (hx.deriv s hs.1)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hasDerivAt_quad P (hx.deriv s hs.1)).deriv, quad_deriv_linear]
      by_cases h0 : x s = 0
      · simp [h0, quad_zero]
      · exact (h.neg _ h0).le
  exact hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
end Control

namespace Pendulum

/-- `282 · (台車の位置)² ≤ xᵀPx` -/
theorem cart_sq_le (x : Fin 6 → ℝ) : 282 * x 0 ^ 2 ≤ quad (toR P) x := by
  by_cases hx : x = 0
  · simp [hx, quad_zero]
  have h := pos_of_ldl (M := P - single 0 0 282) (U := UQ) (Ui := UQi) (d := DQ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) x hx
  have e : quad (toR (P - single 0 0 282)) x = quad (toR P) x - 282 * x 0 ^ 2 := by
    have e1 : toR (P - single 0 0 282) = toR P - single 0 0 282 := by
      ext i j
      simp only [toR, Matrix.single_apply, Matrix.map_apply, Matrix.sub_apply, map_sub]
      congr 1
      split_ifs <;> simp
    rw [e1, quad, sub_mulVec, dotProduct_sub, quad]
    congr 1
    simp [single_mulVec, dotProduct, Function.update_apply]
    ring
  rw [e] at h
  linarith

/-- **安全性の定理**：台車が原点で静止し、2 本の振子の傾きが 0.035 rad（約 2°）以内なら、
線形化したモデルでは、台車は**未来永劫** ±0.5 m から出ない。 -/
theorem cart_stays_in_half_meter {x : ℝ → Fin 6 → ℝ}
    (hx : IsSolution (fun x => toR (A - B * K) *ᵥ x) x) {θ₁ θ₂ : ℝ}
    (h0 : x 0 = ![0, θ₁, θ₂, 0, 0, 0]) (h1 : |θ₁| ≤ 0.035) (h2 : |θ₂| ≤ 0.035) :
    ∀ t, 0 ≤ t → |x t 0| ≤ 1 / 2 := by
  intro t ht
  have hV := (cart_sq_le (x t)).trans (quad_le_initial lqr_cert hx ht)
  have e : quad (toR P) (x 0) = 4731 * θ₁ ^ 2 - 18164 * (θ₁ * θ₂) + 30000 * θ₂ ^ 2 := by
    rw [h0]
    simp [quad, toR, P, mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [e] at hV
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have b1 : θ₁ ^ 2 ≤ 0.035 ^ 2 := sq_le_sq' a1.1 a1.2
  have b2 : θ₂ ^ 2 ≤ 0.035 ^ 2 := sq_le_sq' a2.1 a2.2
  have b3 : -(θ₁ * θ₂) ≤ 0.035 ^ 2 := by nlinarith [sq_nonneg (θ₁ + θ₂)]
  have : x t 0 ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq this (by norm_num)

end Pendulum
