import Nonlinear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # 線形化の正しさと、非線形の二重倒立振子の局所安定性 -/

open Matrix Control Real

theorem HasFDerivAt.fun_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {f' : E →L[ℝ] ℝ} {x : E} (h : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => f y ^ 2) ((2 * f x) • f') x := by
  have e : (fun y => f y ^ 2) = fun y => f y * f y := by ext y; ring
  rw [e]
  refine (h.fun_mul h).congr_fderiv ?_
  ext v; simp; ring

namespace Pendulum

/-- 線形化した右辺 `(x, u) ↦ A x + B u` -/
noncomputable def lin : (Fin 6 → ℝ) × ℝ →L[ℝ] (Fin 6 → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((toR A).mulVecLin ∘ₗ LinearMap.fst ℝ _ _ +
      LinearMap.toSpanSingleton ℝ (Fin 6 → ℝ) (fun i => toR B i 0) ∘ₗ LinearMap.snd ℝ _ _)

theorem lin_apply (v : Fin 6 → ℝ) (w : ℝ) (i : Fin 6) :
    lin (v, w) i = (toR A *ᵥ v) i + w * toR B i 0 := by
  simp [lin]

/-- **線形化の検証**：`plant` の原点での微分は、データの `A`, `B` に一致する -/
theorem plant_hasFDerivAt : HasFDerivAt (fun q : (Fin 6 → ℝ) × ℝ => plant q.1 q.2) lin 0 := by
  have hc : ∀ i : Fin 6, HasFDerivAt (fun q : (Fin 6 → ℝ) × ℝ => q.1 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) ℝ)) 0 := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) ℝ)).hasFDerivAt
  have hu : HasFDerivAt (fun q : (Fin 6 → ℝ) × ℝ => q.2)
      (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) ℝ) 0 :=
    (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) ℝ).hasFDerivAt
  have hd := (hc 1).fun_sub (hc 2)
  have hca := (hc 1).cos
  have hcb := (hc 2).cos
  have hcd := hd.cos
  have hsa := (hc 1).sin
  have hsb := (hc 2).sin
  have hsd := hd.sin
  have hwa := hc 4
  have hwb := hc 5
  have hden : den 0 = 50 := by simp [den]; norm_num
  have hD : HasFDerivAt (fun q : (Fin 6 → ℝ) × ℝ => den q.1) _ 0 :=
      (((((((hca.fun_sq).const_mul (4 : ℝ)).fun_sub (((hca.const_mul (4 : ℝ)).fun_mul
        hcb).fun_mul hcd)).fun_add ((hcb.fun_sq).const_mul (2 : ℝ))).fun_add
        ((hcd.fun_sq).const_mul (7 : ℝ))).fun_sub (hasFDerivAt_const (14 : ℝ) (0 : (Fin 6 →
        ℝ) × ℝ))).const_mul (-10 : ℝ))
  have h0 : HasFDerivAt (fun q : (Fin 6 → ℝ) × ℝ => num₀ q.1 q.2) _ 0 :=
      (((((((((((((((hca.const_mul (196 : ℝ)).fun_mul hcd).fun_mul hsb).fun_add ((((hca.const_mul
        (10 : ℝ)).fun_mul hcd).fun_mul hsd).fun_mul (hwa.fun_sq))).fun_sub ((hca.const_mul
        (392 : ℝ)).fun_mul hsa)).fun_add (((hca.const_mul (10 : ℝ)).fun_mul hsd).fun_mul
        (hwb.fun_sq))).fun_add (((hcb.const_mul (196 : ℝ)).fun_mul hcd).fun_mul hsa)).fun_sub
        ((((hcb.const_mul (5 : ℝ)).fun_mul hcd).fun_mul hsd).fun_mul (hwb.fun_sq))).fun_sub
        ((hcb.const_mul (196 : ℝ)).fun_mul hsb)).fun_sub (((hcb.const_mul (10 :
          ℝ)).fun_mul hsd).fun_mul (hwa.fun_sq))).fun_sub ((((hcd.fun_sq).const_mul (10 :
          ℝ)).fun_mul hsa).fun_mul (hwa.fun_sq))).fun_sub ((((hcd.fun_sq).const_mul (5 :
          ℝ)).fun_mul hsb).fun_mul (hwb.fun_sq))).fun_add ((hsa.const_mul (20 :
          ℝ)).fun_mul (hwa.fun_sq))).fun_add ((hsb.const_mul (10 : ℝ)).fun_mul
          (hwb.fun_sq))).fun_add (hu.fun_mul
        ((hasFDerivAt_const (100 : ℝ) (0 : (Fin 6 → ℝ) × ℝ)).fun_sub
          ((hcd.fun_sq).const_mul (50 : ℝ)))))
  have h1 : HasFDerivAt (fun q : (Fin 6 → ℝ) × ℝ => num₁ q.1 q.2) _ 0 :=
      (((((((((((((((hca.const_mul (392 : ℝ)).fun_mul hcb).fun_mul hsb).fun_add ((((hca.const_mul
        (20 : ℝ)).fun_mul hcb).fun_mul hsd).fun_mul (hwa.fun_sq))).fun_sub (((hca.const_mul
        (40 : ℝ)).fun_mul hsa).fun_mul (hwa.fun_sq))).fun_sub (((hca.const_mul (20 :
          ℝ)).fun_mul hsb).fun_mul (hwb.fun_sq))).fun_sub (((hcb.fun_sq).const_mul (392 :
          ℝ)).fun_mul hsa)).fun_add ((((hcb.fun_sq).const_mul (10 : ℝ)).fun_mul
          hsd).fun_mul
        (hwb.fun_sq))).fun_add ((((hcb.const_mul (20 : ℝ)).fun_mul hcd).fun_mul hsa).fun_mul
        (hwa.fun_sq))).fun_add ((((hcb.const_mul (10 : ℝ)).fun_mul hcd).fun_mul hsb).fun_mul
        (hwb.fun_sq))).fun_sub ((hcd.const_mul (1372 : ℝ)).fun_mul hsb)).fun_sub
        (((hcd.const_mul (70 : ℝ)).fun_mul hsd).fun_mul (hwa.fun_sq))).fun_add (hsa.const_mul
        (2744 : ℝ))).fun_sub ((hsd.const_mul (70 : ℝ)).fun_mul (hwb.fun_sq))).fun_add
        (hu.fun_mul ((hca.const_mul (-200 : ℝ)).fun_add ((hcb.const_mul (100 : ℝ)).fun_mul
        hcd))))
  have h2 : HasFDerivAt (fun q : (Fin 6 → ℝ) × ℝ => num₂ q.1 q.2) _ 0 :=
      (((((((((((((((hca.fun_sq).const_mul (-784 : ℝ)).fun_mul hsb).fun_sub
        ((((hca.fun_sq).const_mul (40 : ℝ)).fun_mul hsd).fun_mul (hwa.fun_sq))).fun_add
        (((hca.const_mul (784
        : ℝ)).fun_mul hcb).fun_mul hsa)).fun_sub ((((hca.const_mul (20 : ℝ)).fun_mul
          hcb).fun_mul hsd).fun_mul (hwb.fun_sq))).fun_add ((((hca.const_mul (40 :
          ℝ)).fun_mul hcd).fun_mul hsa).fun_mul (hwa.fun_sq))).fun_add ((((hca.const_mul
          (20 : ℝ)).fun_mul hcd).fun_mul hsb).fun_mul (hwb.fun_sq))).fun_sub
          (((hcb.const_mul (40 : ℝ)).fun_mul hsa).fun_mul (hwa.fun_sq))).fun_sub
          (((hcb.const_mul (20 : ℝ)).fun_mul hsb).fun_mul
        (hwb.fun_sq))).fun_sub ((hcd.const_mul (2744 : ℝ)).fun_mul hsa)).fun_add
        (((hcd.const_mul (70 : ℝ)).fun_mul hsd).fun_mul (hwb.fun_sq))).fun_add (hsb.const_mul
        (2744 : ℝ))).fun_add ((hsd.const_mul (140 : ℝ)).fun_mul (hwa.fun_sq))).fun_add
        (hu.fun_mul (((hca.const_mul (200 : ℝ)).fun_mul hcd).fun_sub (hcb.const_mul (200 : ℝ)))))
  have hI := (hasDerivAt_inv (x := den (0 : (Fin 6 → ℝ) × ℝ).1)
    (by simp [hden])).comp_hasFDerivAt (0 : (Fin 6 → ℝ) × ℝ) hD
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · exact (hc 3).congr_fderiv (by ext v <;> simp [lin_apply, A, B, mulVec, dotProduct, Fin.sum_univ_succ])
  · exact (hc 4).congr_fderiv (by ext v <;> simp [lin_apply, A, B, mulVec, dotProduct, Fin.sum_univ_succ])
  · exact (hc 5).congr_fderiv (by ext v <;> simp [lin_apply, A, B, mulVec, dotProduct, Fin.sum_univ_succ])
  · refine (h0.fun_mul hI).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨v, w⟩ => ?_
    simp [lin_apply, A, B, mulVec, dotProduct, Fin.sum_univ_succ, hden, num₀]
    ring
  · refine (h1.fun_mul hI).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨v, w⟩ => ?_
    simp [lin_apply, A, B, mulVec, dotProduct, Fin.sum_univ_succ, hden, num₁]
    ring
  · refine (h2.fun_mul hI).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨v, w⟩ => ?_
    simp [lin_apply, A, B, mulVec, dotProduct, Fin.sum_univ_succ, hden, num₂]
    ring

theorem plant_zero : plant 0 0 = 0 := by
  ext i; fin_cases i <;> simp [plant, num₀, num₁, num₂]

/-- LQR をかけた、線形化していない閉ループ -/
noncomputable def lqrLoop (x : Fin 6 → ℝ) : Fin 6 → ℝ := plant x (-(toR K *ᵥ x) 0)

/-- **非線形の二重倒立振子の直立点は、丸めた LQR ゲインで局所指数安定** -/
theorem lqr_nonlinear_stable : LocallyExpStable lqrLoop := by
  refine lyapunov_indirect (A := toR (A - B * K)) ?_ ?_ lqr_cert
  · simp [lqrLoop, plant_zero]
  · let g : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) × ℝ :=
      (ContinuousLinearMap.id ℝ _).prod
        (-((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
          (LinearMap.toContinuousLinearMap (toR K).mulVecLin)))
    have hg : g 0 = 0 := map_zero g
    have hp : HasFDerivAt (fun q : (Fin 6 → ℝ) × ℝ => plant q.1 q.2) lin (g 0) := by
      rw [hg]; exact plant_hasFDerivAt
    refine (hp.comp (0 : Fin 6 → ℝ) g.hasFDerivAt).congr_fderiv ?_
    ext v i
    have : (toR (A - B * K) *ᵥ v) i = (toR A *ᵥ v) i - (toR K *ᵥ v) 0 * toR B i 0 := by
      rw [toR_sub_mul, sub_mulVec, ← mulVec_mulVec, Pi.sub_apply]
      congr 1
      rw [mulVec, dotProduct, Fin.sum_univ_one, mul_comm]
    simp only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, this]
    change lin (g v) i = _
    rw [show g v = (v, -(toR K *ᵥ v) 0) from rfl, lin_apply]
    ring

/-- 非線形モデルでも、始まりが直立に十分近ければ、すべての状態は指定した幅 `r` から出ない。
ただし「十分近い」の具体的な数値 `δ` は、この定理からは分からない。 -/
theorem lqr_nonlinear_stays_near {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x, IsSolution lqrLoop x → ‖x 0‖ < δ → ∀ t, 0 ≤ t → ∀ i, |x t i| ≤ r := by
  obtain ⟨δ, hδ, C, hC, c, hc, h⟩ := lqr_nonlinear_stable
  refine ⟨min δ (r / C), lt_min hδ (div_pos hr hC), fun x hx h0 t ht i => ?_⟩
  have h1 := h x hx (h0.trans_le (min_le_left _ _)) t ht
  have h2 : C * ‖x 0‖ ≤ r := by
    have := h0.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC, mul_comm] at this
  have h3 : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc |x t i| ≤ ‖x t‖ := norm_le_pi_norm (x t) i
    _ ≤ C * Real.exp (-c * t) * ‖x 0‖ := h1
    _ ≤ C * 1 * ‖x 0‖ := by gcongr
    _ ≤ r := by linarith

/-- 非線形のプラントに、線形のオブザーバをつないだ閉ループ。状態は `(x, x̂)` -/
noncomputable def lqgLoop (z : Fin 6 ⊕ Fin 6 → ℝ) : Fin 6 ⊕ Fin 6 → ℝ :=
  let x := z ∘ Sum.inl
  let xh := z ∘ Sum.inr
  Sum.elim (plant x (-(toR K *ᵥ xh) 0))
    ((toR L * toR C) *ᵥ x + (toR A - toR B * toR K - toR L * toR C) *ᵥ xh)

/-- **角度と位置しか測れなくても、非線形の二重倒立振子は局所指数安定** -/
theorem lqg_nonlinear_stable : LocallyExpStable lqgLoop := by
  obtain ⟨_, hcert⟩ := separation_lyapunov (toR_sub_mul A B K ▸ lqr_cert)
    (toR_sub_mul A L C ▸ observer_cert)
  refine lyapunov_indirect ?_ ?_ hcert
  · ext i
    have e1 : (0 : Fin 6 ⊕ Fin 6 → ℝ) ∘ Sum.inl = 0 := rfl
    have e2 : (0 : Fin 6 ⊕ Fin 6 → ℝ) ∘ Sum.inr = 0 := rfl
    cases i <;> simp [lqgLoop, e1, e2, plant_zero]
  · let g : (Fin 6 ⊕ Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) × ℝ :=
      LinearMap.toContinuousLinearMap
        ((LinearMap.funLeft ℝ ℝ Sum.inl).prod
          (-((LinearMap.proj 0) ∘ₗ (toR K).mulVecLin ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inr)))
    have hg : g 0 = 0 := map_zero g
    have hp : HasFDerivAt (fun q : (Fin 6 → ℝ) × ℝ => plant q.1 q.2) lin (g 0) := by
      rw [hg]; exact plant_hasFDerivAt
    have hpl := hp.comp (0 : Fin 6 ⊕ Fin 6 → ℝ) g.hasFDerivAt
    let M : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ :=
      observerLoop (toR A) (toR B) (toR C) (toR K) (toR L)
    have hM := (LinearMap.toContinuousLinearMap M.mulVecLin).hasFDerivAt (x := 0)
    rw [hasFDerivAt_pi'] at hpl hM ⊢
    have hsplit : ∀ v : Fin 6 ⊕ Fin 6 → ℝ, v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := fun v => by
      ext i; cases i <;> rfl
    intro i
    rcases i with i | i
    · refine (hpl i).congr_fderiv ?_
      ext v
      change lin (g v) i = (M *ᵥ v) (Sum.inl i)
      rw [show g v = (v ∘ Sum.inl, -(toR K *ᵥ (v ∘ Sum.inr)) 0) from rfl, lin_apply, hsplit v]
      simp only [M, observerLoop, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Pi.add_apply, neg_mulVec, Pi.neg_apply, ← mulVec_mulVec]
      simp [mulVec, dotProduct, mul_comm]
    · refine (hM (Sum.inr i)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
      change _ = (M *ᵥ v) (Sum.inr i)
      rw [hsplit v]
      simp [M, observerLoop, fromBlocks_mulVec, lqgLoop]

end Pendulum
