import Theory

/-! # HJB 方程式の検証定理：答えの候補が最適であることを、微分だけで確かめる -/

open Matrix Set Filter Topology

namespace Control

section Verification
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 状態 `x`、入力 `u`、支払ったコスト `J` の組が、`x' = f x u`、`J' = ℓ x u` に従い、領域 `Ω` に
とどまること。微分は右側だけを求めるので、途中で切り替わる入力も含む -/
structure IsRun (f : E → U → E) (ℓ : E → U → ℝ) (Ω : Set E) (x : ℝ → E) (u : ℝ → U) (J : ℝ → ℝ) :
    Prop where
  mem : ∀ t, 0 ≤ t → x t ∈ Ω
  contx : ContinuousOn x (Ici 0)
  contJ : ContinuousOn J (Ici 0)
  deriv : ∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t) (u t)) (Ici t) t
  cost : ∀ t, 0 ≤ t → HasDerivWithinAt J (ℓ (x t) (u t)) (Ici t) t
  start : J 0 = 0

variable {f : E → U → E} {ℓ : E → U → ℝ} {Ω : Set E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ}
  {x : ℝ → E} {u : ℝ → U} {J : ℝ → ℝ}

private theorem run_deriv (hV : ∀ y ∈ Ω, HasFDerivAt V (V' y) y) (h : IsRun f ℓ Ω x u J)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => V (x s) + J s) (V' (x t) (f (x t) (u t)) + ℓ (x t) (u t)) (Ici t) t :=
  ((hV _ (h.mem t ht)).comp_hasDerivWithinAt t (h.deriv t ht)).add (h.cost t ht)

private theorem run_cont (hV : ∀ y ∈ Ω, HasFDerivAt V (V' y) y) (h : IsRun f ℓ Ω x u J) (T : ℝ) :
    ContinuousOn (fun s => V (x s) + J s) (Icc 0 T) := by
  have h1 : ContinuousOn V Ω := fun y hy => (hV y hy).continuousAt.continuousWithinAt
  exact ((h1.comp h.contx fun t ht => h.mem t ht).add h.contJ).mono Icc_subset_Ici_self

/-- **定理 1 (i)**：どの入力でも `V' + ℓ ≥ 0` なら、`V` は支払うコストの下限になる -/
theorem hjb_lower (hV : ∀ y ∈ Ω, HasFDerivAt V (V' y) y)
    (hjb : ∀ y ∈ Ω, ∀ w, 0 ≤ V' y (f y w) + ℓ y w)
    (h : IsRun f ℓ Ω x u J) {T : ℝ} (hT : 0 ≤ T) : V (x 0) ≤ J T + V (x T) := by
  have key := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := T)
    (f := fun s => -(V (x s) + J s)) (f' := fun t => -(V' (x t) (f (x t) (u t)) + ℓ (x t) (u t)))
    (B := fun _ => -(V (x 0) + J 0)) (B' := fun _ => 0)
    (run_cont hV h T).neg (fun t ht => (run_deriv hV h ht.1).neg) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _)
    (fun t ht => neg_nonpos.mpr (hjb _ (h.mem t ht.1) _)) (right_mem_Icc.mpr hT)
  simp only [h.start] at key
  linarith

/-- **定理 1 (ii)**：`V' + ℓ = 0` となる入力を選び続ければ、下限がちょうど達成される -/
theorem hjb_attained (hV : ∀ y ∈ Ω, HasFDerivAt V (V' y) y)
    (h : IsRun f ℓ Ω x u J) (heq : ∀ t, 0 ≤ t → V' (x t) (f (x t) (u t)) + ℓ (x t) (u t) = 0)
    {T : ℝ} (hT : 0 ≤ T) : V (x 0) = J T + V (x T) := by
  have key := constant_of_has_deriv_right_zero (run_cont hV h T)
    (fun t ht => by have := run_deriv hV h ht.1; rwa [heq t ht.1] at this) T (right_mem_Icc.mpr hT)
  simp only [h.start] at key
  linarith

/-- **定理 1 (iii)**：無限時間の最適性。`V` が 0 に近づく運転の中で、`K` に従うものが最も安い -/
theorem hjb_optimal (hV : ∀ y ∈ Ω, HasFDerivAt V (V' y) y)
    (hjb : ∀ y ∈ Ω, ∀ w, 0 ≤ V' y (f y w) + ℓ y w)
    {x₁ x₂ : ℝ → E} {u₁ u₂ : ℝ → U} {J₁ J₂ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h₁ : IsRun f ℓ Ω x₁ u₁ J₁) (h₂ : IsRun f ℓ Ω x₂ u₂ J₂) (h0 : x₁ 0 = x₂ 0)
    (heq : ∀ t, 0 ≤ t → V' (x₁ t) (f (x₁ t) (u₁ t)) + ℓ (x₁ t) (u₁ t) = 0)
    (hV₁ : Tendsto (fun t => V (x₁ t)) atTop (𝓝 0)) (hV₂ : Tendsto (fun t => V (x₂ t)) atTop (𝓝 0))
    (hc₁ : Tendsto J₁ atTop (𝓝 c₁)) (hc₂ : Tendsto J₂ atTop (𝓝 c₂)) :
    c₁ = V (x₁ 0) ∧ c₁ ≤ c₂ := by
  have e : c₁ = V (x₁ 0) := by
    have h := hc₁.add hV₁
    rw [add_zero] at h
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht using hjb_attained hV h₁ heq ht
  refine ⟨e, ?_⟩
  have h := hc₂.add hV₂
  rw [add_zero] at h
  rw [e, h0]
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using hjb_lower hV hjb h₂ ht

end Verification

/-! ## LQR は特別な場合 -/
section LQR
variable {n m : Type*} [Fintype n] [Fintype m]

/-- 二次形式の微分 -/
noncomputable def quadDeriv (P : Matrix n n ℝ) (y : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v ⬝ᵥ (P *ᵥ y) + y ⬝ᵥ (P *ᵥ v)
      map_add' := fun v w => by simp only [add_dotProduct, mulVec_add, dotProduct_add]; ring
      map_smul' := fun r v => by
        simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }

theorem quadDeriv_apply (P : Matrix n n ℝ) (y v : n → ℝ) :
    quadDeriv P y v = v ⬝ᵥ (P *ᵥ y) + y ⬝ᵥ (P *ᵥ v) := rfl

theorem hasFDerivAt_quad (P : Matrix n n ℝ) (y : n → ℝ) : HasFDerivAt (quad P) (quadDeriv P y) y := by
  have hi : ∀ i, HasFDerivAt (fun z : n → ℝ => z i) (ContinuousLinearMap.proj (R := ℝ) i) y :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) i).hasFDerivAt
  have hP : ∀ i, HasFDerivAt (fun z : n → ℝ => (P *ᵥ z) i)
      (∑ j, P i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) j) y := fun i => by
    simp only [mulVec, dotProduct]
    exact HasFDerivAt.fun_sum fun j _ => (hi j).const_mul _
  have h : HasFDerivAt (fun z : n → ℝ => ∑ i, z i * (P *ᵥ z) i) _ y :=
    HasFDerivAt.fun_sum fun i _ => (hi i).fun_mul (hP i)
  refine h.congr_fderiv ?_
  ext v
  rw [quadDeriv_apply]
  simp [dotProduct, mulVec, Finset.sum_add_distrib, mul_comm, add_comm]

/-- **定理 2**：リカッチ方程式の解 `P` から作った `V = xᵀPx` は、線形モデルの HJB 方程式を満たす。
左辺は `(u + Kx)ᵀR(u + Kx)` に等しく、0 以上で、`u = -Kx` のとき 0 になる -/
theorem lqr_hjb {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hP : Pᵀ = P) (hR : Rᵀ = R) (hRpos : ∀ v, 0 ≤ quad R v) (hK : R * K = Bᵀ * P)
    (hare : Aᵀ * P + P * A + Q = Kᵀ * R * K) (y : n → ℝ) :
    (∀ w, 0 ≤ quadDeriv P y (A *ᵥ y + B *ᵥ w) + (quad Q y + quad R w)) ∧
      quadDeriv P y (A *ᵥ y + B *ᵥ (-(K *ᵥ y))) + (quad Q y + quad R (-(K *ᵥ y))) = 0 := by
  refine ⟨fun w => ?_, ?_⟩
  · rw [quadDeriv_apply, lqr_completion hP hR hK hare]; exact hRpos _
  · rw [quadDeriv_apply, lqr_completion hP hR hK hare, neg_add_cancel, quad_zero]

end LQR
end Control
