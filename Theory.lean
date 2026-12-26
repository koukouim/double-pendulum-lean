import Lyapunov
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # 線形系の安定性・間接法・LQR・カルマンフィルタ・分離定理 -/

open Matrix Set Filter Topology

namespace Control

section
variable {n : Type*} [Fintype n]

theorem quad_nonneg_of_pos {P : Matrix n n ℝ} (h : ∀ x, x ≠ 0 → 0 < quad P x) (x : n → ℝ) :
    0 ≤ quad P x := by
  by_cases hx : x = 0
  · simp [hx, quad_zero]
  · exact (h x hx).le

/-- 証明書から `V' ≤ -μ‖x‖²` の `μ > 0` を取り出す -/
theorem IsLyapunovCert.exists_decay {A P : Matrix n n ℝ} (h : IsLyapunovCert A P) :
    ∃ μ > 0, ∀ x, quad (Aᵀ * P + P * A) x ≤ -μ * ‖x‖ ^ 2 := by
  obtain ⟨μ, hμ, hb⟩ := exists_lower_bound (-(Aᵀ * P + P * A)) fun x hx => by
    rw [quad_neg_matrix]; linarith [h.neg x hx]
  exact ⟨μ, hμ, fun x => by have := hb x; rw [quad_neg_matrix] at this; linarith⟩

/-- 対称な `P` では `yᵀPx = xᵀPy` -/
theorem dotProduct_mulVec_symm {P : Matrix n n ℝ} (hP : Pᵀ = P) (x y : n → ℝ) :
    y ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]

/-- **リアプノフの間接法**
`f 0 = 0` で、`f` の原点での微分が `A`、`A` に証明書 `P` があれば、
もとの非線形系 `x' = f x` の原点は局所指数安定である。 -/
theorem lyapunov_indirect {f : (n → ℝ) → (n → ℝ)} {A P : Matrix n n ℝ}
    (hf0 : f 0 = 0) (hf : HasFDerivAt f (LinearMap.toContinuousLinearMap A.mulVecLin) 0)
    (h : IsLyapunovCert A P) : LocallyExpStable f := by
  obtain ⟨α, hα, hlow⟩ := exists_lower_bound P h.pos
  obtain ⟨γ, hγ, hup⟩ := exists_bilin_bound P
  obtain ⟨μ, hμ, hdec⟩ := h.exists_decay
  -- 高次の項 `f x - A x` は、原点の近くで `ε‖x‖` 以下
  set ε := μ / (4 * γ) with hε
  have hεpos : 0 < ε := by positivity
  have hsmall : ∀ᶠ x in 𝓝 (0 : n → ℝ), ‖f x - A *ᵥ x‖ ≤ ε * ‖x‖ := by
    have := hf.isLittleO.def hεpos
    simpa [hf0] using this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  have hquad_up : ∀ x, quad P x ≤ γ * ‖x‖ ^ 2 := fun x => by
    have := (le_abs_self _).trans (hup x x)
    unfold quad; nlinarith
  set c := μ / (2 * γ) with hc
  have hcpos : 0 < c := by positivity
  have hVdec : ∀ x, ‖x‖ < δ → f x ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ f x) ≤ -c * quad P x := by
    intro x hx
    have hr := hball (y := x) (by simpa using hx)
    set r := f x - A *ᵥ x with hrdef
    have hfx : f x = A *ᵥ x + r := by simp [hrdef]
    have h1 : f x ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ f x)
        = quad (Aᵀ * P + P * A) x + 2 * (x ⬝ᵥ (P *ᵥ r)) := by
      rw [← quad_deriv_linear, dotProduct_mulVec_symm h.symm, hfx, mulVec_add, dotProduct_add,
        dotProduct_mulVec_symm h.symm x (A *ᵥ x)]
      ring
    have h2 : x ⬝ᵥ (P *ᵥ r) ≤ γ * ‖x‖ * (ε * ‖x‖) :=
      ((le_abs_self _).trans (hup x r)).trans (by gcongr)
    have h3 : 2 * (γ * ‖x‖ * (ε * ‖x‖)) = μ / 2 * ‖x‖ ^ 2 := by rw [hε]; field_simp; ring
    have h4 : c * quad P x ≤ μ / 2 * ‖x‖ ^ 2 := by
      calc c * quad P x ≤ c * (γ * ‖x‖ ^ 2) := by gcongr; exact hquad_up x
        _ = μ / 2 * ‖x‖ ^ 2 := by rw [hc]; field_simp
    have h5 := hdec x
    rw [h1]; nlinarith
  -- `V(x 0) < αδ²` となるように初期値の範囲を選ぶ
  have hρ : 0 < min δ (δ * √(α / γ)) := by positivity
  refine ⟨min δ (δ * √(α / γ)), hρ, √(γ / α), by positivity, c / 2, by positivity, ?_⟩
  intro x hx h0 t ht
  have hV0 : quad P (x 0) < α * δ ^ 2 := by
    have h1 : ‖x 0‖ < δ * √(α / γ) := h0.trans_le (min_le_right _ _)
    have h2 : ‖x 0‖ ^ 2 < (δ * √(α / γ)) ^ 2 := by gcongr
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    calc quad P (x 0) ≤ γ * ‖x 0‖ ^ 2 := hquad_up _
      _ < γ * (δ ^ 2 * (α / γ)) := by gcongr
      _ = α * δ ^ 2 := by field_simp
  have hmain := (lyapunov_direct hα hcpos.le hδ hlow hVdec hx hV0
    t ht).2
  have h6 : ‖x t‖ ^ 2 ≤ (√(γ / α) * Real.exp (-(c / 2) * t) * ‖x 0‖) ^ 2 := by
    have e1 : Real.exp (-(c / 2) * t) ^ 2 = Real.exp (-c * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), e1]
    have h7 : α * ‖x t‖ ^ 2 ≤ γ * ‖x 0‖ ^ 2 * Real.exp (-c * t) :=
      (hlow _).trans (hmain.trans (by gcongr; exact hquad_up _))
    rw [show γ / α * Real.exp (-c * t) * ‖x 0‖ ^ 2
      = (γ * ‖x 0‖ ^ 2 * Real.exp (-c * t)) / α by ring, le_div_iff₀ hα]
    linarith
  exact le_of_sq_le_sq h6 (by positivity)

/-- 線形系では、証明書があれば**どこから始めても**指数安定 -/
theorem linear_stable {A P : Matrix n n ℝ} (h : IsLyapunovCert A P) :
    GloballyExpStable fun x => A *ᵥ x := by
  obtain ⟨α, hα, hlow⟩ := exists_lower_bound P h.pos
  obtain ⟨γ, hγ, hup⟩ := exists_bilin_bound P
  obtain ⟨μ, hμ, hdec⟩ := h.exists_decay
  have hquad_up : ∀ x, quad P x ≤ γ * ‖x‖ ^ 2 := fun x => by
    have := (le_abs_self _).trans (hup x x)
    unfold quad; nlinarith
  refine ⟨√(γ / α), by positivity, μ / γ / 2, by positivity, fun x hx t ht => ?_⟩
  have hVdec : ∀ y : n → ℝ, (A *ᵥ y) ⬝ᵥ (P *ᵥ y) + y ⬝ᵥ (P *ᵥ (A *ᵥ y)) ≤ -(μ / γ) * quad P y := by
    intro y
    rw [quad_deriv_linear]
    have h4 : μ / γ * quad P y ≤ μ * ‖y‖ ^ 2 := by
      calc μ / γ * quad P y ≤ μ / γ * (γ * ‖y‖ ^ 2) := by gcongr; exact hquad_up y
        _ = μ * ‖y‖ ^ 2 := by field_simp
    linarith [hdec y]
  -- 領域の半径は、初期値に合わせていくらでも大きく取れる
  set δ := (√(γ / α) + 1) * (‖x 0‖ + 1) with hδ
  have hs : 0 ≤ √(γ / α) := Real.sqrt_nonneg _
  have hn : 0 ≤ ‖x 0‖ := norm_nonneg _
  have hδpos : 0 < δ := by positivity
  have h0 : ‖x 0‖ < δ := by rw [hδ]; nlinarith
  have hV0 : quad P (x 0) < α * δ ^ 2 := by
    have h1 : √(γ / α) * ‖x 0‖ < δ := by rw [hδ]; nlinarith
    have h2 : (√(γ / α) * ‖x 0‖) ^ 2 < δ ^ 2 := by gcongr
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    calc quad P (x 0) ≤ γ * ‖x 0‖ ^ 2 := hquad_up _
      _ = α * (γ / α * ‖x 0‖ ^ 2) := by field_simp
      _ < α * δ ^ 2 := by gcongr
  have hmain := (lyapunov_direct (f := fun x => A *ᵥ x) hα (by positivity) hδpos hlow
    (fun y _ => hVdec y) hx hV0 t ht).2
  have h6 : ‖x t‖ ^ 2 ≤ (√(γ / α) * Real.exp (-(μ / γ / 2) * t) * ‖x 0‖) ^ 2 := by
    have e1 : Real.exp (-(μ / γ / 2) * t) ^ 2 = Real.exp (-(μ / γ) * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), e1]
    have h7 : α * ‖x t‖ ^ 2 ≤ γ * ‖x 0‖ ^ 2 * Real.exp (-(μ / γ) * t) :=
      (hlow _).trans (hmain.trans (by gcongr; exact hquad_up _))
    rw [show γ / α * Real.exp (-(μ / γ) * t) * ‖x 0‖ ^ 2
      = (γ * ‖x 0‖ ^ 2 * Real.exp (-(μ / γ) * t)) / α by ring, le_div_iff₀ hα]
    linarith
  exact le_of_sq_le_sq h6 (by positivity)

end

/-! ## LQR とカルマンフィルタ：平方完成 -/
section
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- **LQR の平方完成**
`P` がリカッチ方程式を満たし `R K = Bᵀ P` なら、どんな入力 `u` に対しても
`V' + (xᵀQx + uᵀRu) = (u + Kx)ᵀ R (u + Kx)`。 -/
theorem lqr_completion {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R) (hK : R * K = Bᵀ * P)
    (hare : Aᵀ * P + P * A + Q = Kᵀ * R * K) (x : n → ℝ) (u : m → ℝ) :
    ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)))
      + (quad Q x + quad R u) = quad R (u + K *ᵥ x) := by
  have h1 : quad (Aᵀ * P + P * A) x + quad Q x = quad (Kᵀ * R * K) x := by
    rw [← hare, quad_add_matrix (Aᵀ * P + P * A)]
  have h2 : quad (Kᵀ * R * K) x = quad R (K *ᵥ x) := by
    simp only [quad, ← mulVec_mulVec]
    rw [dotProduct_mulVec x Kᵀ, vecMul_transpose]
  have h3 : (B *ᵥ u) ⬝ᵥ (P *ᵥ x) = u ⬝ᵥ (R *ᵥ (K *ᵥ x)) := by
    rw [mulVec_mulVec, hK, ← mulVec_mulVec, dotProduct_mulVec u Bᵀ, vecMul_transpose]
  have h4 : x ⬝ᵥ (P *ᵥ (B *ᵥ u)) = (B *ᵥ u) ⬝ᵥ (P *ᵥ x) := (dotProduct_mulVec_symm hP _ _).symm
  have h5 : (K *ᵥ x) ⬝ᵥ (R *ᵥ u) = u ⬝ᵥ (R *ᵥ (K *ᵥ x)) := dotProduct_mulVec_symm hR _ _
  have h6 := quad_deriv_linear A P x
  simp only [add_dotProduct, mulVec_add, dotProduct_add]
  have h7 : quad R (u + K *ᵥ x) = quad R u + u ⬝ᵥ (R *ᵥ (K *ᵥ x)) + (K *ᵥ x) ⬝ᵥ (R *ᵥ u)
      + quad R (K *ᵥ x) := by
    simp only [quad, add_dotProduct, mulVec_add, dotProduct_add]; ring
  rw [h7, h5, h4, h3]
  linarith

/-- **LQR の最適性**：`J` を「時刻 `t` までに支払ったコスト」とする。
どんな入力 `u` でも `V(x 0) ≤ J T + V(x T)`。 -/
theorem lqr_optimal {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R) (hRpos : ∀ v, 0 ≤ quad R v)
    (hK : R * K = Bᵀ * P) (hare : Aᵀ * P + P * A + Q = Kᵀ * R * K)
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {J : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    (hJ : ∀ t, HasDerivAt J (quad Q (x t) + quad R (u t)) t) (hJ0 : J 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) : quad P (x 0) ≤ J T + quad P (x T) := by
  have hd : ∀ t, HasDerivAt (fun s => quad P (x s) + J s) (quad R (u t + K *ᵥ x t)) t := fun t => by
    have := (hasDerivAt_quad P (hx t)).add (hJ t)
    rwa [lqr_completion hP hR hK hare] at this
  have hmono : Monotone fun s => quad P (x s) + J s :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv]; exact hRpos _
  have := hmono hT
  simp only [hJ0, add_zero] at this
  linarith

/-- `u = -Kx` なら等号が成り立つ：下限がちょうど達成される -/
theorem lqr_optimal_eq {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (hK : R * K = Bᵀ * P) (hare : Aᵀ * P + P * A + Q = Kᵀ * R * K)
    {x : ℝ → n → ℝ} {J : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t + B *ᵥ (-(K *ᵥ x t))) t)
    (hJ : ∀ t, HasDerivAt J (quad Q (x t) + quad R (-(K *ᵥ x t))) t) (hJ0 : J 0 = 0)
    (T : ℝ) : quad P (x 0) = J T + quad P (x T) := by
  have hd : ∀ t, HasDerivAt (fun s => quad P (x s) + J s) 0 t := fun t => by
    have := (hasDerivAt_quad P (hx t)).add (hJ t)
    rwa [lqr_completion hP hR hK hare, neg_add_cancel, quad_zero] at this
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 0 T
  simp only [hJ0, add_zero] at this
  linarith

/-- 推定誤差の共分散 `S` の時間微分（リカッチ微分方程式の右辺） -/
def errCov (A S W : Matrix n n ℝ) (C : Matrix p n ℝ) (V : Matrix p p ℝ) (L : Matrix n p ℝ) :
    Matrix n n ℝ :=
  (A - L * C) * S + S * (A - L * C)ᵀ + W + L * V * Lᵀ

/-- **カルマンゲインの平方完成**：`L⋆ V = S Cᵀ` なら、どんなゲイン `L` でも
共分散の増え方は `L⋆` のときより `(L - L⋆) V (L - L⋆)ᵀ` だけ大きい。 -/
theorem kalman_completion {A S W : Matrix n n ℝ} {C : Matrix p n ℝ} {V : Matrix p p ℝ}
    {Ls : Matrix n p ℝ} (hS : Sᵀ = S) (hV : Vᵀ = V) (hL : Ls * V = S * Cᵀ) (L : Matrix n p ℝ) :
    errCov A S W C V L = errCov A S W C V Ls + (L - Ls) * V * (L - Ls)ᵀ := by
  have hL' : V * Lsᵀ = C * S := by
    have := congrArg transpose hL
    simpa [transpose_mul, hS, hV] using this
  have h1 : ∀ M : Matrix p n ℝ, S * (Cᵀ * M) = Ls * (V * M) := fun M => by
    rw [← Matrix.mul_assoc, ← hL, Matrix.mul_assoc]
  simp only [errCov, transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, h1, ← hL']
  abel
end

end Control
