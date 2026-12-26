import Theory

/-! # 分離定理・可制御性・可観測性・双対性・PBH 判定 -/

open Matrix Set

namespace Control

section
variable {n : Type*} [Fintype n]

theorem quad_congr [DecidableEq n] (T P : Matrix n n ℝ) (x : n → ℝ) :
    quad (Tᵀ * P * T) x = quad P (T *ᵥ x) := by
  simp only [quad, ← mulVec_mulVec]
  rw [dotProduct_mulVec x Tᵀ, vecMul_transpose]

/-- 座標変換しても証明書は証明書のまま -/
theorem IsLyapunovCert.conj [DecidableEq n] {A P T Ti : Matrix n n ℝ} (h : IsLyapunovCert A P)
    (h1 : T * Ti = 1) (h2 : Ti * T = 1) : IsLyapunovCert (Ti * A * T) (Tᵀ * P * T) := by
  have hne : ∀ x, x ≠ 0 → T *ᵥ x ≠ 0 := fun x hx h0 => hx <| by
    have := congrArg (Ti *ᵥ ·) h0
    simpa [mulVec_mulVec, h2] using this
  refine ⟨by simp [transpose_mul, h.symm, Matrix.mul_assoc], fun x hx => ?_, fun x hx => ?_⟩
  · rw [quad_congr]; exact h.pos _ (hne x hx)
  · have e : (Ti * A * T)ᵀ * (Tᵀ * P * T) + Tᵀ * P * T * (Ti * A * T)
        = Tᵀ * (Aᵀ * P + P * A) * T := by
      have h1' : Tiᵀ * Tᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
      calc _ = Tᵀ * Aᵀ * (Tiᵀ * Tᵀ) * P * T + Tᵀ * P * (T * Ti) * A * T := by
              simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by
              rw [h1, h1']
              simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [e, quad_congr]; exact h.neg _ (hne x hx)

/-- **分離定理（リアプノフ版）の核心**
ブロック上三角の系は、対角の 2 つがそれぞれ証明書を持てば、全体も証明書を持つ。
結合項 `A₁₂` がどんなに大きくてもよい。 -/
theorem cert_fromBlocks {A₁ A₂ A₁₂ P₁ P₂ : Matrix n n ℝ}
    (h₁ : IsLyapunovCert A₁ P₁) (h₂ : IsLyapunovCert A₂ P₂) :
    ∃ γ : ℝ, 0 < γ ∧ IsLyapunovCert (fromBlocks A₁ A₁₂ 0 A₂) (fromBlocks P₁ 0 0 (γ • P₂)) := by
  obtain ⟨μ₁, hμ₁, hd₁⟩ := h₁.exists_decay
  obtain ⟨μ₂, hμ₂, hd₂⟩ := h₂.exists_decay
  obtain ⟨κ, hκ, hb⟩ := exists_bilin_bound (P₁ * A₁₂)
  have hγ : 0 < (κ ^ 2 + 1) / (μ₁ * μ₂) := by positivity
  set γ := (κ ^ 2 + 1) / (μ₁ * μ₂) with hγdef
  have hγμ : γ * μ₁ * μ₂ = κ ^ 2 + 1 := by rw [hγdef]; field_simp
  have hsplit : ∀ x : n ⊕ n → ℝ, x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := fun x => by
    ext i; cases i <;> rfl
  have hne : ∀ x : n ⊕ n → ℝ, x ≠ 0 → x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := fun x hx => by
    by_contra hcon
    push Not at hcon
    exact hx (by rw [hsplit x, hcon.1, hcon.2]; ext i; cases i <;> rfl)
  refine ⟨γ, hγ, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp [fromBlocks_transpose, h₁.symm, h₂.symm]
  · rw [hsplit x]
    set a := x ∘ Sum.inl; set b := x ∘ Sum.inr
    have e : quad (fromBlocks P₁ 0 0 (γ • P₂)) (Sum.elim a b) = quad P₁ a + γ * quad P₂ b := by
      simp [quad, fromBlocks_mulVec, smul_mulVec]
    rw [e]
    have ha := quad_nonneg_of_pos h₁.pos a
    have hb' := quad_nonneg_of_pos h₂.pos b
    rcases hne x hx with h | h
    · have := h₁.pos _ h; positivity
    · have := h₂.pos _ h; positivity
  · rw [← quad_deriv_linear, hsplit x]
    set a := x ∘ Sum.inl; set b := x ∘ Sum.inr
    have e : (fromBlocks A₁ A₁₂ 0 A₂ *ᵥ Sum.elim a b)
          ⬝ᵥ (fromBlocks P₁ 0 0 (γ • P₂) *ᵥ Sum.elim a b)
        + Sum.elim a b ⬝ᵥ (fromBlocks P₁ 0 0 (γ • P₂) *ᵥ
          (fromBlocks A₁ A₁₂ 0 A₂ *ᵥ Sum.elim a b))
        = quad (A₁ᵀ * P₁ + P₁ * A₁) a + 2 * (a ⬝ᵥ ((P₁ * A₁₂) *ᵥ b))
          + γ * quad (A₂ᵀ * P₂ + P₂ * A₂) b := by
      rw [← quad_deriv_linear, ← quad_deriv_linear, ← mulVec_mulVec]
      simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add,
        add_zero, smul_mulVec, sumElim_dotProduct_sumElim, dotProduct_smul, mulVec_add,
        dotProduct_add, add_dotProduct, smul_eq_mul]
      rw [dotProduct_mulVec_symm h₁.symm a (A₁₂ *ᵥ b)]
      ring
    rw [e]
    have k1 := hd₁ a
    have k2 := hd₂ b
    have k3 := (le_abs_self _).trans (hb a b)
    have k4 : γ * quad (A₂ᵀ * P₂ + P₂ * A₂) b ≤ γ * (-μ₂ * ‖b‖ ^ 2) := by gcongr
    have hpos : 0 < ‖a‖ ∨ 0 < ‖b‖ := (hne x hx).imp norm_pos_iff.mpr norm_pos_iff.mpr
    have ha := norm_nonneg a
    have hb' := norm_nonneg b
    -- `μ₁a² - 2κab + γμ₂b² > 0`
    have k5 : 0 < μ₁ * ‖a‖ ^ 2 - 2 * (κ * ‖a‖ * ‖b‖) + γ * μ₂ * ‖b‖ ^ 2 := by
      have e2 : μ₁ * (μ₁ * ‖a‖ ^ 2 - 2 * (κ * ‖a‖ * ‖b‖) + γ * μ₂ * ‖b‖ ^ 2)
          = (μ₁ * ‖a‖ - κ * ‖b‖) ^ 2 + ‖b‖ ^ 2 := by
        linear_combination ‖b‖ ^ 2 * hγμ
      have e3 : 0 < (μ₁ * ‖a‖ - κ * ‖b‖) ^ 2 + ‖b‖ ^ 2 := by
        rcases hb'.eq_or_lt with h0 | h0
        · rcases hpos with h | h
          · rw [← h0]; simp only [mul_zero, sub_zero]; positivity
          · exact absurd h (by rw [← h0]; exact lt_irrefl _)
        · positivity
      rw [← e2] at e3
      exact (mul_pos_iff_of_pos_left hμ₁).mp e3
    nlinarith
end

section
variable {n m p R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [CommRing R]

/-- オブザーバ併用時の閉ループ。状態は `(x, x̂)`、入力は `u = -K x̂` -/
def observerLoop (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (K : Matrix m n R) (L : Matrix n p R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks A (-(B * K)) (L * C) (A - B * K - L * C)

/-- `(x, x̂) ↦ (x, x - x̂)`。2 回かけると元に戻る -/
def errT : Matrix (n ⊕ n) (n ⊕ n) R := fromBlocks 1 0 1 (-1)

theorem errT_mul_errT : (errT : Matrix (n ⊕ n) (n ⊕ n) R) * errT = 1 := by
  simp [errT, fromBlocks_multiply, ← fromBlocks_one]

/-- 推定誤差 `e = x - x̂` の座標では、ブロック上三角になる -/
theorem observerLoop_eq (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (K : Matrix m n R) (L : Matrix n p R) :
    observerLoop A B C K L
      = errT * fromBlocks (A - B * K) (B * K) 0 (A - L * C) * errT := by
  simp only [observerLoop, errT, fromBlocks_multiply]
  congr 1 <;> simp <;> abel

/-- **分離定理（固有値版）**：全体の特性多項式は、
制御器の特性多項式とオブザーバの特性多項式の積になる。 -/
theorem separation_charpoly (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R)
    (K : Matrix m n R) (L : Matrix n p R) :
    (observerLoop A B C K L).charpoly = (A - B * K).charpoly * (A - L * C).charpoly := by
  let U : (Matrix (n ⊕ n) (n ⊕ n) R)ˣ := ⟨errT, errT, errT_mul_errT, errT_mul_errT⟩
  have h : observerLoop A B C K L
      = U.val * fromBlocks (A - B * K) (B * K) 0 (A - L * C) * U⁻¹.val := observerLoop_eq A B C K L
  rw [h, coe_units_inv, charpoly_units_conj, charpoly_fromBlocks_zero₂₁]
end

/-- **分離定理（リアプノフ版）**：制御器とオブザーバを**別々に**設計して、
それぞれに証明書があれば、つないだ全体にも証明書がある。 -/
theorem separation_lyapunov {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {A P S : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {K : Matrix m n ℝ}
    {L : Matrix n p ℝ} (hc : IsLyapunovCert (A - B * K) P) (ho : IsLyapunovCert (A - L * C) S) :
    ∃ W, IsLyapunovCert (observerLoop A B C K L) W := by
  obtain ⟨γ, _, h⟩ := cert_fromBlocks (A₁₂ := B * K) hc ho
  exact ⟨_, observerLoop_eq A B C K L ▸ h.conj errT_mul_errT errT_mul_errT⟩

section
variable {𝕜 : Type*} [Field 𝕜] {k : ℕ}

/-- 可制御性行列 `[b, Ab, A²b, …]` -/
def ctrb (A : Matrix (Fin k) (Fin k) 𝕜) (b : Fin k → 𝕜) : Matrix (Fin k) (Fin k) 𝕜 :=
  of fun i j => ((A ^ (j : ℕ)) *ᵥ b) i

/-- 可観測性行列 `[c; cA; cA²; …]` -/
def obsv (A : Matrix (Fin k) (Fin k) 𝕜) (c : Fin k → 𝕜) : Matrix (Fin k) (Fin k) 𝕜 :=
  of fun i j => (c ᵥ* (A ^ (i : ℕ))) j

/-- **双対性**：`(A, c)` の可観測性行列は、`(Aᵀ, c)` の可制御性行列の転置 -/
theorem obsv_eq_ctrb_transpose (A : Matrix (Fin k) (Fin k) 𝕜) (c : Fin k → 𝕜) :
    obsv A c = (ctrb Aᵀ c)ᵀ := by
  ext i j
  simp only [obsv, ctrb, of_apply, transpose_apply, ← transpose_pow, mulVec_transpose]

/-- **PBH 判定（必要性）**：可制御なら、入力から見えない左固有ベクトルはない -/
theorem pbh_of_ctrb {A : Matrix (Fin k) (Fin k) 𝕜} {b : Fin k → 𝕜} (h : (ctrb A b).det ≠ 0)
    {w : Fin k → 𝕜} {lam : 𝕜} (hw : w ᵥ* A = lam • w) (hb : w ⬝ᵥ b = 0) : w = 0 := by
  have hpow : ∀ j : ℕ, w ᵥ* A ^ j = lam ^ j • w := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hw, smul_smul, pow_succ]
  have h0 : w ᵥ* ctrb A b = 0 := by
    ext j
    have : (w ᵥ* ctrb A b) j = w ⬝ᵥ ((A ^ (j : ℕ)) *ᵥ b) := rfl
    rw [this, dotProduct_mulVec, hpow, smul_dotProduct, hb, smul_zero]; rfl
  exact eq_zero_of_vecMul_eq_zero h h0
end

end Control
