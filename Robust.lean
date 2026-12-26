import Linear
import RobustData

/-! # ロバスト性：モータの力が設計と違っても安定 -/

open Matrix Control

namespace Control
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **LQR のゲイン余裕**：入力が設計値の `ρ` 倍になっても、`ρ ≥ 1/2` なら同じ `P` が証明書になる -/
theorem lqr_gain_margin {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} (hP : Pᵀ = P) (hPpos : ∀ x, x ≠ 0 → 0 < quad P x)
    (hQ : ∀ x, x ≠ 0 → 0 < quad Q x) (hR : Rᵀ = R) (hRpos : ∀ v, 0 ≤ quad R v)
    (hK : R * K = Bᵀ * P) (hare : Aᵀ * P + P * A + Q = Kᵀ * R * K)
    {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) : IsLyapunovCert (A - ρ • (B * K)) P := by
  refine ⟨hP, hPpos, fun x hx => ?_⟩
  have h := lqr_completion hP hR hK hare x (-ρ • (K *ᵥ x))
  have e1 : A *ᵥ x + B *ᵥ (-ρ • (K *ᵥ x)) = (A - ρ • (B * K)) *ᵥ x := by
    rw [sub_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_smul, neg_smul, sub_eq_add_neg]
  have e2 : -ρ • (K *ᵥ x) + K *ᵥ x = (1 - ρ) • (K *ᵥ x) := by module
  rw [e1, e2, quad_deriv_linear, quad_smul, quad_smul] at h
  nlinarith [hQ x hx, hRpos (K *ᵥ x)]

/-- 両端で同じ `P` が証明書になるなら、その間のすべての系でも証明書になる -/
theorem IsLyapunovCert.segment {A₁ A₂ P : Matrix n n ℝ} (h₁ : IsLyapunovCert A₁ P)
    (h₂ : IsLyapunovCert A₂ P) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    IsLyapunovCert ((1 - s) • A₁ + s • A₂) P := by
  refine ⟨h₁.symm, h₁.pos, fun x hx => ?_⟩
  have a1 := h₁.neg x hx
  have a2 := h₂.neg x hx
  rw [← quad_deriv_linear] at a1 a2 ⊢
  simp only [add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rcases hs₀.eq_or_lt with rfl | hs
  · linarith
  · nlinarith [mul_neg_of_pos_of_neg hs a2, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs₁) a1.le]
end Control

namespace Pendulum

theorem cert_lo : IsLyapunovCert (toR (A - (3 / 5 : ℚ) • (B * K))) (toR PR) :=
  cert_of_ldl (U := UR) (Ui := URi) (d := DR) (W := Ulo) (Wi := Uloi) (e := Dlo)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert_hi : IsLyapunovCert (toR (A - (3 : ℚ) • (B * K))) (toR PR) :=
  cert_of_ldl (U := UR) (Ui := URi) (d := DR) (W := Uhi) (Wi := Uhii) (e := Dhi)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **モータの力が設計の 60 % から 300 % のどこであっても、線形モデルは安定** -/
theorem motor_gain_robust {ρ : ℝ} (h₁ : 3 / 5 ≤ ρ) (h₂ : ρ ≤ 3) :
    GloballyExpStable fun x => (toR A - ρ • (toR B * toR K)) *ᵥ x := by
  have h := cert_lo.segment cert_hi (s := (ρ - 3 / 5) / (12 / 5))
    (div_nonneg (by linarith) (by norm_num)) ((div_le_one (by norm_num)).mpr (by linarith))
  have e : (1 - (ρ - 3 / 5) / (12 / 5)) • toR (A - (3 / 5 : ℚ) • (B * K))
      + ((ρ - 3 / 5) / (12 / 5)) • toR (A - (3 : ℚ) • (B * K))
      = toR A - ρ • (toR B * toR K) := by
    have t : ∀ q : ℚ, toR (A - q • (B * K)) = toR A - (q : ℝ) • (toR B * toR K) := fun q => by
      ext i j; simp [toR, Matrix.mul_apply]
    rw [t, t]
    push_cast
    module
  exact linear_stable (e ▸ h)

end Pendulum
