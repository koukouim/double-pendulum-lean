import Region

/-! # 振り上げから LQR への切り替え：検査を通れば、振り上げの方法は問わない -/

open Matrix Set Real Filter Topology Control

namespace Pendulum

/-- **定理 5（切り替えの安全性）**：時刻 `s` までの動きは何でもよい。`W (x s) < 1000` を確かめてから
LQR に切り替えれば、そのあとずっと、力は 20 N 未満、台車は 0.9 m 未満で、直立に近づく -/
theorem safe_handoff {x : ℝ → Fin 6 → ℝ} {s : ℝ} (hcheck : W (x s) < 1000)
    (hafter : IsSolution lqrLoop fun t => x (s + t)) :
    (∀ t, s ≤ t → W (x t) < 1000 ∧ |(toR K *ᵥ x t) 0| < 20 ∧ |x t 0| < 9 / 10) ∧
      Tendsto x atTop (𝓝 0) := by
  have h0 : W (x (s + 0)) < 1000 := by simpa using hcheck
  refine ⟨fun t ht => ?_, ?_⟩
  · have h := catch_region hafter h0 (t - s) (by linarith)
    simp only [add_sub_cancel] at h
    refine ⟨h.1.trans_lt ?_, h.2⟩
    have h2 : exp (-(1 / 5) * (t - s)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith [W_nonneg (x (s + 0))]
  · have h := (catch_upright hafter h0).comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
    refine h.congr fun t => ?_
    simp

theorem W_smul_sub (r q : ℝ) (y e : Fin 6 → ℝ) :
    (r + q) * (r * W y + q * W e) - r * q * W (y - e) = W (r • y + q • e) := by
  simp only [W_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Region.V]
  ring

/-- **定理 6（推定値での切り替え）**：推定値 `y` で測った `W` が `ρ²` 以下、推定誤差で測った `W` が
`η²` 以下で、`(ρ + η)² < 1000` なら、本当の状態 `x` は範囲に入っている -/
theorem handoff_by_estimate {x y : Fin 6 → ℝ} {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hy : W y ≤ ρ ^ 2) (he : W (y - x) ≤ η ^ 2) (h : (ρ + η) ^ 2 < 1000) : W x < 1000 := by
  -- `x = y - (y - x)`。`(ρ+η)(ηW(y) + ρW(e)) - ηρW(x) = W(ηy + ρe) ≥ 0`
  have h1 := W_smul_sub η ρ y (y - x)
  rw [sub_sub_cancel] at h1
  have h2 := W_nonneg (η • y + ρ • (y - x))
  have h3 : η * ρ * W x ≤ (η + ρ) * (η * ρ ^ 2 + ρ * η ^ 2) := by
    have : (η + ρ) * (η * W y + ρ * W (y - x)) ≤ (η + ρ) * (η * ρ ^ 2 + ρ * η ^ 2) := by gcongr
    linarith
  have h4 : η * ρ * W x ≤ η * ρ * (ρ + η) ^ 2 := by linarith [h3, show
    (η + ρ) * (η * ρ ^ 2 + ρ * η ^ 2) = η * ρ * (ρ + η) ^ 2 by ring]
  exact (le_of_mul_le_mul_left h4 (by positivity)).trans_lt h

end Pendulum
