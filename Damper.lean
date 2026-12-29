import HjbRegion

/-! # ヒンジに抵抗が加わった二重倒立振子：モデルと、必要な仕事 -/

open Matrix Set Real Filter Topology Control Pendulum
open scoped Real

namespace Damper

/-- 振子の性質を決める 5 個の値（すべて台車の質量で割ったもの）。`ρ`：力の効き方、
`μ = (m₁+m₂)/M`、`ν = m₂/(m₁+m₂)`、`c₁, c₂`：下と上のヒンジの抵抗 -/
structure Par where
  (ρ μ ν c₁ c₂ : ℝ)

/-- 運動方程式。`x` は状態、`u` は力の指令値、`z` は加速度（台車、下の振子、上の振子） -/
structure EOM (φ : Par) (x : Fin 6 → ℝ) (u : ℝ) (z : Fin 3 → ℝ) : Prop where
  cart : (1 + φ.μ) * z 0 + φ.μ / 2 * cos (x 1) * z 1 + φ.μ * φ.ν / 2 * cos (x 2) * z 2 =
    φ.μ / 2 * sin (x 1) * x 4 ^ 2 + φ.μ * φ.ν / 2 * sin (x 2) * x 5 ^ 2 + φ.ρ * u
  lower : φ.μ / 2 * cos (x 1) * z 0 + φ.μ / 4 * z 1 + φ.μ * φ.ν / 4 * cos (x 1 - x 2) * z 2 =
    49 / 10 * φ.μ * sin (x 1) - φ.μ * φ.ν / 4 * sin (x 1 - x 2) * x 5 ^ 2 - φ.c₁ * x 4
      - φ.c₂ * (x 4 - x 5)
  upper : φ.μ * φ.ν / 2 * cos (x 2) * z 0 + φ.μ * φ.ν / 4 * cos (x 1 - x 2) * z 1
      + φ.μ * φ.ν / 4 * z 2 =
    49 / 10 * (φ.μ * φ.ν) * sin (x 2) + φ.μ * φ.ν / 4 * sin (x 1 - x 2) * x 4 ^ 2
      + φ.c₂ * (x 4 - x 5)

/-- **定理 1**：台車の質量 `M`、おもり `m₁, m₂`、力の倍率 `k`、抵抗 `C₁, C₂` の 6 つの量は、
5 個の比を通してしか運動に効かない（棒の長さ 0.5 m、重力加速度 9.8 m/s²） -/
theorem eom_iff_ratios {M m₁ m₂ k C₁ C₂ : ℝ} (hM : 0 < M) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (x : Fin 6 → ℝ) (u : ℝ) (z : Fin 3 → ℝ) :
    ((M + m₁ + m₂) * z 0 + (m₁ + m₂) / 2 * cos (x 1) * z 1 + m₂ / 2 * cos (x 2) * z 2 =
        (m₁ + m₂) / 2 * sin (x 1) * x 4 ^ 2 + m₂ / 2 * sin (x 2) * x 5 ^ 2 + k * u ∧
      (m₁ + m₂) / 2 * cos (x 1) * z 0 + (m₁ + m₂) / 4 * z 1 + m₂ / 4 * cos (x 1 - x 2) * z 2 =
        49 / 10 * (m₁ + m₂) * sin (x 1) - m₂ / 4 * sin (x 1 - x 2) * x 5 ^ 2 - C₁ * x 4
          - C₂ * (x 4 - x 5) ∧
      m₂ / 2 * cos (x 2) * z 0 + m₂ / 4 * cos (x 1 - x 2) * z 1 + m₂ / 4 * z 2 =
        49 / 10 * m₂ * sin (x 2) + m₂ / 4 * sin (x 1 - x 2) * x 4 ^ 2 + C₂ * (x 4 - x 5)) ↔
      EOM ⟨k / M, (m₁ + m₂) / M, m₂ / (m₁ + m₂), C₁ / M, C₂ / M⟩ x u z := by
  have h12 : m₁ + m₂ ≠ 0 := by positivity
  have hM' := hM.ne'
  have e : (m₁ + m₂) / M * (m₂ / (m₁ + m₂)) = m₂ / M := by field_simp
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [e]
    · field_simp; linear_combination 2 * h0
    · field_simp; linear_combination 80 * h1
    · field_simp; linear_combination 80 * h2
  · rintro ⟨h0, h1, h2⟩
    simp only [e] at h0 h1 h2
    field_simp at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h0 / 2
    · linear_combination h1 / 80
    · linear_combination h2 / 80

/-- 第 4 回までの振子：抵抗なし -/
noncomputable def before : Par := ⟨1, 2 / 5, 1 / 2, 0, 0⟩
/-- 変化したあとの振子：2 つのヒンジに 0.05 N·m·s/rad の抵抗が加わった -/
noncomputable def after : Par := ⟨1, 2 / 5, 1 / 2, 1 / 20, 1 / 20⟩

/-- 抵抗がなければ、第 1〜4 回の非線形モデル `plant` と同じ運動になる -/
theorem before_is_plant (x : Fin 6 → ℝ) (u : ℝ) :
    EOM before x u ![plant x u 3, plant x u 4, plant x u 5] := by
  obtain ⟨h0, h1, h2⟩ := plant_eom x u (den_pos x).ne'
  constructor <;> simp [before] <;> linarith

/-! ## 必要な仕事 -/

/-- 力学的エネルギー（台車の質量 1 kg あたり） -/
noncomputable def energy (φ : Par) (x : Fin 6 → ℝ) : ℝ :=
  (1 + φ.μ) / 2 * x 3 ^ 2 + φ.μ / 8 * x 4 ^ 2 + φ.μ * φ.ν / 8 * x 5 ^ 2
    + φ.μ / 2 * cos (x 1) * x 3 * x 4 + φ.μ * φ.ν / 2 * cos (x 2) * x 3 * x 5
    + φ.μ * φ.ν / 4 * cos (x 1 - x 2) * x 4 * x 5
    + 49 / 10 * φ.μ * cos (x 1) + 49 / 10 * (φ.μ * φ.ν) * cos (x 2)

theorem energy_deriv {φ : Par} {x : ℝ → Fin 6 → ℝ} {z : Fin 3 → ℝ} {u t : ℝ} {s : Set ℝ}
    (hx : HasDerivWithinAt x ![x t 3, x t 4, x t 5, z 0, z 1, z 2] s t) (he : EOM φ (x t) u z) :
    HasDerivWithinAt (fun r => energy φ (x r))
      (φ.ρ * u * x t 3 - (φ.c₁ * x t 4 ^ 2 + φ.c₂ * (x t 4 - x t 5) ^ 2)) s t := by
  have hi := hasDerivWithinAt_pi.mp hx
  have h1 : HasDerivWithinAt (fun r => x r 1) (x t 4) s t := hi 1
  have h2 : HasDerivWithinAt (fun r => x r 2) (x t 5) s t := hi 2
  have h3 : HasDerivWithinAt (fun r => x r 3) (z 0) s t := hi 3
  have h4 : HasDerivWithinAt (fun r => x r 4) (z 1) s t := hi 4
  have h5 : HasDerivWithinAt (fun r => x r 5) (z 2) s t := hi 5
  have H := ((((((((h3.fun_pow 2).const_mul ((1 + φ.μ) / 2)).fun_add
    ((h4.fun_pow 2).const_mul (φ.μ / 8))).fun_add ((h5.fun_pow 2).const_mul (φ.μ * φ.ν / 8))).fun_add
    (((h1.cos.const_mul (φ.μ / 2)).fun_mul h3).fun_mul h4)).fun_add
    (((h2.cos.const_mul (φ.μ * φ.ν / 2)).fun_mul h3).fun_mul h5)).fun_add
    ((((h1.fun_sub h2).cos.const_mul (φ.μ * φ.ν / 4)).fun_mul h4).fun_mul h5)).fun_add
    (h1.cos.const_mul (49 / 10 * φ.μ))).fun_add (h2.cos.const_mul (49 / 10 * (φ.μ * φ.ν)))
  refine H.congr_deriv ?_
  push_cast
  linear_combination x t 3 * he.cart + x t 4 * he.lower + x t 5 * he.upper

/-- **定理 3（抵抗に奪われる仕事）**：静止して垂れ下がった状態から静止して直立するまでに、
力がする仕事 `W` は、位置エネルギーの差と、2 つのヒンジで失われる分 `D` の和に等しい -/
theorem swingup_work {φ : Par} {x : ℝ → Fin 6 → ℝ} {z : ℝ → Fin 3 → ℝ} {u W D : ℝ → ℝ} {T p q : ℝ}
    (hT : 0 ≤ T) (hc : ContinuousOn x (Icc 0 T)) (hcW : ContinuousOn W (Icc 0 T))
    (hcD : ContinuousOn D (Icc 0 T))
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x ![x t 3, x t 4, x t 5, z t 0, z t 1, z t 2] (Ici t) t)
    (he : ∀ t ∈ Ico 0 T, EOM φ (x t) (u t) (z t))
    (hW : ∀ t ∈ Ico 0 T, HasDerivWithinAt W (φ.ρ * u t * x t 3) (Ici t) t) (hW0 : W 0 = 0)
    (hD : ∀ t ∈ Ico 0 T, HasDerivWithinAt D
      (φ.c₁ * x t 4 ^ 2 + φ.c₂ * (x t 4 - x t 5) ^ 2) (Ici t) t) (hD0 : D 0 = 0)
    (h0 : x 0 = hanging p) (h1 : x T = upright q) :
    W T = 49 / 5 * φ.μ * (1 + φ.ν) + D T := by
  have hE : ContinuousOn (fun t => energy φ (x t)) (Icc 0 T) := by
    have : Continuous (energy φ) := by unfold energy; fun_prop
    exact this.comp_continuousOn hc
  have key := constant_of_has_deriv_right_zero ((hE.sub hcW).add hcD)
    (fun t ht => (((energy_deriv (hx t ht) (he t ht)).sub (hW t ht)).add (hD t ht)).congr_deriv
      (by ring)) T (right_mem_Icc.mpr hT)
  have e0 : energy φ (x 0) = -(49 / 10 * φ.μ * (1 + φ.ν)) := by
    rw [h0]; simp [energy, hanging]; ring
  have e1 : energy φ (x T) = 49 / 10 * φ.μ * (1 + φ.ν) := by
    rw [h1]; simp [energy, upright]; ring
  simp only [Pi.add_apply, Pi.sub_apply, e0, e1, hW0, hD0] at key
  linarith

/-- 抵抗が負でなければ、失われる分は 0 以上。第 4 回の振子なら、仕事は 5.88 J 以上になる -/
theorem lost_nonneg {φ : Par} {x : ℝ → Fin 6 → ℝ} {D : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h₁ : 0 ≤ φ.c₁) (h₂ : 0 ≤ φ.c₂) (hcD : ContinuousOn D (Icc 0 T))
    (hD : ∀ t ∈ Ico 0 T, HasDerivWithinAt D
      (φ.c₁ * x t 4 ^ 2 + φ.c₂ * (x t 4 - x t 5) ^ 2) (Ici t) t) (hD0 : D 0 = 0) : 0 ≤ D T := by
  have key := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := T)
    (f := fun t => -D t) (f' := fun t => -(φ.c₁ * x t 4 ^ 2 + φ.c₂ * (x t 4 - x t 5) ^ 2))
    (B := fun _ => 0) (B' := fun _ => 0) hcD.neg (fun t ht => (hD t ht).neg) (by simp [hD0])
    continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
    (fun t _ => neg_nonpos.mpr (by positivity)) (right_mem_Icc.mpr hT)
  have key' : -D T ≤ 0 := key
  linarith

end Damper
