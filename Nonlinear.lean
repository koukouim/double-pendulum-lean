import Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # 線形化していない二重倒立振子 -/

open Matrix Control Real

namespace Pendulum

/-- 加速度の式の共通の分母（質量行列の行列式の定数倍） -/
noncomputable def den (x : Fin 6 → ℝ) : ℝ :=
  -10 * (4 * cos (x 1) ^ 2 - 4 * cos (x 1) * cos (x 2) * cos (x 1 - x 2) + 2 * cos (x 2) ^ 2
    + 7 * cos (x 1 - x 2) ^ 2 - 14)

/-- 加速度の式の分子（台車） -/
noncomputable def num₀ (x : Fin 6 → ℝ) (u : ℝ) : ℝ :=
  196 * cos (x 1) * cos (x 1 - x 2) * sin (x 2) + 10 * cos (x 1) * cos (x 1 - x 2) * sin (x 1 -
    x 2) * x 4 ^ 2 - 392 * cos (x 1) * sin (x 1) + 10 * cos (x 1) * sin (x 1 - x 2) * x 5 ^ 2 +
    196 * cos (x 2) * cos (x 1 - x 2) * sin (x 1) - 5 * cos (x 2) * cos (x 1 - x 2) * sin (x 1 -
    x 2) * x 5 ^ 2 - 196 * cos (x 2) * sin (x 2) - 10 * cos (x 2) * sin (x 1 - x 2) * x 4 ^ 2 -
    10 * cos (x 1 - x 2) ^ 2 * sin (x 1) * x 4 ^ 2 - 5 * cos (x 1 - x 2) ^ 2 * sin (x 2) * x 5 ^
    2 + 20 * sin (x 1) * x 4 ^ 2 + 10 * sin (x 2) * x 5 ^ 2 + u * (100 - 50 * cos (x 1 - x 2) ^
    2)

/-- 加速度の式の分子（下の振子） -/
noncomputable def num₁ (x : Fin 6 → ℝ) (u : ℝ) : ℝ :=
  392 * cos (x 1) * cos (x 2) * sin (x 2) + 20 * cos (x 1) * cos (x 2) * sin (x 1 - x 2) * x 4 ^
    2 - 40 * cos (x 1) * sin (x 1) * x 4 ^ 2 - 20 * cos (x 1) * sin (x 2) * x 5 ^ 2 - 392 * cos
    (x 2) ^ 2 * sin (x 1) + 10 * cos (x 2) ^ 2 * sin (x 1 - x 2) * x 5 ^ 2 + 20 * cos (x 2) *
    cos (x 1 - x 2) * sin (x 1) * x 4 ^ 2 + 10 * cos (x 2) * cos (x 1 - x 2) * sin (x 2) * x 5 ^
    2 - 1372 * cos (x 1 - x 2) * sin (x 2) - 70 * cos (x 1 - x 2) * sin (x 1 - x 2) * x 4 ^ 2 +
    2744 * sin (x 1) - 70 * sin (x 1 - x 2) * x 5 ^ 2 + u * (-200 * cos (x 1) + 100 * cos (x 2)
    * cos (x 1 - x 2))

/-- 加速度の式の分子（上の振子） -/
noncomputable def num₂ (x : Fin 6 → ℝ) (u : ℝ) : ℝ :=
  -784 * cos (x 1) ^ 2 * sin (x 2) - 40 * cos (x 1) ^ 2 * sin (x 1 - x 2) * x 4 ^ 2 + 784 * cos
    (x 1) * cos (x 2) * sin (x 1) - 20 * cos (x 1) * cos (x 2) * sin (x 1 - x 2) * x 5 ^ 2 + 40
    * cos (x 1) * cos (x 1 - x 2) * sin (x 1) * x 4 ^ 2 + 20 * cos (x 1) * cos (x 1 - x 2) * sin
    (x 2) * x 5 ^ 2 - 40 * cos (x 2) * sin (x 1) * x 4 ^ 2 - 20 * cos (x 2) * sin (x 2) * x 5 ^
    2 - 2744 * cos (x 1 - x 2) * sin (x 1) + 70 * cos (x 1 - x 2) * sin (x 1 - x 2) * x 5 ^ 2 +
    2744 * sin (x 2) + 140 * sin (x 1 - x 2) * x 4 ^ 2 + u * (200 * cos (x 1) * cos (x 1 - x 2)
    - 200 * cos (x 2))

/-- 線形化していない二重倒立振子：`x' = plant x u` -/
noncomputable def plant (x : Fin 6 → ℝ) (u : ℝ) : Fin 6 → ℝ :=
  ![x 3, x 4, x 5, num₀ x u / den x, num₁ x u / den x, num₂ x u / den x]

/-- `plant` は、ラグランジュ方程式から出した運動方程式を満たす -/
theorem plant_eom (x : Fin 6 → ℝ) (u : ℝ) (h : den x ≠ 0) :
    7 / 5 * plant x u 3 + cos (x 1) / 5 * plant x u 4 + cos (x 2) / 10 * plant x u 5
        = sin (x 1) * x 4 ^ 2 / 5 + sin (x 2) * x 5 ^ 2 / 10 + u ∧
    cos (x 1) / 5 * plant x u 3 + 1 / 10 * plant x u 4 + cos (x 1 - x 2) / 20 * plant x u 5
        = 49 / 25 * sin (x 1) - sin (x 1 - x 2) * x 5 ^ 2 / 20 ∧
    cos (x 2) / 10 * plant x u 3 + cos (x 1 - x 2) / 20 * plant x u 4 + 1 / 20 * plant x u 5
        = 49 / 50 * sin (x 2) + sin (x 1 - x 2) * x 4 ^ 2 / 20 := by
  have h3 : plant x u 3 = num₀ x u / den x := rfl
  have h4 : plant x u 4 = num₁ x u / den x := rfl
  have h5 : plant x u 5 = num₂ x u / den x := rfl
  rw [h3, h4, h5]
  refine ⟨?_, ?_, ?_⟩ <;>
  · field_simp
    simp only [num₀, num₁, num₂, den]
    ring

end Pendulum
