import Nonlinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # 振り上げに必要な仕事：制御の方法によらない下限 -/

open Real Set
open scoped Real

namespace Pendulum

/-- 加速度の式の分母は、どの姿勢でも正。非線形モデルは全部の角度で意味を持つ -/
theorem den_pos (x : Fin 6 → ℝ) : 0 < den x := by
  have hs1 := sin_sq_add_cos_sq (x 1)
  have hs2 := sin_sq_add_cos_sq (x 2)
  have hd := sin_sq_add_cos_sq (x 1 - x 2)
  have ec := cos_sub (x 1) (x 2)
  have es := sin_sub (x 1) (x 2)
  set ca := cos (x 1); set sa := sin (x 1); set cb := cos (x 2); set sb := sin (x 2)
  set cd := cos (x 1 - x 2); set sd := sin (x 1 - x 2)
  have e : ca * cb * cd = ca ^ 2 + ca * sb * sd := by
    rw [ec, es]; linear_combination ca ^ 2 * hs2
  have h1 : den x = 10 * (7 + 7 * sd ^ 2 - 2 * cb ^ 2 + 4 * (ca * sb) * sd) := by
    show -10 * (4 * ca ^ 2 - 4 * ca * cb * cd + 2 * cb ^ 2 + 7 * cd ^ 2 - 14) = _
    linear_combination 40 * e - 70 * hd
  rw [h1]
  have b1 : (ca * sb) ^ 2 ≤ 1 := by
    have : ca ^ 2 ≤ 1 := by nlinarith [sq_nonneg sa]
    have : sb ^ 2 ≤ 1 := by nlinarith [sq_nonneg cb]
    nlinarith [sq_nonneg ca, sq_nonneg sb]
  nlinarith [sq_nonneg (sd + ca * sb), sq_nonneg sb, sq_nonneg sd]

/-- 力学的エネルギー（運動エネルギーと位置エネルギーの和） -/
noncomputable def energy (x : Fin 6 → ℝ) : ℝ :=
  7 / 10 * x 3 ^ 2 + 1 / 20 * x 4 ^ 2 + 1 / 40 * x 5 ^ 2 + cos (x 1) / 5 * x 3 * x 4 +
    cos (x 2) / 10 * x 3 * x 5 + cos (x 1 - x 2) / 20 * x 4 * x 5 +
    49 / 25 * cos (x 1) + 49 / 50 * cos (x 2)

/-- 時間変化率は「力 × 台車の速度」。重力は、出し入れするだけで増やさない -/
theorem energy_deriv {x : ℝ → Fin 6 → ℝ} {u t : ℝ} {s : Set ℝ}
    (hx : HasDerivWithinAt x (plant (x t) u) s t) :
    HasDerivWithinAt (fun r => energy (x r)) (u * x t 3) s t := by
  have hi := hasDerivWithinAt_pi.mp hx
  have h1 := hi 1; have h2 := hi 2; have h3 := hi 3; have h4 := hi 4; have h5 := hi 5
  obtain ⟨e0, e1, e2⟩ := plant_eom (x t) u (den_pos _).ne'
  have p1 : plant (x t) u 1 = x t 4 := rfl
  have p2 : plant (x t) u 2 = x t 5 := rfl
  rw [p1] at h1; rw [p2] at h2
  set z0 := plant (x t) u 3; set z1 := plant (x t) u 4; set z2 := plant (x t) u 5
  have H := (((((((h3.fun_pow 2).const_mul (7 / 10 : ℝ)).fun_add
    ((h4.fun_pow 2).const_mul (1 / 20 : ℝ))).fun_add ((h5.fun_pow 2).const_mul (1 / 40 : ℝ))).fun_add
    (((h1.cos.div_const 5).fun_mul h3).fun_mul h4)).fun_add
    (((h2.cos.div_const 10).fun_mul h3).fun_mul h5)).fun_add
    ((((h1.fun_sub h2).cos.div_const 20).fun_mul h4).fun_mul h5)).fun_add
    (h1.cos.const_mul (49 / 25 : ℝ)) |>.fun_add (h2.cos.const_mul (49 / 50 : ℝ))
  refine H.congr_deriv ?_
  push_cast
  linear_combination x t 3 * e0 + x t 4 * e1 + x t 5 * e2

/-- 静止して垂れ下がった状態 -/
noncomputable def hanging (p : ℝ) : Fin 6 → ℝ := ![p, π, π, 0, 0, 0]
/-- 静止して直立した状態 -/
def upright (p : ℝ) : Fin 6 → ℝ := ![p, 0, 0, 0, 0, 0]

/-- **定理 3 (i)**：静止して垂れ下がった状態から、静止して直立するまでに、力がする仕事 `W` は
ちょうど 5.88 J。入力 `u` は何でもよく、途中で値が飛んでもよい -/
theorem swingup_work {x : ℝ → Fin 6 → ℝ} {u W : ℝ → ℝ} {T p q : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn x (Icc 0 T)) (hcW : ContinuousOn W (Icc 0 T))
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (plant (x t) (u t)) (Ici t) t)
    (hW : ∀ t ∈ Ico 0 T, HasDerivWithinAt W (u t * x t 3) (Ici t) t) (hW0 : W 0 = 0)
    (h0 : x 0 = hanging p) (h1 : x T = upright q) : W T = 5.88 := by
  have hE : ContinuousOn (fun t => energy (x t)) (Icc 0 T) := by
    have : Continuous energy := by unfold energy; fun_prop
    exact this.comp_continuousOn hc
  have key := constant_of_has_deriv_right_zero (hE.sub hcW)
    (fun t ht => ((energy_deriv (hx t ht)).sub (hW t ht)).congr_deriv (sub_self _))
    T (right_mem_Icc.mpr hT)
  have e0 : energy (x 0) = -2.94 := by rw [h0]; simp [energy, hanging]; norm_num
  have e1 : energy (x T) = 2.94 := by rw [h1]; simp [energy, upright]; norm_num
  simp only [Pi.sub_apply, e0, e1, hW0] at key
  linarith

/-- **定理 3 (ii)**：力の大きさが `F` 以下なら、台車が動く距離の合計 `S` は `5.88 / F` 以上 -/
theorem swingup_travel {x : ℝ → Fin 6 → ℝ} {u W S : ℝ → ℝ} {T p q F : ℝ} (hT : 0 ≤ T) (hF : 0 < F)
    (hc : ContinuousOn x (Icc 0 T)) (hcW : ContinuousOn W (Icc 0 T)) (hcS : ContinuousOn S (Icc 0 T))
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (plant (x t) (u t)) (Ici t) t)
    (hW : ∀ t ∈ Ico 0 T, HasDerivWithinAt W (u t * x t 3) (Ici t) t) (hW0 : W 0 = 0)
    (hS : ∀ t ∈ Ico 0 T, HasDerivWithinAt S |x t 3| (Ici t) t) (hS0 : S 0 = 0)
    (hu : ∀ t ∈ Ico 0 T, |u t| ≤ F)
    (h0 : x 0 = hanging p) (h1 : x T = upright q) : 5.88 / F ≤ S T := by
  have hw := swingup_work hT hc hcW hx hW hW0 h0 h1
  have key := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := T)
    (f := fun t => W t - F * S t) (f' := fun t => u t * x t 3 - F * |x t 3|)
    (B := fun _ => 0) (B' := fun _ => 0) (hcW.sub (hcS.const_smul F))
    (fun t ht => (hW t ht).sub ((hS t ht).const_mul F)) (by simp [hW0, hS0]) continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _)
    (fun t ht => by
      have h2 : u t * x t 3 ≤ |u t| * |x t 3| := (le_abs_self _).trans (abs_mul _ _).le
      have h3 := mul_le_mul_of_nonneg_right (hu t ht) (abs_nonneg (x t 3))
      linarith) (right_mem_Icc.mpr hT)
  rw [div_le_iff₀ hF]
  have key' : W T - F * S T ≤ 0 := key
  linarith

end Pendulum
