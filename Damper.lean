import Region
import DamperData

/-! # ヒンジに抵抗が加わった二重倒立振子：モデル、必要な仕事、古い保証が崩れること、新しい保証 -/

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

/-- 時刻 `t ≥ 0` の運動。`u` は力の指令値、`z` は加速度 -/
structure Motion (φ : Par) (x : ℝ → Fin 6 → ℝ) (u : ℝ → ℝ) (z : ℝ → Fin 3 → ℝ) : Prop where
  cont : ContinuousOn x (Ici 0)
  deriv : ∀ t, 0 < t → HasDerivAt x ![x t 3, x t 4, x t 5, z t 0, z t 1, z t 2] t
  eom : ∀ t, 0 < t → EOM φ (x t) (u t) (z t)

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

/-- **定理 2（抵抗に奪われる仕事）**：静止して垂れ下がった状態から静止して直立するまでに、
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

/-! ## 時間とともに増える量、減る量 -/

/-- `f < c` の間 `f' ≤ -κ f` なら、`f` は `c` を超えず、指数関数的に減る -/
theorem scalar_decay {f f' : ℝ → ℝ} {κ c : ℝ} (hκ : 0 ≤ κ) (hc : ContinuousOn f (Ici 0))
    (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hdec : ∀ t, 0 < t → f t < c → f' t ≤ -κ * f t) (h0 : f 0 < c) :
    ∀ t, 0 ≤ t → f t ≤ f 0 * exp (-κ * t) := by
  have key : ∀ T, 0 ≤ T → (∀ t, 0 ≤ t → t < T → f t < c) → f T * exp (κ * T) ≤ f 0 := by
    intro T hT hin
    have hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t => f t * exp (κ * t))
        (f' t * exp (κ * t) + f t * (exp (κ * t) * (κ * 1))) t := fun t ht =>
      (hf t ht.1).mul ((hasDerivAt_id t).const_mul κ).exp
    have hanti : AntitoneOn (fun t => f t * exp (κ * t)) (Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      · exact (hc.mono Icc_subset_Ici_self).mul (by fun_prop)
      · intro t ht; rw [interior_Icc] at ht
        exact (hd t ht).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hd t ht).deriv]
        have h2 := hdec t ht.1 (hin t ht.1.le ht.2)
        nlinarith [exp_pos (κ * t)]
    simpa using hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hin : ∀ t, 0 ≤ t → f t < c := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hT, hTc⟩ := hcon
    have hclosed : IsClosed (Icc 0 T ∩ f ⁻¹' Ici c) :=
      (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨s, hs, hleast⟩ := (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast
      ⟨T, ⟨hT, le_rfl⟩, hTc⟩
    have h1 := key s hs.1.1 fun t ht hts => by
      by_contra hge
      exact absurd (hleast ⟨⟨ht, hts.le.trans hs.1.2⟩, not_lt.mp hge⟩) (not_le.mpr hts)
    have h2 : 1 ≤ exp (κ * s) := one_le_exp (mul_nonneg hκ hs.1.1)
    have h4 : c ≤ f s := hs.2
    nlinarith [hnn s hs.1.1]
  intro t ht
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact key t ht fun s hs _ => hin s hs

/-- `f' ≥ κ f` なら、`f` は指数関数的に増える -/
theorem scalar_growth {f f' : ℝ → ℝ} {κ : ℝ} (hc : ContinuousOn f (Ici 0))
    (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t) (hinc : ∀ t, 0 < t → κ * f t ≤ f' t) :
    ∀ t, 0 ≤ t → f 0 * exp (κ * t) ≤ f t := by
  intro T hT
  have hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t => f t * exp (-κ * t))
      (f' t * exp (-κ * t) + f t * (exp (-κ * t) * (-κ * 1))) t := fun t ht =>
    (hf t ht.1).mul ((hasDerivAt_id t).const_mul (-κ)).exp
  have hmono : MonotoneOn (fun t => f t * exp (-κ * t)) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · exact (hc.mono Icc_subset_Ici_self).mul (by fun_prop)
    · intro t ht; rw [interior_Icc] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      nlinarith [exp_pos (-κ * t), hinc t ht.1]
  have h := hmono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [mul_zero, exp_zero, mul_one] at h
  have h2 : exp (-κ * T) * exp (κ * T) = 1 := by rw [← exp_add]; simp
  calc f 0 * exp (κ * T) ≤ f T * exp (-κ * T) * exp (κ * T) := by gcongr
    _ = f T := by rw [mul_assoc, h2, mul_one]

/-- 2 次式の、運動に沿った微分 -/
theorem comp_deriv {φ x u z} (h : Motion φ x u z) (P : Matrix (Fin 6) (Fin 6) ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => quad P (x s))
      (![x t 3, x t 4, x t 5, z t 0, z t 1, z t 2] ⬝ᵥ (P *ᵥ x t) +
        x t ⬝ᵥ (P *ᵥ ![x t 3, x t 4, x t 5, z t 0, z t 1, z t 2])) t :=
  hasDerivAt_quad P (h.deriv t ht)

/-! ## 古い保証が崩れる -/

/-- 離れていく度合いを測る行列 -/
def QM : Matrix (Fin 6) (Fin 6) ℚ :=
  !![-351, 7432, -7570, -251, 1762, -2104;
     7432, 100000, -44617, 10316, -27569, 33699;
     -7570, -44617, -10737, -10751, 48845, -53962;
     -251, 10316, -10751, -627, 2851, -3643;
     1762, -27569, 48845, 2851, -965, 9915;
     -2104, 33699, -53962, -3643, 9915, -18541]

theorem Q_eq (x : Fin 6 → ℝ) :
    quad (toR QM) x = Data.Q (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp [quad, toR, QM, mulVec, dotProduct, Fin.sum_univ_succ, Data.Q]; ring

theorem dQ_eq (x : Fin 6 → ℝ) (z : Fin 3 → ℝ) :
    ![x 3, x 4, x 5, z 0, z 1, z 2] ⬝ᵥ (toR QM *ᵥ x) +
        x ⬝ᵥ (toR QM *ᵥ ![x 3, x 4, x 5, z 0, z 1, z 2]) =
      Data.dQ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (z 0) (z 1) (z 2) := by
  simp [toR, QM, mulVec, dotProduct, Fin.sum_univ_succ, Data.dQ]; ring

/-- 第 4 回の範囲の中では、古い制御器で `Q` が 1 秒あたり 10 % 以上の割合で増える -/
theorem old_increase {x : Fin 6 → ℝ} {z : Fin 3 → ℝ} (hW : Pendulum.W x < 1000)
    (he : EOM after x (-(toR K *ᵥ x) 0) z) :
    1 / 10 * quad (toR QM) x ≤ ![x 3, x 4, x 5, z 0, z 1, z 2] ⬝ᵥ (toR QM *ᵥ x) +
        x ⬝ᵥ (toR QM *ᵥ ![x 3, x 4, x 5, z 0, z 1, z 2]) := by
  obtain ⟨ha, hb, hd, hα, hβ, -, -⟩ := region_bounds hW
  obtain ⟨σa, ea, sa⟩ := exists_sinc ha
  obtain ⟨σb, eb, sb⟩ := exists_sinc hb
  have ca := cos_near ha
  have cb := cos_near hb
  have cd := cos_near hd
  have w1 := mul_sin_le hα ha
  have w2 := mul_sin_le hβ hb
  have w3 := mul_sin_le hβ hd
  have w4 := mul_sin_le hα hd
  have hK : (toR K *ᵥ x) 0 = 10 * x 0 + (-248) * x 1 + 354 * x 2 + 16 * x 3 + (-8) * x 4 + 58 * x 5 := by
    simp [toR, K, mulVec, dotProduct, Fin.sum_univ_succ]; ring
  obtain ⟨e0, e1, e2⟩ := he
  rw [hK] at e0
  simp only [after] at e0 e1 e2
  rw [dQ_eq, Q_eq]
  rw [abs_le] at sa sb ca cb cd w1 w2 w3 w4
  refine Data.core_old _ _ _ _ _ _ _ _ _ (-(1 / 5) * cos (x 1)) (-(1 / 10) * cos (x 2))
    (1 / 5 * (x 4 * sin (x 1))) (1 / 10 * (x 5 * sin (x 2))) (-cos (x 1))
    (-(1 / 4) * cos (x 1 - x 2)) (49 / 5 * σa) (-(1 / 4) * (x 5 * sin (x 1 - x 2)))
    (-cos (x 2)) (-(1 / 2) * cos (x 1 - x 2)) (49 / 5 * σb) (1 / 2 * (x 4 * sin (x 1 - x 2)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  any_goals (rw [abs_le]; constructor <;> linarith)
  · linear_combination -e0
  · linear_combination -5 * e1 - 49 / 5 * ea
  · linear_combination -10 * e2 - 49 / 5 * eb

/-- **定理 3（古い保証は使えない）**：第 4 回の範囲の中で、2 本を同じ向きに傾けて静止させる。
抵抗が 0.05 になったあとは、どんなに小さい傾きからでも、第 1 回の制御器では、
いつか必ず第 4 回の範囲の外へ出る -/
theorem old_guarantee_breaks {x : ℝ → Fin 6 → ℝ} {z : ℝ → Fin 3 → ℝ} {θ : ℝ} (hθ : θ ≠ 0)
    (hx : Motion after x (fun t => -(toR K *ᵥ x t) 0) z) (h0 : x 0 = ![0, θ, θ, 0, 0, 0]) :
    ∃ t, 0 ≤ t ∧ 1000 ≤ Pendulum.W (x t) := by
  by_contra hcon
  push Not at hcon
  have hgrow := scalar_growth (κ := 1 / 10) ((continuous_quad (toR QM)).comp_continuousOn hx.cont)
    (fun t ht => comp_deriv hx (toR QM) ht)
    (fun t ht => old_increase (hcon t ht.le) (hx.eom t ht))
  have hpos : 0 < quad (toR QM) (x 0) := by
    rw [h0, Q_eq]
    have : 0 < θ ^ 2 := by positivity
    simp [Data.Q]; nlinarith
  have hub : ∀ t, 0 ≤ t → quad (toR QM) (x t) ≤ 10000 := fun t ht => by
    have h1 := Data.Q_le (x t 0) (x t 1) (x t 2) (x t 3) (x t 4) (x t 5)
    rw [← Q_eq, ← W_eq] at h1
    linarith [hcon t ht]
  have hinf : Tendsto (fun t : ℝ => quad (toR QM) (x 0) * exp (1 / 10 * t)) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))).const_mul_atTop hpos
  obtain ⟨t, ht1, ht2⟩ := ((hinf.eventually_gt_atTop 10000).and (eventually_ge_atTop 0)).exists
  exact absurd ((hgrow t ht2).trans (hub t ht2)) (not_le.mpr ht1)

/-! ## 新しい保証 -/

/-- 学び直したあとの制御器（整数に丸めたゲイン） -/
def KN : Matrix (Fin 1) (Fin 6) ℚ := !![3, -541, 615, 8, -12, 77]

/-- 新しい範囲を測る行列 -/
def PN : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1996, -30909, 46088, 1226, 378, 5155;
     -30909, 4149353, -5025288, -81099, 13667, -608355;
     46088, -5025288, 6235617, 105510, -8693, 747020;
     1226, -81099, 105510, 5101, 1485, 15742;
     378, 13667, -8693, 1485, 2741, -1972;
     5155, -608355, 747020, 15742, -1972, 100733]

/-- 新しい範囲を測る関数。`WN x < 1000` が「受け止める範囲」 -/
noncomputable def WN (x : Fin 6 → ℝ) : ℝ := quad (toR PN) x

theorem WN_eq (x : Fin 6 → ℝ) : WN x = Data.V (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp [WN, quad, toR, PN, mulVec, dotProduct, Fin.sum_univ_succ, Data.V]; ring

theorem dWN_eq (x : Fin 6 → ℝ) (z : Fin 3 → ℝ) :
    ![x 3, x 4, x 5, z 0, z 1, z 2] ⬝ᵥ (toR PN *ᵥ x) +
        x ⬝ᵥ (toR PN *ᵥ ![x 3, x 4, x 5, z 0, z 1, z 2]) =
      Data.dV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (z 0) (z 1) (z 2) := by
  simp [toR, PN, mulVec, dotProduct, Fin.sum_univ_succ, Data.dV]; ring

theorem WN_nonneg (x : Fin 6 → ℝ) : 0 ≤ WN x := by rw [WN_eq]; exact Data.V_nonneg _ _ _ _ _ _

/-- 保証の対象にする候補：力 ±1 %、2 つの比 ±2 %、抵抗は 0.038〜0.062 -/
structure Cand (φ : Par) : Prop where
  ρ : φ.ρ ∈ Icc (99 / 100 : ℝ) (101 / 100)
  μ : φ.μ ∈ Icc (49 / 125 : ℝ) (51 / 125)
  ν : φ.ν ∈ Icc (49 / 100 : ℝ) (51 / 100)
  c₁ : φ.c₁ ∈ Icc (19 / 500 : ℝ) (31 / 500)
  c₂ : φ.c₂ ∈ Icc (19 / 500 : ℝ) (31 / 500)

theorem after_cand : Cand after := by constructor <;> constructor <;> norm_num [after]

theorem new_bounds {x : Fin 6 → ℝ} (h : WN x < 1000) :
    |x 1| ≤ 31 / 250 ∧ |x 2| ≤ 107 / 1000 ∧ |x 1 - x 2| ≤ 53 / 1000 ∧ |x 4| ≤ 233 / 250 ∧
      |x 5| ≤ 451 / 1000 ∧ |(toR KN *ᵥ x) 0| < 20 ∧ |x 0| < 9 / 10 := by
  rw [WN_eq] at h
  have hK : (toR KN *ᵥ x) 0 = 3 * x 0 + (-541) * x 1 + 615 * x 2 + 8 * x 3 + (-12) * x 4 + 77 * x 5 := by
    simp [toR, KN, mulVec, dotProduct, Fin.sum_univ_succ]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (Data.bound_a h).le
  · simpa using (Data.bound_b h).le
  · have := (Data.bound_d h).le
    rwa [show 1 * x 1 + (-1) * x 2 = x 1 - x 2 by ring] at this
  · simpa using (Data.bound_α h).le
  · simpa using (Data.bound_β h).le
  · rw [hK]; exact Data.bound_u h
  · simpa using Data.bound_p h

/-- 区間に入る 2 つの正の数の積の区間 -/
theorem mul_mem {a b a0 a1 b0 b1 : ℝ} (ha : a0 ≤ a ∧ a ≤ a1) (hb : b0 ≤ b ∧ b ≤ b1) (h0 : 0 ≤ a0)
    (h1 : 0 ≤ b0) : a0 * b0 ≤ a * b ∧ a * b ≤ a1 * b1 :=
  ⟨mul_le_mul ha.1 hb.1 h1 (h0.trans ha.1), mul_le_mul ha.2 hb.2 (h1.trans hb.1) ((h0.trans ha.1).trans ha.2)⟩

/-- 正の数と、絶対値が押さえられた数の積 -/
theorem mul_abs {a b a1 b1 : ℝ} (h0 : 0 ≤ a) (ha : a ≤ a1) (hb : |b| ≤ b1) :
    -(a1 * b1) ≤ a * b ∧ a * b ≤ a1 * b1 := by
  rw [← abs_le, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul ha hb (abs_nonneg _) (h0.trans ha)

set_option maxHeartbeats 4000000 in
/-- **定理 4 の核心**：候補のどの値が本当でも、新しい範囲の中で `WN` は減る -/
theorem new_decrease {φ : Par} (hφ : Cand φ) {x : Fin 6 → ℝ} {z : Fin 3 → ℝ} (hW : WN x < 1000)
    (he : EOM φ x (-(toR KN *ᵥ x) 0) z) :
    ![x 3, x 4, x 5, z 0, z 1, z 2] ⬝ᵥ (toR PN *ᵥ x) +
        x ⬝ᵥ (toR PN *ᵥ ![x 3, x 4, x 5, z 0, z 1, z 2]) ≤ -(1 / 10) * WN x := by
  obtain ⟨ha, hb, hd, hα, hβ, -, -⟩ := new_bounds hW
  obtain ⟨σa, ea, sa⟩ := exists_sinc ha
  obtain ⟨σb, eb, sb⟩ := exists_sinc hb
  have ca := abs_le.mp (cos_near ha)
  have cb := abs_le.mp (cos_near hb)
  have cd := abs_le.mp (cos_near hd)
  have w1 := mul_sin_le hα ha
  have w2 := mul_sin_le hβ hb
  have w3 := mul_sin_le hβ hd
  have w4 := abs_le.mp (mul_sin_le hα hd)
  rw [abs_le] at sa sb
  have hK : (toR KN *ᵥ x) 0 = 3 * x 0 + (-541) * x 1 + 615 * x 2 + 8 * x 3 + (-12) * x 4 + 77 * x 5 := by
    simp [toR, KN, mulVec, dotProduct, Fin.sum_univ_succ]; ring
  obtain ⟨e0, e1, e2⟩ := he
  rw [hK] at e0
  obtain ⟨ρ, μ, ν, c₁, c₂⟩ := φ
  obtain ⟨hρ, hμ, hν, h₁, h₂⟩ := hφ
  simp only [mem_Icc] at hρ hμ hν h₁ h₂ e0 e1 e2
  have hμ0 : 0 < μ := by linarith [hμ.1]
  have hν0 : 0 < ν := by linarith [hν.1]
  have hμν := mul_mem hμ hν (by norm_num) (by norm_num)
  have hμν0 : 0 < μ * ν := by positivity
  have p1 := mul_mem hμ (b := cos (x 1)) (b0 := 1 - (31 / 250) ^ 2 / 2) (b1 := 1)
    ⟨by linarith [ca.1], cos_le_one _⟩ (by norm_num) (by norm_num)
  have p2 := mul_mem hμν (b := cos (x 2)) (b0 := 1 - (107 / 1000) ^ 2 / 2) (b1 := 1)
    ⟨by linarith [cb.1], cos_le_one _⟩ (by norm_num) (by norm_num)
  have p3 := mul_mem hν (b := cos (x 1 - x 2)) (b0 := 1 - (53 / 1000) ^ 2 / 2) (b1 := 1)
    ⟨by linarith [cd.1], cos_le_one _⟩ (by norm_num) (by norm_num)
  have q1 := mul_abs hμ0.le hμ.2 w1
  have q2 := mul_abs hμν0.le hμν.2 w2
  have q3 := mul_abs hν0.le hν.2 w3
  have r1l : 19 / 500 / (51 / 125) ≤ c₁ / μ := div_le_div₀ (by linarith) h₁.1 hμ0 hμ.2
  have r1u : c₁ / μ ≤ 31 / 500 / (49 / 125) := div_le_div₀ (by norm_num) h₁.2 (by norm_num) hμ.1
  have r2l : 19 / 500 / (51 / 125) ≤ c₂ / μ := div_le_div₀ (by linarith) h₂.1 hμ0 hμ.2
  have r2u : c₂ / μ ≤ 31 / 500 / (49 / 125) := div_le_div₀ (by norm_num) h₂.2 (by norm_num) hμ.1
  have r3l : 19 / 500 / (51 / 125 * (51 / 100)) ≤ c₂ / (μ * ν) :=
    div_le_div₀ (by linarith) h₂.1 hμν0 hμν.2
  have r3u : c₂ / (μ * ν) ≤ 31 / 500 / (49 / 125 * (49 / 100)) :=
    div_le_div₀ (by norm_num) h₂.2 (by norm_num) hμν.1
  have d1 : c₁ / μ * μ = c₁ := div_mul_cancel₀ _ hμ0.ne'
  have d2 : c₂ / μ * μ = c₂ := div_mul_cancel₀ _ hμ0.ne'
  have d3 : c₂ / (μ * ν) * (μ * ν) = c₂ := div_mul_cancel₀ _ hμν0.ne'
  rw [dWN_eq, WN_eq]
  norm_num at r1l r1u r2l r2u r3l r3u p1 p2 p3 q1 q2 q3 w4 sa sb ca cb cd
  refine Data.core _ _ _ _ _ _ _ _ _ (-(1 + μ)) (-(1 / 2) * (μ * cos (x 1)))
    (-(1 / 2) * (μ * ν * cos (x 2))) (1 / 2 * (μ * (x 4 * sin (x 1))))
    (1 / 2 * (μ * ν * (x 5 * sin (x 2)))) ρ (-cos (x 1)) (-(1 / 2) * (ν * cos (x 1 - x 2)))
    (49 / 5 * σa) (-(1 / 2) * (ν * (x 5 * sin (x 1 - x 2)))) (-2 * (c₁ / μ)) (-2 * (c₂ / μ))
    (-cos (x 2)) (-(1 / 2) * cos (x 1 - x 2)) (49 / 5 * σb) (1 / 2 * (x 4 * sin (x 1 - x 2)))
    (2 * (c₂ / (μ * ν))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  any_goals (rw [abs_le]; constructor <;> linarith [hρ.1, hρ.2, hμ.1, hμ.2])
  · linear_combination -e0
  · apply mul_left_cancel₀ hμ0.ne'
    linear_combination -2 * e1 - 49 / 5 * μ * ea - 2 * x 4 * d1 - 2 * (x 4 - x 5) * d2
  · apply mul_left_cancel₀ hμν0.ne'
    linear_combination -2 * e2 - 49 / 5 * (μ * ν) * eb + 2 * (x 4 - x 5) * d3

/-- **定理 4（作り直した保証）**：`WN < 1000` から新しい制御器を始めれば、候補のどの値が本当でも、
`WN` は指数関数的に減り、力は 20 N 未満、台車は中央から 0.9 m 未満にとどまる -/
theorem new_catch {φ : Par} (hφ : Cand φ) {x : ℝ → Fin 6 → ℝ} {z : ℝ → Fin 3 → ℝ}
    (hx : Motion φ x (fun t => -(toR KN *ᵥ x t) 0) z) (h0 : WN (x 0) < 1000) :
    ∀ t, 0 ≤ t → WN (x t) ≤ WN (x 0) * exp (-(1 / 10) * t) ∧ |(toR KN *ᵥ x t) 0| < 20 ∧
      |x t 0| < 9 / 10 := by
  intro t ht
  have h1 := scalar_decay (κ := 1 / 10) (c := 1000) (by norm_num)
    ((continuous_quad (toR PN)).comp_continuousOn hx.cont)
    (fun t ht => comp_deriv hx (toR PN) ht) (fun t _ => WN_nonneg (x t))
    (fun t ht hW => new_decrease hφ hW (hx.eom t ht)) h0 t ht
  have h1' : WN (x t) ≤ WN (x 0) * exp (-(1 / 10) * t) := h1
  have h2 : exp (-(1 / 10) * t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h3 : WN (x t) < 1000 := by nlinarith [WN_nonneg (x 0)]
  exact ⟨h1', (new_bounds h3).2.2.2.2.2.1, (new_bounds h3).2.2.2.2.2.2⟩

/-- 新しい範囲から始めれば、直立に近づく -/
theorem new_upright {φ : Par} (hφ : Cand φ) {x : ℝ → Fin 6 → ℝ} {z : ℝ → Fin 3 → ℝ}
    (hx : Motion φ x (fun t => -(toR KN *ᵥ x t) 0) z) (h0 : WN (x 0) < 1000) :
    Tendsto x atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ => 10 * (WN (x 0) * exp (-(1 / 10) * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(1 / 10) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa using ((tendsto_exp_atBot.comp h1).const_mul (WN (x 0))).const_mul 10
  rw [tendsto_pi_nhds]
  intro i
  have hsq : Tendsto (fun t => x t i ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hexp
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h2 := Data.V_lower (x t 0) (x t 1) (x t 2) (x t 3) (x t 4) (x t 5)
    rw [← WN_eq] at h2
    have h3 := (new_catch hφ hx h0 t ht).1
    have h4 : x t i ^ 2 ≤ x t 0 ^ 2 + x t 1 ^ 2 + x t 2 ^ 2 + x t 3 ^ 2 + x t 4 ^ 2 + x t 5 ^ 2 := by
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (x t 0), sq_nonneg (x t 1), sq_nonneg (x t 2),
        sq_nonneg (x t 3), sq_nonneg (x t 4), sq_nonneg (x t 5)]
    linarith
  have h := hsq.sqrt
  simp only [sqrt_sq_eq_abs, sqrt_zero] at h
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h

/-- **範囲の大きさ (i)**：2 本が同じ向きに 3° 以内で静止していれば、新しい範囲に入っている -/
theorem same_tilt_mem {θ : ℝ} (h : |θ| ≤ 3 * π / 180) : WN ![0, θ, θ, 0, 0, 0] < 1000 := by
  have h1 : |θ| ≤ 0.05237 := h.trans (by linarith [pi_lt_d4])
  have h2 : θ ^ 2 ≤ 0.05237 ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2
  rw [WN_eq]; simp [Data.V]; nlinarith

/-- **範囲の大きさ (ii)**：どちら向きでも、それぞれ 0.4° 以内で静止していれば、範囲に入っている -/
theorem any_tilt_mem {θ₁ θ₂ : ℝ} (h₁ : |θ₁| ≤ 0.4 * π / 180) (h₂ : |θ₂| ≤ 0.4 * π / 180) :
    WN ![0, θ₁, θ₂, 0, 0, 0] < 1000 := by
  have b1 := abs_le.mp (h₁.trans (show 0.4 * π / 180 ≤ (0.006983 : ℝ) by linarith [pi_lt_d4]))
  have b2 := abs_le.mp (h₂.trans (show 0.4 * π / 180 ≤ (0.006983 : ℝ) by linarith [pi_lt_d4]))
  have c1 : θ₁ ^ 2 ≤ 0.006983 ^ 2 := sq_le_sq' (by linarith [b1.1]) b1.2
  have c2 : θ₂ ^ 2 ≤ 0.006983 ^ 2 := sq_le_sq' (by linarith [b2.1]) b2.2
  rw [WN_eq]; simp [Data.V]; nlinarith [sq_nonneg (θ₁ + θ₂)]

end Damper
