import Damper
import RelearnData

/-! # 抵抗のある振子の検査：古い検査は通らなくなり、新しい検査に通れば直立に近づく -/

open Matrix Set Real Filter Topology Control Pendulum
open scoped Real

namespace Damper

/-- 5 個の比が、物理的に意味のある値であること -/
structure Par.Pos (φ : Par) : Prop where
  μ : 0 < φ.μ
  ν : 0 < φ.ν
  ν1 : φ.ν < 1

/-- 状態 `x` と加速度 `z` から作る、状態の時間変化率 -/
def vel (x : Fin 6 → ℝ) (z : Fin 3 → ℝ) : Fin 6 → ℝ := ![x 3, x 4, x 5, z 0, z 1, z 2]

/-! ## 力を決めれば、加速度はただ 1 つに決まる -/

/-- 加速度に掛かる行列（質量行列） -/
noncomputable def mass (φ : Par) (x : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + φ.μ, φ.μ / 2 * cos (x 1), φ.μ * φ.ν / 2 * cos (x 2);
     φ.μ / 2 * cos (x 1), φ.μ / 4, φ.μ * φ.ν / 4 * cos (x 1 - x 2);
     φ.μ * φ.ν / 2 * cos (x 2), φ.μ * φ.ν / 4 * cos (x 1 - x 2), φ.μ * φ.ν / 4]

theorem mass_inj {φ : Par} (h : φ.Pos) (x : Fin 6 → ℝ) : Function.Injective (mass φ x).mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have e0 := congrFun hz 0
  have e1 := congrFun hz 1
  have e2 := congrFun hz 2
  simp [mass, mulVec, dotProduct, Fin.sum_univ_succ] at e0 e1 e2
  have sa := sin_sq_add_cos_sq (x 1)
  have sb := sin_sq_add_cos_sq (x 2)
  -- 運動エネルギーは、速度が 0 でなければ正
  have key : z 0 ^ 2 + φ.μ * (1 - φ.ν) * ((z 0 + cos (x 1) * z 1 / 2) ^ 2 + (sin (x 1) * z 1 / 2) ^ 2)
      + φ.μ * φ.ν * ((z 0 + cos (x 1) * z 1 / 2 + cos (x 2) * z 2 / 2) ^ 2 +
        (sin (x 1) * z 1 / 2 + sin (x 2) * z 2 / 2) ^ 2) = 0 := by
    rw [cos_sub] at e1 e2
    linear_combination z 0 * e0 + z 1 * e1 + z 2 * e2 + φ.μ / 4 * z 1 ^ 2 * sa +
      φ.μ * φ.ν / 4 * z 2 ^ 2 * sb
  have m1 : 0 < φ.μ * (1 - φ.ν) := mul_pos h.μ (by linarith [h.ν1])
  have m2 : 0 < φ.μ * φ.ν := mul_pos h.μ h.ν
  have q1 := sq_nonneg (z 0)
  have q2 : 0 ≤ (z 0 + cos (x 1) * z 1 / 2) ^ 2 + (sin (x 1) * z 1 / 2) ^ 2 := by positivity
  have q3 : 0 ≤ (z 0 + cos (x 1) * z 1 / 2 + cos (x 2) * z 2 / 2) ^ 2 +
        (sin (x 1) * z 1 / 2 + sin (x 2) * z 2 / 2) ^ 2 := by positivity
  have r2 := mul_nonneg m1.le q2
  have r3 := mul_nonneg m2.le q3
  have z0 : z 0 = 0 := by nlinarith
  have k2 : (z 0 + cos (x 1) * z 1 / 2) ^ 2 + (sin (x 1) * z 1 / 2) ^ 2 = 0 := by
    have : φ.μ * (1 - φ.ν) * ((z 0 + cos (x 1) * z 1 / 2) ^ 2 + (sin (x 1) * z 1 / 2) ^ 2) = 0 := by
      linarith
    exact (mul_eq_zero.mp this).resolve_left m1.ne'
  have k3 : (z 0 + cos (x 1) * z 1 / 2 + cos (x 2) * z 2 / 2) ^ 2 +
        (sin (x 1) * z 1 / 2 + sin (x 2) * z 2 / 2) ^ 2 = 0 := by
    have : φ.μ * φ.ν * ((z 0 + cos (x 1) * z 1 / 2 + cos (x 2) * z 2 / 2) ^ 2 +
        (sin (x 1) * z 1 / 2 + sin (x 2) * z 2 / 2) ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left m2.ne'
  rw [z0] at k2 k3
  have z1 : z 1 = 0 := by
    have : z 1 ^ 2 = 0 := by linear_combination 4 * k2 - z 1 ^ 2 * sa
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  rw [z1] at k3
  have z2 : z 2 = 0 := by
    have : z 2 ^ 2 = 0 := by linear_combination 4 * k3 - z 2 ^ 2 * sb
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  ext i; fin_cases i <;> simp [z0, z1, z2]

/-- 運動方程式の右辺 -/
noncomputable def rhs (φ : Par) (x : Fin 6 → ℝ) (u : ℝ) : Fin 3 → ℝ :=
  ![φ.μ / 2 * sin (x 1) * x 4 ^ 2 + φ.μ * φ.ν / 2 * sin (x 2) * x 5 ^ 2 + φ.ρ * u,
    49 / 10 * φ.μ * sin (x 1) - φ.μ * φ.ν / 4 * sin (x 1 - x 2) * x 5 ^ 2 - φ.c₁ * x 4
      - φ.c₂ * (x 4 - x 5),
    49 / 10 * (φ.μ * φ.ν) * sin (x 2) + φ.μ * φ.ν / 4 * sin (x 1 - x 2) * x 4 ^ 2
      + φ.c₂ * (x 4 - x 5)]

theorem eom_iff (φ : Par) (x : Fin 6 → ℝ) (u : ℝ) (z : Fin 3 → ℝ) :
    EOM φ x u z ↔ (mass φ x).mulVecLin z = rhs φ x u := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> simp [mass, rhs, mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith
  · intro h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp [mass, rhs, mulVec, dotProduct, Fin.sum_univ_succ] at e0 e1 e2
    constructor <;> linarith

/-- 力を決めれば、運動方程式を満たす加速度がただ 1 つある -/
theorem eom_existsUnique {φ : Par} (h : φ.Pos) (x : Fin 6 → ℝ) (u : ℝ) : ∃! z, EOM φ x u z := by
  have hi := mass_inj h x
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hi) (rhs φ x u)
  exact ⟨z, (eom_iff φ x u z).mpr hz, fun y hy => hi (((eom_iff φ x u y).mp hy).trans hz.symm)⟩

/-- 制御則 `k` につないだ振子の、時刻 `t ≥ 0` の運動 -/
structure Loop (φ : Par) (k : (Fin 6 → ℝ) → ℝ) (x : ℝ → Fin 6 → ℝ) (z : ℝ → Fin 3 → ℝ) : Prop where
  cont : ContinuousOn x (Ici 0)
  deriv : ∀ t, 0 < t → HasDerivAt x (vel (x t) (z t)) t
  eom : ∀ t, 0 < t → EOM φ (x t) (k (x t)) (z t)

/-! ## 第 4 回の検査は、抵抗のある振子では通らない -/

/-- 第 4 回の検査を、どの振子にも使えるように書いたもの -/
def OldPasses (φ : Par) (k : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∀ y ∈ above, Vh y < 9 → ∀ z, EOM φ y (k y) z → Vh' y (vel y z) + stateCost y ≤ 0

theorem before_pos : before.Pos := by constructor <;> norm_num [before]
theorem after_pos : after.Pos := by constructor <;> norm_num [after]

/-- 抵抗がなければ、第 4 回の検査 `Passes` と同じもの -/
theorem oldPasses_before (k : (Fin 6 → ℝ) → ℝ) : OldPasses before k ↔ Passes k := by
  have e : ∀ y, vel y ![plant y (k y) 3, plant y (k y) 4, plant y (k y) 5] = plant y (k y) := by
    intro y; ext i; fin_cases i <;> rfl
  constructor
  · intro h y hy hV
    have := h y hy hV _ (before_is_plant y (k y))
    rwa [e] at this
  · intro h y hy hV z hz
    rw [(eom_existsUnique before_pos y (k y)).unique hz (before_is_plant y (k y)), e]
    exact h y hy hV

/-- 古い検査が通らない状態。2 本ともまっすぐ立っていて、小さな速度だけがある -/
noncomputable def bad (s : ℝ) : Fin 6 → ℝ := ![9153 / 481480 * s, 0, 0, 7 / 10 * s, -s, -(7 / 20) * s]

/-- この状態では、力をどう選んでも、`Vh` の減り方がコストに足りない（それどころか、増える） -/
theorem bad_increase {s u : ℝ} {z : Fin 3 → ℝ} (hs : s ≠ 0) (h : EOM after (bad s) u z) :
    0 < Vh' (bad s) (vel (bad s) z) := by
  obtain ⟨e0, e1, e2⟩ := h
  have hs2 : 0 < s ^ 2 := by positivity
  rw [Vh'_apply]
  simp [bad, after, vel, HjbCert.dU] at e0 e1 e2 ⊢
  -- `simp` が正の係数 2 / 1000 を落とすので、500 倍で合わせる
  have h2 : 0 < 500 * (221643702351 / 962960000 : ℝ) * s ^ 2 := by positivity
  refine h2.trans_eq ?_
  linear_combination (-s * (21124720477 / 24074)) * e1 +
    s * (47726404939 / 24074) * e2

/-- **定理 2（古い検査は使えない）**：抵抗が 0.05 のとき、どんな制御則も、第 4 回の検査に通らない。
どれだけ直立に近い範囲に絞っても、力の大きさに上限がなくても、通らない -/
theorem old_check_fails {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ above, ‖y‖ < ε ∧ Vh y < 9 ∧
      ∀ u z, EOM after y u z → 0 < Vh' y (vel y z) + stateCost y := by
  obtain ⟨s, hs, h1, h2⟩ : ∃ s : ℝ, 0 < s ∧ s < ε ∧ s ≤ 1 / 2 :=
    ⟨min (ε / 2) (1 / 2), by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  have ha : bad s ∈ above := ⟨by simp [bad]; positivity, by simp [bad]; positivity⟩
  refine ⟨bad s, ha, ?_, ?_, fun u z hz => ?_⟩
  · refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hs.le).mpr fun i => ?_) h1
    rw [Real.norm_eq_abs, abs_le]
    fin_cases i <;> simp [bad] <;> (constructor! <;> linarith)
  · rw [Vh_eq]
    simp [bad, HjbCert.U]
    nlinarith
  · have h3 := bad_increase hs.ne' hz
    have h4 : bad s ≠ 0 := fun h => by
      have := congrFun h 4
      simp [bad] at this
      exact hs.ne' this
    linarith [stateCost_pos ha h4]

theorem no_old_law (k : (Fin 6 → ℝ) → ℝ) : ¬ OldPasses after k := by
  intro h
  obtain ⟨y, hy, -, hV, hz⟩ := old_check_fails one_pos
  obtain ⟨z, h1, -⟩ := eom_existsUnique after_pos y (k y)
  exact absurd (h y hy hV z h1) (not_le.mpr (hz _ z h1))

/-! ## 新しい検査 -/

/-- 新しい検査に使う行列（1000 倍した整数） -/
def PN : Matrix (Fin 6) (Fin 6) ℝ :=
  !![165555, -1775123, 2667175, 154777, 56329, 359783;
     -1775123, 75671202, -97391820, -3027252, -298727, -12221373;
     2667175, -97391820, 127819092, 4279202, 651642, 16130364;
     154777, -3027252, 4279202, 229878, 70639, 597315;
     56329, -298727, 651642, 70639, 65416, 75984;
     359783, -12221373, 16130364, 597315, 75984, 2165661]

/-- 新しい検査に使う関数 -/
noncomputable def Vn (x : Fin 6 → ℝ) : ℝ := quad PN (eta x) / 1000

theorem Vn_eq (x : Fin 6 → ℝ) :
    Vn x = Cert.U (x 0) (sin (x 1)) (sin (x 2)) (x 3) (x 4) (x 5) / 1000 := by
  simp only [Vn, quad, PN, eta, mulVec, dotProduct, Fin.sum_univ_succ, Cert.U]
  simp
  ring

/-- `Vn` の勾配 -/
noncomputable def Vn' (y : Fin 6 → ℝ) : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  (1 / 1000 : ℝ) • (quadDeriv PN (eta y)).comp (eta' y)

theorem hasFDerivAt_Vn (y : Fin 6 → ℝ) : HasFDerivAt Vn (Vn' y) y := by
  have h := ((hasFDerivAt_quad PN (eta y)).comp y (hasFDerivAt_eta y)).const_mul (1 / 1000 : ℝ)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp only [Vn, Function.comp]; ring

theorem Vn'_vel (y : Fin 6 → ℝ) (z : Fin 3 → ℝ) : Vn' y (vel y z) =
    Cert.dU (y 0) (sin (y 1)) (sin (y 2)) (y 3) (y 4) (y 5)
      (cos (y 1) * y 4) (cos (y 2) * y 5) (z 0) (z 1) (z 2) / 1000 := by
  have e : eta' y (vel y z) = ![y 3, cos (y 1) * y 4, cos (y 2) * y 5, z 0, z 1, z 2] := by
    ext i; fin_cases i <;> rfl
  have h : Vn' y (vel y z) = 1 / 1000 * (eta' y (vel y z) ⬝ᵥ (PN *ᵥ eta y) +
    eta y ⬝ᵥ (PN *ᵥ eta' y (vel y z))) := rfl
  rw [h, e]
  simp only [eta, PN, mulVec, dotProduct, Fin.sum_univ_succ, Cert.dU]
  simp
  ring

/-- **新しい検査**：`Vn < 6` の範囲で、制御則 `k` の力により、`Vn` が 1 秒あたり `stateCost` 以上減ること -/
def NewPasses (φ : Par) (k : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∀ y ∈ above, Vn y < 6 → ∀ z, EOM φ y (k y) z → Vn' y (vel y z) + stateCost y ≤ 0

/-- 保証の対象にする候補：力の効き方 ±0.5 %、`μ` ±1.5 %、`μν` ±2 %、抵抗は 0.04〜0.06 -/
structure Cand (φ : Par) : Prop where
  ρ : |φ.ρ - 1| ≤ 1 / 200
  μ : |φ.μ - 2 / 5| ≤ 3 / 500
  μν : |φ.μ * φ.ν - 1 / 5| ≤ 1 / 250
  c₁ : |φ.c₁ - 1 / 20| ≤ 1 / 100
  c₂ : |φ.c₂ - 1 / 20| ≤ 1 / 100

theorem after_cand : Cand after := by constructor <;> norm_num [after]

theorem Cand.pos {φ : Par} (h : Cand φ) : φ.Pos := by
  have h1 := abs_le.mp h.μ
  have h2 := abs_le.mp h.μν
  have m : 0 < φ.μ := by linarith
  have n : 0 < φ.ν := by
    by_contra hc; push Not at hc; nlinarith
  exact ⟨m, n, by by_contra hc; push Not at hc; nlinarith⟩

/-- 比較用の制御則。1 つでも検査に通る制御則があることを示すために使う -/
noncomputable def wn (x : Fin 6 → ℝ) : ℝ :=
  -(7 * x 0 + (-403) * sin (x 1) + 476 * sin (x 2) + 11 * x 3 + (-7) * x 4 + 61 * x 5)

/-- `|θ| ≤ A`、`|w| ≤ B`、係数 `0 ≤ c ≤ C` の積 -/
theorem mul3_le {c w C W : ℝ} (h0 : 0 ≤ c) (hc : c ≤ C) (hw : |w| ≤ W) : |c * w| ≤ C * W := by
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul hc hw (abs_nonneg _) (h0.trans hc)

theorem neg_mul_abs_le {w s W S : ℝ} (hw : |w| ≤ W) (hs : |s| ≤ S) : |-(w * s)| ≤ W * S := by
  rw [abs_neg]; exact mul_abs_le hw hs

set_option maxHeartbeats 4000000 in
/-- **定理 6 の核心**：候補のどの値が本当でも、比較用の制御則は新しい検査に通る -/
theorem passes_wn {φ : Par} (hφ : Cand φ) : NewPasses φ wn := by
  intro x hx h z he
  obtain ⟨h1, h2⟩ := hx
  have ca := cos_pos_of_mem_Ioo (abs_lt.mp h1)
  have cb := cos_pos_of_mem_Ioo (abs_lt.mp h2)
  have hU : Cert.U (x 0) (sin (x 1)) (sin (x 2)) (x 3) (x 4) (x 5) < 6000 := by
    rw [Vn_eq] at h; linarith
  have ba : |sin (x 1)| ≤ 49 / 500 := by simpa using (Cert.bound_a hU).le
  have bb : |sin (x 2)| ≤ 9 / 100 := by simpa using (Cert.bound_b hU).le
  have bd : |sin (x 1) - sin (x 2)| ≤ 19 / 500 := by
    have := (Cert.bound_d hU).le
    rwa [show 1 * sin (x 1) + (-1) * sin (x 2) = sin (x 1) - sin (x 2) by ring] at this
  have bα : |x 4| ≤ 31 / 50 := by simpa using (Cert.bound_α hU).le
  have bβ : |x 5| ≤ 19 / 50 := by simpa using (Cert.bound_β hU).le
  have ka := cos_mem ca ba (m := 9951 / 10000) (by norm_num) (by norm_num)
  have kb := cos_mem cb bb (m := 9959 / 10000) (by norm_num) (by norm_num)
  have ma : 9951 / 10000 ≤ cos (x 1) := by linarith [(abs_le.mp ka).1]
  have mb : 9959 / 10000 ≤ cos (x 2) := by linarith [(abs_le.mp kb).1]
  have sa := sin_sq_add_cos_sq (x 1)
  have sb := sin_sq_add_cos_sq (x 2)
  have dcos : |cos (x 1) - cos (x 2)| ≤ 36 / 10000 := by
    have e : (cos (x 1) - cos (x 2)) * (cos (x 1) + cos (x 2)) =
      -((sin (x 1) - sin (x 2)) * (sin (x 1) + sin (x 2))) := by linear_combination sa - sb
    have h3 : |sin (x 1) + sin (x 2)| ≤ 188 / 1000 := (abs_add_le _ _).trans (by linarith)
    have h4 := mul_abs_le bd h3
    have h5 : |cos (x 1) - cos (x 2)| * (cos (x 1) + cos (x 2)) ≤ 19 / 500 * (188 / 1000) := by
      rw [← abs_of_pos (show 0 < cos (x 1) + cos (x 2) by linarith), ← abs_mul, e, abs_neg]
      exact h4
    have h6 : 1991 / 1000 ≤ cos (x 1) + cos (x 2) := by linarith
    by_contra hcon; push Not at hcon
    nlinarith
  have sd : |sin (x 1 - x 2)| ≤ 3833 / 100000 := by
    have e : sin (x 1 - x 2) = (sin (x 1) - sin (x 2)) * cos (x 2) -
        sin (x 2) * (cos (x 1) - cos (x 2)) := by rw [sin_sub]; ring
    have h3 := mul_abs_le bd (show |cos (x 2)| ≤ 1 from abs_cos_le_one _)
    have h4 := mul_abs_le bb dcos
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  have cd : 0 < cos (x 1 - x 2) := by
    rw [cos_sub]
    have h3 := (abs_le.mp (mul_abs_le ba bb)).1
    nlinarith [mul_pos ca cb]
  have kd := cos_mem cd sd (m := 1249 / 1250) (by norm_num) (by norm_num)
  have ka' : |cos (x 1) - 19951 / 20000| ≤ 49 / 20000 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp ka).1], by linarith [(abs_le.mp ka).2]⟩
  have kb' : |cos (x 2) - 19959 / 20000| ≤ 41 / 20000 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp kb).1], by linarith [(abs_le.mp kb).2]⟩
  have kd' : |cos (x 1 - x 2) - 2499 / 2500| ≤ 1 / 2500 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp kd).1], by linarith [(abs_le.mp kd).2]⟩
  obtain ⟨e0, e1, e2⟩ := he
  have hm := abs_le.mp hφ.μ
  have hn := abs_le.mp hφ.μν
  obtain ⟨n, hnn⟩ : ∃ n, n = φ.μ * φ.ν := ⟨_, rfl⟩
  rw [← hnn] at e0 e1 e2 hn
  have hν := hφ.μν
  rw [← hnn] at hν
  have m0 : 0 ≤ φ.μ / 2 := by linarith
  have m1 : φ.μ / 2 ≤ 203 / 1000 := by linarith
  have n0 : 0 ≤ n / 2 := by linarith
  have n1 : n / 2 ≤ 102 / 1000 := by linarith
  have n2 : 0 ≤ n / 4 := by linarith
  have n3 : n / 4 ≤ 51 / 1000 := by linarith
  have hk := Cert.core (x 0) (sin (x 1)) (sin (x 2)) (x 3) (x 4) (x 5) (z 0) (z 1) (z 2)
    (φ.ρ - 1) (φ.c₁ - 1 / 20) (φ.c₂ - 1 / 20) (φ.μ - 2 / 5) (φ.μ - 2 / 5)
    (n - 1 / 5) (n - 1 / 5) (n - 1 / 5)
    (φ.μ / 2 * (cos (x 1) - 19951 / 20000)) (n / 2 * (cos (x 2) - 19959 / 20000))
    (φ.μ / 2 * -(x 4 * sin (x 1))) (n / 2 * -(x 5 * sin (x 2)))
    (φ.μ / 2 * (cos (x 1) - 19951 / 20000)) (n / 4 * (cos (x 1 - x 2) - 2499 / 2500))
    (n / 4 * (x 5 * sin (x 1 - x 2))) (n / 2 * (cos (x 2) - 19959 / 20000))
    (n / 4 * (cos (x 1 - x 2) - 2499 / 2500)) (n / 4 * -(x 4 * sin (x 1 - x 2)))
    (cos (x 1) - 19951 / 20000) (cos (x 2) - 19959 / 20000)
    hφ.ρ hφ.c₁ hφ.c₂ hφ.μ hφ.μ hν hν hν
    ((mul3_le m0 m1 ka').trans (by norm_num)) ((mul3_le n0 n1 kb').trans (by norm_num))
    ((mul3_le m0 m1 (neg_mul_abs_le bα ba)).trans (by norm_num))
    ((mul3_le n0 n1 (neg_mul_abs_le bβ bb)).trans (by norm_num))
    ((mul3_le m0 m1 ka').trans (by norm_num)) ((mul3_le n2 n3 kd').trans (by norm_num))
    ((mul3_le n2 n3 (mul_abs_le bβ sd)).trans (by norm_num))
    ((mul3_le n0 n1 kb').trans (by norm_num)) ((mul3_le n2 n3 kd').trans (by norm_num))
    ((mul3_le n2 n3 (neg_mul_abs_le bα sd)).trans (by norm_num))
    ka' kb'
    (by rw [wn] at e0; linear_combination e0) (by linear_combination e1)
    (by linear_combination e2)
  have qa : 4 * (1 - cos (x 1)) ≤ 40000 / 19951 * sin (x 1) ^ 2 := by
    nlinarith [cos_le_one (x 1)]
  have qb : 4 * (1 - cos (x 2)) ≤ 40000 / 19959 * sin (x 2) ^ 2 := by
    nlinarith [cos_le_one (x 2)]
  simp only [add_sub_cancel] at hk
  rw [Vn'_vel]
  simp only [stateCost]
  linarith

/-! ## 新しい検査に通れば、直立に近づく -/

theorem Vn_zero : Vn 0 = 0 := by rw [Vn_eq]; simp [Cert.U]

theorem Vn_ge (x : Fin 6 → ℝ) : (x 0 ^ 2 + sin (x 1) ^ 2 + sin (x 2) ^ 2 + x 3 ^ 2 + x 4 ^ 2 +
    x 5 ^ 2) / 10 ≤ Vn x := by
  rw [Vn_eq]
  linarith [Cert.U_ge (x 0) (sin (x 1)) (sin (x 2)) (x 3) (x 4) (x 5)]

theorem Vn_pos {x : Fin 6 → ℝ} (hx : x ∈ above) (h : x ≠ 0) : 0 < Vn x := by
  refine lt_of_lt_of_le ?_ (Vn_ge x)
  rcases exists_ne h with h | h | h | h | h | h
  · positivity
  · have := sin_ne hx.1 h; positivity
  · have := sin_ne hx.2 h; positivity
  all_goals positivity

theorem sublevel_compact_n {c : ℝ} (hc : c < 6) : IsCompact {y | y ∈ above ∧ Vn y ≤ c} := by
  have hVc : Continuous Vn := continuous_iff_continuousAt.mpr fun y => (hasFDerivAt_Vn y).continuousAt
  have e : {y | y ∈ above ∧ Vn y ≤ c} =
      {y | |y 1| ≤ π / 2 ∧ |y 2| ≤ π / 2 ∧ Vn y ≤ c} := by
    have key : ∀ t : ℝ, |t| ≤ π / 2 → |sin t| < 1 → |t| < π / 2 := by
      intro t h1 h2
      refine lt_of_le_of_ne h1 fun h => ?_
      rcases abs_eq (by positivity) |>.mp h with h | h
      · rw [h, sin_pi_div_two, abs_one] at h2; exact lt_irrefl _ h2
      · rw [h, sin_neg, sin_pi_div_two, abs_neg, abs_one] at h2; exact lt_irrefl _ h2
    ext y
    constructor
    · rintro ⟨h, hy⟩; exact ⟨h.1.le, h.2.le, hy⟩
    · rintro ⟨h1, h2, hy⟩
      have hU : Cert.U (y 0) (sin (y 1)) (sin (y 2)) (y 3) (y 4) (y 5) < 6000 := by
        have := hy; rw [Vn_eq] at this; linarith
      have b1 := Cert.bound_a hU
      have b2 := Cert.bound_b hU
      rw [one_mul] at b1 b2
      exact ⟨⟨key _ h1 (b1.trans (by norm_num)), key _ h2 (b2.trans (by norm_num))⟩, hy⟩
  have hclosed : IsClosed {y | y ∈ above ∧ Vn y ≤ c} := by
    rw [e]
    exact (isClosed_le (continuous_apply 1).abs continuous_const).inter
      ((isClosed_le (continuous_apply 2).abs continuous_const).inter (isClosed_le hVc continuous_const))
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin 6 → ℝ)) (r := 10)).subset ?_
  rintro y ⟨hy, hV⟩
  have h := (Vn_ge y).trans (hV.trans hc.le)
  have hp := pi_lt_four
  have b : ∀ t : ℝ, t ^ 2 ≤ 90 → |t| ≤ 10 := fun t ht => abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have s1 := sq_nonneg (y 0); have s2 := sq_nonneg (sin (y 1)); have s3 := sq_nonneg (sin (y 2))
  have s4 := sq_nonneg (y 3); have s5 := sq_nonneg (y 4); have s6 := sq_nonneg (y 5)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact b (y 0) (by linarith)
  · exact hy.1.le.trans (by linarith)
  · exact hy.2.le.trans (by linarith)
  · exact b (y 3) (by linarith)
  · exact b (y 4) (by linarith)
  · exact b (y 5) (by linarith)

/-- **定理 6（新しい検査に通れば、必ず直立に近づく）**：制御則の作り方は問わない。
`Vn < 6` から始まれば、振子は範囲から出ず、台車は中央から 0.95 m 未満で、直立に近づく -/
theorem new_upright {φ : Par} (hp : φ.Pos) {k : (Fin 6 → ℝ) → ℝ} (hk : NewPasses φ k)
    {x : ℝ → Fin 6 → ℝ} {z : ℝ → Fin 3 → ℝ} (hx : Loop φ k x z) (h0 : x 0 ∈ above)
    (hV : Vn (x 0) < 6) :
    (∀ t, 0 ≤ t → x t ∈ above ∧ Vn (x t) ≤ Vn (x 0) ∧ |x t 0| < 19 / 20) ∧
      Tendsto x atTop (𝓝 0) := by
  have hq : Continuous stateCost := by unfold stateCost; fun_prop
  -- 各状態で、運動方程式を満たすただ 1 つの加速度を取り出す
  choose Z hZ hZ1 using fun y => eom_existsUnique hp y (k y)
  obtain ⟨hin, -, hlim⟩ := hjb_lyapunov (c := 6) (q := stateCost) (F := fun y => vel y (Z y))
    above_open (fun y _ => hasFDerivAt_Vn y) Vn_zero (fun y hy h => Vn_pos hy h) hq.continuousOn
    (by simp [stateCost]) (fun y hy h => stateCost_pos hy h)
    (fun y hy hy6 => by linarith [hk y hy hy6 (Z y) (hZ y)])
    (sublevel_compact_n hV) hx.cont
    (fun t ht => by rw [← hZ1 (x t) (z t) (hx.eom t ht)]; exact hx.deriv t ht) h0 hV
  refine ⟨fun t ht => ⟨(hin t ht).1, (hin t ht).2, ?_⟩, hlim⟩
  have hU : Cert.U (x t 0) (sin (x t 1)) (sin (x t 2)) (x t 3) (x t 4) (x t 5) < 6000 := by
    have := (hin t ht).2.trans_lt hV
    rw [Vn_eq] at this; linarith
  simpa using Cert.bound_p hU

/-- **範囲の大きさ (i)**：2 本が同じ角度に 1.5° 以内で静止 -/
theorem new_same_tilt {θ : ℝ} (h : |θ| ≤ 1.5 * π / 180) : Vn ![0, θ, θ, 0, 0, 0] < 6 := by
  have h1 : |sin θ| ≤ 0.026181 := abs_sin_le_abs.trans (h.trans (by linarith [pi_lt_d4]))
  have h2 : sin θ ^ 2 ≤ 0.026181 ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2
  rw [Vn_eq]; simp [Cert.U]; nlinarith

/-- **範囲の大きさ (ii)**：2 本がそれぞれ、どちら向きでも 0.2° 以内で静止 -/
theorem new_any_tilt {θ₁ θ₂ : ℝ} (h₁ : |θ₁| ≤ 0.2 * π / 180) (h₂ : |θ₂| ≤ 0.2 * π / 180) :
    Vn ![0, θ₁, θ₂, 0, 0, 0] < 6 := by
  have a1 : |sin θ₁| ≤ 0.003491 := abs_sin_le_abs.trans (h₁.trans (by linarith [pi_lt_d4]))
  have a2 : |sin θ₂| ≤ 0.003491 := abs_sin_le_abs.trans (h₂.trans (by linarith [pi_lt_d4]))
  have b1 := abs_le.mp a1
  have b2 := abs_le.mp a2
  have c1 : sin θ₁ ^ 2 ≤ 0.003491 ^ 2 := sq_le_sq' (by linarith [b1.1]) b1.2
  have c2 : sin θ₂ ^ 2 ≤ 0.003491 ^ 2 := sq_le_sq' (by linarith [b2.1]) b2.2
  rw [Vn_eq]; simp [Cert.U]; nlinarith [sq_nonneg (sin θ₁ + sin θ₂)]

end Damper
