import HjbStable
import HjbData
import Region

/-! # 二重倒立振子：線形化しない 1 本の制御則が、直立まで連れていくことの証明 -/

open Matrix Set Real Filter Topology Control
open scoped Real

namespace Pendulum

/-- 台車を 1 N で押したときに増える加速度。姿勢で変わる -/
noncomputable def push (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![0, 0, 0, (100 - 50 * cos (x 1 - x 2) ^ 2) / den x,
    (-200 * cos (x 1) + 100 * cos (x 2) * cos (x 1 - x 2)) / den x,
    (200 * cos (x 1) * cos (x 1 - x 2) - 200 * cos (x 2)) / den x]

/-- 運動方程式は、力について 1 次。姿勢については非線形のまま -/
theorem plant_affine (x : Fin 6 → ℝ) (u : ℝ) : plant x u = plant x 0 + u • push x := by
  ext i
  fin_cases i <;> simp [plant, push, num₀, num₁, num₂] <;> ring

/-- 残りコスト `V` に使う行列（1000 倍した整数） -/
def PH : Matrix (Fin 6) (Fin 6) ℝ :=
  !![118929, -140507, 557285, 90200, 33063, 123888;
     -140507, 4419872, -6482038, -292720, 71469, -1054853;
     557285, -6482038, 11812548, 773565, 77563, 1977270;
     90200, -292720, 773565, 136238, 44291, 215831;
     33063, 71469, 77563, 44291, 36046, 19890;
     123888, -1054853, 1977270, 215831, 19890, 539419]

/-- `V` の材料。角度は `sin` のまま入れる -/
noncomputable def eta (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 0, sin (x 1), sin (x 2), x 3, x 4, x 5]

/-- 直立の近くの残りコスト -/
noncomputable def Vh (x : Fin 6 → ℝ) : ℝ := quad PH (eta x) / 1000

theorem Vh_eq (x : Fin 6 → ℝ) :
    Vh x = HjbCert.U (x 0) (sin (x 1)) (sin (x 2)) (x 3) (x 4) (x 5) / 1000 := by
  simp only [Vh, quad, PH, eta, mulVec, dotProduct, Fin.sum_univ_succ, HjbCert.U]
  simp
  ring

/-- `eta` の微分 -/
noncomputable def eta' (y : Fin 6 → ℝ) : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  let e := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i
  ContinuousLinearMap.pi ![e 0, cos (y 1) • e 1, cos (y 2) • e 2, e 3, e 4, e 5]

theorem hasFDerivAt_eta (y : Fin 6 → ℝ) : HasFDerivAt eta (eta' y) y := by
  have hi : ∀ i, HasFDerivAt (fun z : Fin 6 → ℝ => z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i) y := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).hasFDerivAt
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · exact hi 0
  · exact (hi 1).sin
  · exact (hi 2).sin
  · exact hi 3
  · exact hi 4
  · exact hi 5

/-- `V` の勾配 -/
noncomputable def Vh' (y : Fin 6 → ℝ) : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  (1 / 1000 : ℝ) • (quadDeriv PH (eta y)).comp (eta' y)

theorem hasFDerivAt_Vh (y : Fin 6 → ℝ) : HasFDerivAt Vh (Vh' y) y := by
  have h := ((hasFDerivAt_quad PH (eta y)).comp y (hasFDerivAt_eta y)).const_mul (1 / 1000 : ℝ)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp only [Vh, Function.comp]; ring

theorem Vh'_apply (y z : Fin 6 → ℝ) : Vh' y z =
    HjbCert.dU (y 0) (sin (y 1)) (sin (y 2)) (y 3) (y 4) (y 5)
      (cos (y 1) * z 1) (cos (y 2) * z 2) (z 3) (z 4) (z 5) / 1000 +
    2 * ((118929) * y 0 + (-140507) * sin (y 1) + (557285) * sin (y 2) + (90200) * y 3 + (33063) * y 4 + (123888) * y 5) * (z 0 - y 3) / 1000 := by
  have e : eta' y z = ![z 0, cos (y 1) * z 1, cos (y 2) * z 2, z 3, z 4, z 5] := by
    ext i; fin_cases i <;> rfl
  have h : Vh' y z = 1 / 1000 * (eta' y z ⬝ᵥ (PH *ᵥ eta y) + eta y ⬝ᵥ (PH *ᵥ eta' y z)) := rfl
  rw [h, e]
  simp only [eta, PH, mulVec, dotProduct, Fin.sum_univ_succ, HjbCert.dU]
  simp
  ring

/-- いま払うコスト（力を除く）。直立で 0、離れるほど大きい -/
noncomputable def stateCost (x : Fin 6 → ℝ) : ℝ :=
  60 * x 0 ^ 2 + 4 * (1 - cos (x 1)) + 4 * (1 - cos (x 2)) + x 3 ^ 2 + (x 4 ^ 2 + x 5 ^ 2) / 10

/-- **制御則**：`u = -(1/2) ∇V·g` を ±20 N で止めたもの（`R = 1`）。式はこれ 1 本 -/
noncomputable def uh : (Fin 6 → ℝ) → ℝ := hjbInput Vh' push 1 20

/-- 制御則につないだ、線形化していない振子 -/
noncomputable def hjbLoop (x : Fin 6 → ℝ) : Fin 6 → ℝ := plant x (uh x)

/-- 2 本とも水平より上にある姿勢 -/
def above : Set (Fin 6 → ℝ) := {x | |x 1| < π / 2 ∧ |x 2| < π / 2}

/-- `|sin| ≤ A` で `cos > 0` なら、`cos` は `[m, 1]` に入る（`m² ≤ 1 - A²`） -/
theorem cos_mem {t A m : ℝ} (hc : 0 < cos t) (hs : |sin t| ≤ A) (hm : 0 ≤ m) (hA : m ^ 2 ≤ 1 - A ^ 2) :
    |cos t - (1 + m) / 2| ≤ (1 - m) / 2 := by
  have h1 := sin_sq_add_cos_sq t
  have h2 : sin t ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hs).1]) (abs_le.mp hs).2
  have h3 : m ≤ cos t := by
    by_contra h; push Not at h; nlinarith
  rw [abs_le]; constructor <;> linarith [cos_le_one t]

theorem mul_abs_le {w s W S : ℝ} (hw : |w| ≤ W) (hs : |s| ≤ S) : |w * s| ≤ W * S := by
  rw [abs_mul]; exact mul_le_mul hw hs (abs_nonneg _) ((abs_nonneg _).trans hw)

set_option maxHeartbeats 2000000 in
/-- **証明の核心**：`V < 9` の範囲では、制御則に従うと、`V` は払ったコスト以上に減る -/
theorem hjb_decrease {x : Fin 6 → ℝ} (hx : x ∈ above) (h : Vh x < 9) :
    Vh' x (hjbLoop x) + (stateCost x + uh x ^ 2) ≤ 0 := by
  obtain ⟨h1, h2⟩ := hx
  have ca := cos_pos_of_mem_Ioo (abs_lt.mp h1)
  have cb := cos_pos_of_mem_Ioo (abs_lt.mp h2)
  have hU : HjbCert.U (x 0) (sin (x 1)) (sin (x 2)) (x 3) (x 4) (x 5) < 9000 := by
    rw [Vh_eq] at h; linarith
  have ba : |sin (x 1)| ≤ 37 / 250 := by simpa using (HjbCert.bound_a hU).le
  have bb : |sin (x 2)| ≤ 101 / 1000 := by simpa using (HjbCert.bound_b hU).le
  have bd : |sin (x 1) - sin (x 2)| ≤ 37 / 500 := by
    have := (HjbCert.bound_d hU).le
    rwa [show 1 * sin (x 1) + (-1) * sin (x 2) = sin (x 1) - sin (x 2) by ring] at this
  have bα : |x 4| ≤ 28 / 25 := by simpa using (HjbCert.bound_α hU).le
  have bβ : |x 5| ≤ 2 / 5 := by simpa using (HjbCert.bound_β hU).le
  have bu := (HjbCert.bound_u hU).le
  have ka := cos_mem ca ba (m := 9889 / 10000) (by norm_num) (by norm_num)
  have kb := cos_mem cb bb (m := 2487 / 2500) (by norm_num) (by norm_num)
  have ma : 9889 / 10000 ≤ cos (x 1) := by linarith [(abs_le.mp ka).1]
  have mb : 2487 / 2500 ≤ cos (x 2) := by linarith [(abs_le.mp kb).1]
  -- 角度の差
  have sa := sin_sq_add_cos_sq (x 1)
  have sb := sin_sq_add_cos_sq (x 2)
  have dcos : |cos (x 1) - cos (x 2)| ≤ 93 / 10000 := by
    have e : (cos (x 1) - cos (x 2)) * (cos (x 1) + cos (x 2)) =
      -((sin (x 1) - sin (x 2)) * (sin (x 1) + sin (x 2))) := by linear_combination sa - sb
    have h3 : |sin (x 1) + sin (x 2)| ≤ 249 / 1000 := (abs_add_le _ _).trans (by linarith)
    have h4 := mul_abs_le bd h3
    have h5 : |cos (x 1) - cos (x 2)| * (cos (x 1) + cos (x 2)) ≤ 37 / 500 * (249 / 1000) := by
      rw [← abs_of_pos (show 0 < cos (x 1) + cos (x 2) by linarith), ← abs_mul, e, abs_neg]
      exact h4
    have h6 : 1983 / 1000 ≤ cos (x 1) + cos (x 2) := by linarith
    by_contra hcon; push Not at hcon
    nlinarith
  have sd : |sin (x 1 - x 2)| ≤ 1499 / 20000 := by
    have e : sin (x 1 - x 2) = (sin (x 1) - sin (x 2)) * cos (x 2) -
        sin (x 2) * (cos (x 1) - cos (x 2)) := by rw [sin_sub]; ring
    have h3 := mul_abs_le bd (show |cos (x 2)| ≤ 1 from abs_cos_le_one _)
    have h4 := mul_abs_le bb dcos
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  have cd : 0 < cos (x 1 - x 2) := by
    rw [cos_sub]
    have h3 := (abs_le.mp (mul_abs_le ba bb)).1
    nlinarith [mul_pos ca cb]
  have kd := cos_mem cd sd (m := 9971 / 10000) (by norm_num) (by norm_num)
  have ka' : |cos (x 1) - 19889 / 20000| ≤ 111 / 20000 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp ka).1], by linarith [(abs_le.mp ka).2]⟩
  have kb' : |cos (x 2) - 4987 / 5000| ≤ 13 / 5000 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp kb).1], by linarith [(abs_le.mp kb).2]⟩
  have kd' : |cos (x 1 - x 2) - 19971 / 20000| ≤ 29 / 20000 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp kd).1], by linarith [(abs_le.mp kd).2]⟩
  -- 比較用の力 `w`
  obtain ⟨w, hw⟩ : ∃ w, w = -(8 * x 0 + (-200) * sin (x 1) + 265 * sin (x 2) + 11 * x 3 +
    (-9) * x 4 + 42 * x 5) := ⟨_, rfl⟩
  have hw20 : |w| ≤ 20 := by rw [hw, abs_neg]; exact bu
  -- HJB の最小化：制御則は `w` より良い
  have hmin := hjbInput_min (V' := Vh') (f₀ := fun y => plant y 0) (g := push) (R := 1) one_pos x hw20
  simp only [← plant_affine, one_mul] at hmin
  -- `w` を使っても、`V` は払ったコスト以上に減る
  have hcomp : Vh' x (plant x w) + (stateCost x + w ^ 2) ≤ 0 := by
    obtain ⟨e0, e1, e2⟩ := plant_eom x w (den_pos x).ne'
    have hk := HjbCert.core (x 0) (sin (x 1)) (sin (x 2)) (x 3) (x 4) (x 5)
      (plant x w 3) (plant x w 4) (plant x w 5)
      (cos (x 1) - 19889 / 20000) (cos (x 2) - 4987 / 5000) (x 4 * sin (x 1)) (x 5 * sin (x 2))
      (cos (x 1) - 19889 / 20000) (cos (x 1 - x 2) - 19971 / 20000) (x 5 * sin (x 1 - x 2))
      (cos (x 2) - 4987 / 5000) (cos (x 1 - x 2) - 19971 / 20000) (x 4 * sin (x 1 - x 2))
      (cos (x 1) - 19889 / 20000) (cos (x 2) - 4987 / 5000)
      ka' kb'
      ((mul_abs_le bα ba).trans (by norm_num)) ((mul_abs_le bβ bb).trans (by norm_num))
      ka' kd'
      ((mul_abs_le bβ sd).trans (by norm_num)) kb'
      kd' ((mul_abs_le bα sd).trans (by norm_num))
      ka' kb'
      (by rw [hw] at e0 ⊢; linear_combination -e0) (by linear_combination -e1)
      (by linear_combination -e2)
    have p0 : plant x w 0 = x 3 := rfl
    have p1 : plant x w 1 = x 4 := rfl
    have p2 : plant x w 2 = x 5 := rfl
    rw [Vh'_apply, p0, p1, p2]
    -- 角度のコスト `4(1 - cos)` は、`sin²` の項で上から押さえられる
    have qa : 4 * (1 - cos (x 1)) ≤ 40000 / 19889 * sin (x 1) ^ 2 := by
      nlinarith [cos_le_one (x 1)]
    have qb : 4 * (1 - cos (x 2)) ≤ 10000 / 4987 * sin (x 2) ^ 2 := by
      nlinarith [cos_le_one (x 2)]
    simp only [add_sub_cancel] at hk
    simp only [stateCost]
    have hw2 : w ^ 2 = (8 * x 0 + (-200) * sin (x 1) + 265 * sin (x 2) + 11 * x 3 +
      (-9) * x 4 + 42 * x 5) ^ 2 := by rw [hw]; ring
    rw [hw2]
    linarith
  show Vh' x (plant x (uh x)) + (stateCost x + uh x ^ 2) ≤ 0
  have hmin' : Vh' x (plant x (uh x)) + uh x ^ 2 ≤ Vh' x (plant x w) + w ^ 2 := hmin
  linarith

/-! ## 結論 -/

theorem above_open : IsOpen above := by
  have h1 : Continuous fun x : Fin 6 → ℝ => |x 1| := (continuous_apply 1).abs
  have h2 : Continuous fun x : Fin 6 → ℝ => |x 2| := (continuous_apply 2).abs
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

theorem Vh_zero : Vh 0 = 0 := by rw [Vh_eq]; simp [HjbCert.U]

theorem Vh_ge (x : Fin 6 → ℝ) : (x 0 ^ 2 + sin (x 1) ^ 2 + sin (x 2) ^ 2 + x 3 ^ 2 + x 4 ^ 2 +
    x 5 ^ 2) / 10 ≤ Vh x := by
  rw [Vh_eq]
  linarith [HjbCert.U_ge (x 0) (sin (x 1)) (sin (x 2)) (x 3) (x 4) (x 5)]

/-- 水平より上なら、`sin θ = 0` は `θ = 0` だけ -/
theorem sin_ne {t : ℝ} (h : |t| < π / 2) (h0 : t ≠ 0) : 0 < sin t ^ 2 := by
  have := abs_lt.mp h
  have : sin t ≠ 0 := fun hs => h0
    ((sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp hs)
  positivity

theorem exists_ne {x : Fin 6 → ℝ} (h : x ≠ 0) :
    x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 ∨ x 4 ≠ 0 ∨ x 5 ≠ 0 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hc
  exact h (by ext i; fin_cases i <;> assumption)

theorem Vh_pos {x : Fin 6 → ℝ} (hx : x ∈ above) (h : x ≠ 0) : 0 < Vh x := by
  refine lt_of_lt_of_le ?_ (Vh_ge x)
  rcases exists_ne h with h | h | h | h | h | h
  · positivity
  · have := sin_ne hx.1 h; positivity
  · have := sin_ne hx.2 h; positivity
  all_goals positivity

theorem cos_lt_one {t : ℝ} (h : |t| < π / 2) (h0 : t ≠ 0) : 0 < 1 - cos t := by
  have := sin_ne h h0
  nlinarith [sin_sq_add_cos_sq t, cos_pos_of_mem_Ioo (abs_lt.mp h), cos_le_one t]

theorem stateCost_pos {x : Fin 6 → ℝ} (hx : x ∈ above) (h : x ≠ 0) : 0 < stateCost x := by
  have c1 : 0 ≤ 1 - cos (x 1) := by linarith [cos_le_one (x 1)]
  have c2 : 0 ≤ 1 - cos (x 2) := by linarith [cos_le_one (x 2)]
  unfold stateCost
  rcases exists_ne h with h | h | h | h | h | h
  · positivity
  · have := cos_lt_one hx.1 h; positivity
  · have := cos_lt_one hx.2 h; positivity
  all_goals positivity

/-- `V` が 9 未満の値以下になる範囲は、有界で閉じている -/
theorem sublevel_compact {c : ℝ} (hc : c < 9) : IsCompact {y | y ∈ above ∧ Vh y ≤ c} := by
  have hVc : Continuous Vh := continuous_iff_continuousAt.mpr fun y => (hasFDerivAt_Vh y).continuousAt
  -- 境界（真横）を含めても同じ集合になるので、閉じている
  have e : {y | y ∈ above ∧ Vh y ≤ c} =
      {y | |y 1| ≤ π / 2 ∧ |y 2| ≤ π / 2 ∧ Vh y ≤ c} := by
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
      have hU : HjbCert.U (y 0) (sin (y 1)) (sin (y 2)) (y 3) (y 4) (y 5) < 9000 := by
        have := hy; rw [Vh_eq] at this; linarith
      have b1 := HjbCert.bound_a hU
      have b2 := HjbCert.bound_b hU
      rw [one_mul] at b1 b2
      exact ⟨⟨key _ h1 (b1.trans (by norm_num)), key _ h2 (b2.trans (by norm_num))⟩, hy⟩
  have hclosed : IsClosed {y | y ∈ above ∧ Vh y ≤ c} := by
    rw [e]
    exact (isClosed_le (continuous_apply 1).abs continuous_const).inter
      ((isClosed_le (continuous_apply 2).abs continuous_const).inter (isClosed_le hVc continuous_const))
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin 6 → ℝ)) (r := 10)).subset ?_
  rintro y ⟨hy, hV⟩
  have h := (Vh_ge y).trans (hV.trans hc.le)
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

/-- **`Vh` から作った制御則 `uh` の場合**：`V < 9` から始めれば、線形化していない振子は、1 本の制御則だけで
直立に近づく。`V` は減り続け、力は 20 N 以下、台車は中央から 0.95 m 未満にとどまる -/
theorem hjb_upright {x : ℝ → Fin 6 → ℝ} (hx : IsSolution hjbLoop x) (h0 : x 0 ∈ above)
    (hV : Vh (x 0) < 9) :
    (∀ t, 0 ≤ t → Vh (x t) ≤ Vh (x 0) ∧ |uh (x t)| ≤ 20 ∧ |x t 0| < 19 / 20) ∧
      AntitoneOn (fun t => Vh (x t)) (Ici 0) ∧ Tendsto x atTop (𝓝 0) := by
  have hq : Continuous stateCost := by unfold stateCost; fun_prop
  obtain ⟨hin, hanti, hlim⟩ := hjb_lyapunov (c := 9) (q := stateCost) above_open
    (fun y _ => hasFDerivAt_Vh y) Vh_zero (fun y hy h => Vh_pos hy h) hq.continuousOn
    (by simp [stateCost]) (fun y hy h => stateCost_pos hy h)
    (fun y hy hy9 => by nlinarith [hjb_decrease hy hy9, sq_nonneg (uh y)])
    (sublevel_compact hV) hx.cont hx.deriv h0 hV
  refine ⟨fun t ht => ⟨(hin t ht).2, abs_hjbInput_le (by norm_num) _, ?_⟩, hanti, hlim⟩
  have hU : HjbCert.U (x t 0) (sin (x t 1)) (sin (x t 2)) (x t 3) (x t 4) (x t 5) < 9000 := by
    have := (hin t ht).2.trans_lt hV
    rw [Vh_eq] at this; linarith
  simpa using HjbCert.bound_p hU

/-- 直立に戻すまでに払うコストの合計は、最初の `V` を超えない -/
theorem hjb_upright_cost {x : ℝ → Fin 6 → ℝ} (hx : IsSolution hjbLoop x) (h0 : x 0 ∈ above)
    (hV : Vh (x 0) < 9) {J : ℝ → ℝ} (hJ0 : J 0 = 0) (hJc : ContinuousOn J (Ici 0))
    (hJ : ∀ t, 0 < t → HasDerivAt J (stateCost (x t) + uh (x t) ^ 2) t) {T : ℝ} (hT : 0 ≤ T) :
    J T ≤ Vh (x 0) := by
  have hq : Continuous stateCost := by unfold stateCost; fun_prop
  have hin := (hjb_lyapunov (c := 9) (q := stateCost) above_open
    (fun y _ => hasFDerivAt_Vh y) Vh_zero (fun y hy h => Vh_pos hy h) hq.continuousOn
    (by simp [stateCost]) (fun y hy h => stateCost_pos hy h)
    (fun y hy hy9 => by nlinarith [hjb_decrease hy hy9, sq_nonneg (uh y)])
    (sublevel_compact hV) hx.cont hx.deriv h0 hV).1
  refine hjb_cost_le (V' := Vh') (F := hjbLoop) (L := fun y => stateCost y + uh y ^ 2)
    (fun y _ => hasFDerivAt_Vh y) (fun y _ => ?_)
    (fun y hy hy9 => hjb_decrease hy (hy9.trans_lt hV)) hx.cont hx.deriv hin hJ0 hJc hJ hT
  exact le_trans (by positivity) (Vh_ge y)

/-- どんな姿勢から始めても、時刻 `s` に `V < 9` に入れば、そのあとは
同じ制御則のまま直立に近づく -/
theorem hjb_reach {x : ℝ → Fin 6 → ℝ} {s : ℝ} (hx : IsSolution hjbLoop fun t => x (s + t))
    (h0 : x s ∈ above) (hV : Vh (x s) < 9) : Tendsto x atTop (𝓝 0) := by
  have h := (hjb_upright hx (by simpa using h0) (by simpa using hV)).2.2.comp
    (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
  refine h.congr fun t => ?_
  simp

/-- `V` は、コスト `r(x) + u²`（`r ≥ stateCost`）の HJB 方程式をちょうど満たす -/
theorem hjb_exact {x : Fin 6 → ℝ} (hx : x ∈ above) (h : Vh x < 9) :
    ∃ r, stateCost x ≤ r ∧ Vh' x (plant x (uh x)) + (r + uh x ^ 2) = 0 ∧
      ∀ w, |w| ≤ 20 → 0 ≤ Vh' x (plant x w) + (r + w ^ 2) := by
  refine ⟨-(Vh' x (plant x (uh x)) + uh x ^ 2), ?_, by ring, fun w hw => ?_⟩
  · have := hjb_decrease hx h
    simp only [hjbLoop] at this; linarith
  · have hmin := hjbInput_min (V' := Vh') (f₀ := fun y => plant y 0) (g := push) (R := 1) one_pos x hw
    simp only [← plant_affine, one_mul] at hmin
    have hmin' : Vh' x (plant x (uh x)) + uh x ^ 2 ≤ Vh' x (plant x w) + w ^ 2 := hmin
    linarith

/-! ## どんな制御則にも使える検査 -/

/-- **検査**：制御則 `k` の力で、`Vh` が 1 秒あたり `stateCost` 以上減ること。力について 1 次の不等式 -/
def Passes (k : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∀ y ∈ above, Vh y < 9 → Vh' y (plant y (k y)) + stateCost y ≤ 0

/-- 検査に通る制御則は、実際にある（`Vh` から HJB の最小化で作った `uh`） -/
theorem passes_uh : Passes uh := fun y hy h => by
  have h1 := hjb_decrease hy h
  have h2 : Vh' y (plant y (uh y)) + (stateCost y + uh y ^ 2) ≤ 0 := h1
  linarith [sq_nonneg (uh y)]

/-- **定理 3（検査に通れば、必ず直立に近づく）**：制御則 `k` の作り方は問わない。検査に通り、
`Vh < 9` から始まれば、線形化していない振子は範囲から出ず、直立に近づく -/
theorem passes_upright {k : (Fin 6 → ℝ) → ℝ} (hk : Passes k) {x : ℝ → Fin 6 → ℝ}
    (hx : IsSolution (fun y => plant y (k y)) x) (h0 : x 0 ∈ above) (hV : Vh (x 0) < 9) :
    (∀ t, 0 ≤ t → x t ∈ above ∧ Vh (x t) ≤ Vh (x 0) ∧ |x t 0| < 19 / 20) ∧
      Tendsto x atTop (𝓝 0) := by
  have hq : Continuous stateCost := by unfold stateCost; fun_prop
  obtain ⟨hin, -, hlim⟩ := hjb_lyapunov (c := 9) (q := stateCost) above_open
    (fun y _ => hasFDerivAt_Vh y) Vh_zero (fun y hy h => Vh_pos hy h) hq.continuousOn
    (by simp [stateCost]) (fun y hy h => stateCost_pos hy h)
    (fun y hy hy9 => by linarith [hk y hy hy9])
    (sublevel_compact hV) hx.cont hx.deriv h0 hV
  refine ⟨fun t ht => ⟨(hin t ht).1, (hin t ht).2, ?_⟩, hlim⟩
  have hU : HjbCert.U (x t 0) (sin (x t 1)) (sin (x t 2)) (x t 3) (x t 4) (x t 5) < 9000 := by
    have := (hin t ht).2.trans_lt hV
    rw [Vh_eq] at this; linarith
  simpa using HjbCert.bound_p hU

/-- **振り上げとのつながり**：どんな姿勢から始めても、時刻 `s` に範囲へ入れば、同じ制御則のまま直立に近づく -/
theorem passes_reach {k : (Fin 6 → ℝ) → ℝ} (hk : Passes k) {x : ℝ → Fin 6 → ℝ} {s : ℝ}
    (hx : IsSolution (fun y => plant y (k y)) fun t => x (s + t)) (h0 : x s ∈ above)
    (hV : Vh (x s) < 9) : Tendsto x atTop (𝓝 0) := by
  have h := (passes_upright hk hx (by simpa using h0) (by simpa using hV)).2.comp
    (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
  exact h.congr fun t => by simp

/-- **範囲の大きさ (i)**：2 本が同じ角度に 3° 以内で静止 -/
theorem hjb_same_tilt {θ : ℝ} (h : |θ| ≤ 3 * π / 180) : Vh ![0, θ, θ, 0, 0, 0] < 9 := by
  have h1 : |sin θ| ≤ 0.05237 := abs_sin_le_abs.trans (h.trans (by linarith [pi_lt_d4]))
  have h2 : sin θ ^ 2 ≤ 0.05237 ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2
  rw [Vh_eq]; simp [HjbCert.U]; nlinarith

/-- **範囲の大きさ (ii)**：2 本がそれぞれ、どちら向きでも 1° 以内で静止 -/
theorem hjb_any_tilt {θ₁ θ₂ : ℝ} (h₁ : |θ₁| ≤ 1 * π / 180) (h₂ : |θ₂| ≤ 1 * π / 180) :
    Vh ![0, θ₁, θ₂, 0, 0, 0] < 9 := by
  have a1 : |sin θ₁| ≤ 0.017454 := abs_sin_le_abs.trans (h₁.trans (by linarith [pi_lt_d4]))
  have a2 : |sin θ₂| ≤ 0.017454 := abs_sin_le_abs.trans (h₂.trans (by linarith [pi_lt_d4]))
  have b1 := abs_le.mp a1
  have b2 := abs_le.mp a2
  have c1 : sin θ₁ ^ 2 ≤ 0.017454 ^ 2 := sq_le_sq' (by linarith [b1.1]) b1.2
  have c2 : sin θ₂ ^ 2 ≤ 0.017454 ^ 2 := sq_le_sq' (by linarith [b2.1]) b2.2
  rw [Vh_eq]; simp [HjbCert.U]; nlinarith [sq_nonneg (sin θ₁ + sin θ₂)]

end Pendulum
