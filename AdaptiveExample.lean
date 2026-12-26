import AdaptiveMain

/-! # 具体例：質量と力が ±15 % ずれた二重倒立振子が、学びながら立ち続ける -/

open Matrix Filter Topology

namespace Adaptive

/-! ## 具体例：監督器を動かし始められる初期状態がある -/

/-- 静止した振子の 2 つの角度から決める、フィルタの初期値 -/
noncomputable def z0 (θ₁ θ₂ : ℝ) : Fin 8 → ℝ :=
  θ₁ • ![1 / 125, 163 / 500, 903 / 1000, -(3989 / 1000), 43 / 500, 3493 / 1000, 0, 0]
    + θ₂ • ![-(1 / 1000), -(17 / 1000), 11 / 250, 357 / 200, 921 / 1000, -(409 / 125), 0, 0]

/-- 初期の推定誤差の上限（位置と速度） -/
noncomputable def a₀ : Fin 3 → ℝ := ![27 / 1000000, 26 / 100000, 22 / 100000]
noncomputable def b₀ : Fin 3 → ℝ := ![86 / 100000, 105 / 10000, 88 / 10000]

theorem two_term {θ₁ θ₂ c₁ c₂ B₁ B₂ : ℝ} (h₁ : |θ₁| ≤ 1 / 120) (h₂ : |θ₂| ≤ 1 / 120)
    (hc₁ : |c₁| ≤ B₁) (hc₂ : |c₂| ≤ B₂) : |θ₁ * c₁ + θ₂ * c₂| ≤ (B₁ + B₂) / 120 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h3 := mul_le_mul h₁ hc₁ (abs_nonneg _) (by norm_num)
  have h4 := mul_le_mul h₂ hc₂ (abs_nonneg _) (by norm_num)
  linarith

theorem init_err {p : Fin 3 → ℝ} (hp : p ∈ Box) {θ₁ θ₂ : ℝ} (h₁ : |θ₁| ≤ 1 / 120)
    (h₂ : |θ₂| ≤ 1 / 120) (i : Fin 3) :
    |axis (![0, 0, θ₁, 0, θ₂, 0] - est p (z0 θ₁ θ₂)) i 0| ≤ a₀ i ∧
      |axis (![0, 0, θ₁, 0, θ₂, 0] - est p (z0 θ₁ θ₂)) i 1| ≤ b₀ i := by
  have q1 := hp 1
  have q2 := hp 2
  norm_num [lo, hi] at q1 q2
  have fin := fun {c₁ c₂ B₁ B₂ : ℝ} (hc₁ : |c₁| ≤ B₁) (hc₂ : |c₂| ≤ B₂) =>
    two_term h₁ h₂ hc₁ hc₂
  fin_cases i
  · constructor
    · have e : axis (![0, 0, θ₁, 0, θ₂, 0] - est p (z0 θ₁ θ₂)) 0 0
          = θ₁ * ((-1 / 125) + (5792927 / 312500000) * p 1 + (0) * p 2)
            + θ₂ * ((1 / 1000) + (-79331 / 62500000) * p 1 + (0) * p 2) := by
        simp [axis, est, X, z0, toR, Data.X0, Data.X1, Data.X2, Data.X3, mulVec, dotProduct,
          Fin.sum_univ_succ, Matrix.add_apply]
        ring
      refine (e ▸ fin (B₁ := 2533 / 1000000) (B₂ := 627 / 1000000)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
      norm_num [a₀, b₀]
    · have e : axis (![0, 0, θ₁, 0, θ₂, 0] - est p (z0 θ₁ θ₂)) 0 1
          = θ₁ * ((-163 / 500) + (1939567 / 2500000) * p 1 + (0) * p 2)
            + θ₂ * ((17 / 1000) + (-9947 / 250000) * p 1 + (0) * p 2) := by
        simp [axis, est, X, z0, toR, Data.X0, Data.X1, Data.X2, Data.X3, mulVec, dotProduct,
          Fin.sum_univ_succ, Matrix.add_apply]
        ring
      refine (e ▸ fin (B₁ := 97133 / 1000000) (B₂ := 329 / 62500)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
      norm_num [a₀, b₀]
  · constructor
    · have e : axis (![0, 0, θ₁, 0, θ₂, 0] - est p (z0 θ₁ θ₂)) 1 0
          = θ₁ * ((15932949 / 156250000) + (-5792927 / 156250000) * p 1 + (-3284813 / 78125000) * p 2)
            + θ₂ * ((-3127549 / 39062500) + (79331 / 31250000) * p 1 + (6031851 / 156250000) * p 2) := by
        simp [axis, est, X, z0, toR, Data.X0, Data.X1, Data.X2, Data.X3, mulVec, dotProduct,
          Fin.sum_univ_succ, Matrix.add_apply]
        ring
      refine (e ▸ fin (B₁ := 2287 / 125000) (B₂ := 12533 / 1000000)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
      norm_num [a₀, b₀]
    · have e : axis (![0, 0, θ₁, 0, θ₂, 0] - est p (z0 θ₁ θ₂)) 1 1
          = θ₁ * ((2590537 / 625000) + (-1939567 / 1250000) * p 1 + (-2134391 / 1250000) * p 2)
            + θ₂ * ((-4131421 / 1250000) + (9947 / 125000) * p 1 + (1999641 / 1250000) * p 2) := by
        simp [axis, est, X, z0, toR, Data.X0, Data.X1, Data.X2, Data.X3, mulVec, dotProduct,
          Fin.sum_univ_succ, Matrix.add_apply]
        ring
      refine (e ▸ fin (B₁ := 366563 / 500000) (B₂ := 6427 / 12500)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
      norm_num [a₀, b₀]
  · constructor
    · have e : axis (![0, 0, θ₁, 0, θ₂, 0] - est p (z0 θ₁ θ₂)) 2 0
          = θ₁ * ((-43 / 500) + (0) * p 1 + (3284813 / 78125000) * p 2)
            + θ₂ * ((79 / 1000) + (0) * p 1 + (-6031851 / 156250000) * p 2) := by
        simp [axis, est, X, z0, toR, Data.X0, Data.X1, Data.X2, Data.X3, mulVec, dotProduct,
          Fin.sum_univ_succ, Matrix.add_apply]
        ring
      refine (e ▸ fin (B₁ := 13263 / 1000000) (B₂ := 12217 / 1000000)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
      norm_num [a₀, b₀]
    · have e : axis (![0, 0, θ₁, 0, θ₂, 0] - est p (z0 θ₁ θ₂)) 2 1
          = θ₁ * ((-3493 / 1000) + (0) * p 1 + (2134391 / 1250000) * p 2)
            + θ₂ * ((409 / 125) + (0) * p 1 + (-1999641 / 1250000) * p 2) := by
        simp [axis, est, X, z0, toR, Data.X0, Data.X1, Data.X2, Data.X3, mulVec, dotProduct,
          Fin.sum_univ_succ, Matrix.add_apply]
        ring
      refine (e ▸ fin (B₁ := 134751 / 250000) (B₂ := 252249 / 500000)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
      norm_num [a₀, b₀]

/-- 不変な球の半径。推定誤差が小さくなるにつれて増えなくなる -/
noncomputable def rad (j : ℕ) : ℝ := 157 / 25 + 107 / 100 * (4 - (2 * j + 4) * (1 / 2) ^ j)

theorem rad_succ (j : ℕ) : rad (j + 1) = rad j + 107 / 100 * ((j + 1) * (1 / 2) ^ j) := by
  simp only [rad, pow_succ]; push_cast; ring

theorem rad_pos (j : ℕ) : 0 < rad j := by
  induction j with
  | zero => norm_num [rad]
  | succ j ih => rw [rad_succ]; positivity

theorem rad_le (j : ℕ) : rad j ≤ 11 := by
  have : 0 ≤ (2 * (j : ℝ) + 4) * (1 / 2) ^ j := by positivity
  unfold rad; linarith

/-- 二次形式の三角不等式 -/
theorem V_add {v w : Fin 8 → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hv : V v ≤ A ^ 2)
    (hw : V w ≤ B ^ 2) : V (v + w) ≤ (A + B) ^ 2 := by
  have h := qf_add_le P_symm V_nonneg v w (div_pos hB hA)
  change V _ ≤ (1 + B / A) * V v + (1 + 1 / (B / A)) * V w at h
  have h1 : (1 + B / A) * V v ≤ (1 + B / A) * A ^ 2 := by gcongr
  have h2 : (1 + 1 / (B / A)) * V w ≤ (1 + 1 / (B / A)) * B ^ 2 := by gcongr
  have e : (1 + B / A) * A ^ 2 + (1 + 1 / (B / A)) * B ^ 2 = (A + B) ^ 2 := by field_simp; ring
  linarith

/-- 推定誤差の上限を 1 つの式で抑える -/
theorem eta_le (k : ℕ) (i : Fin 3) :
    eta a₀ b₀ k i ≤ ((k + 1) * (1 / 2) ^ k) * (a₀ i + b₀ i / 25) := by
  have ha : 0 ≤ a₀ i := by fin_cases i <;> norm_num [a₀]
  have hb : 0 ≤ b₀ i := by fin_cases i <;> norm_num [b₀]
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : |1 - (k : ℝ)| ≤ k + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have e0 : (N ^ k) 0 0 = (1 / 2) ^ k * (1 - k) := by rw [N_pow]; simp
  have e1 : (N ^ k) 0 1 = (1 / 2) ^ k * (k / 25) := by rw [N_pow]; simp
  rw [eta, e0, e1, abs_mul, abs_mul, abs_of_pos hp, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / 25)]
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 ha) hp.le
  have h3 : (1 / 2 : ℝ) ^ k * (k / 25 * b₀ i) ≤ (1 / 2 : ℝ) ^ k * ((k + 1) / 25 * b₀ i) := by gcongr; linarith
  linarith

/-- 推定誤差が閉ループに与える影響 -/
theorem err_V {k : ℕ} {e : Fin 3 → ℝ} (he : e ∈ errSet a₀ b₀ k) :
    V ![e 0, 25 / 2 * e 0, e 1, 25 / 2 * e 1, e 2, 25 / 2 * e 2, 0, 0]
      ≤ (107 / 100 * ((k + 1) * (1 / 2) ^ k)) ^ 2 := by
  set g : ℝ := (k + 1) * (1 / 2) ^ k with hg
  have hg0 : 0 ≤ g := by positivity
  have hm : ∀ i, |e i| ≤ g * (a₀ i + b₀ i / 25) := fun i => (he i).trans (eta_le k i)
  have m0 := hm 0
  have m1 := hm 1
  have m2 := hm 2
  norm_num [a₀, b₀] at m0 m1 m2
  have eq : V ![e 0, 25 / 2 * e 0, e 1, 25 / 2 * e 1, e 2, 25 / 2 * e 2, 0, 0]
      = 458715 / 4 * (e 0 * e 0) + 425935 / 2 * (e 1 * e 1) + 7655409 / 4 * (e 2 * e 2)
        - 62600 * (e 0 * e 1) + 1375855 / 2 * (e 0 * e 2) - 948809 * (e 1 * e 2) := by
    simp [V, qf, toR, Data.P, mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have mul : ∀ {s t S T : ℝ}, |s| ≤ g * S → |t| ≤ g * T → |s * t| ≤ g ^ 2 * (S * T) := by
    intro s t S T hs ht
    rw [abs_mul]
    calc |s| * |t| ≤ (g * S) * (g * T) :=
          mul_le_mul hs ht (abs_nonneg _) ((abs_nonneg _).trans hs)
      _ = g ^ 2 * (S * T) := by ring
  have t00 := (abs_le.mp (mul m0 m0)).2
  have t11 := (abs_le.mp (mul m1 m1)).2
  have t22 := (abs_le.mp (mul m2 m2)).2
  have t01 := (abs_le.mp (mul m0 m1)).1
  have t02 := (abs_le.mp (mul m0 m2)).2
  have t12 := (abs_le.mp (mul m1 m2)).1
  rw [eq]
  nlinarith [sq_nonneg g]

theorem init_V {θ₁ θ₂ : ℝ} (h₁ : |θ₁| ≤ 1 / 120) (h₂ : |θ₂| ≤ 1 / 120) :
    V (z0 θ₁ θ₂) ≤ rad 0 ^ 2 := by
  have eq : V (z0 θ₁ θ₂) = 51524651347 / 500000 * (θ₁ * θ₁) - 67041390223 / 250000 * (θ₁ * θ₂)
      + 38989153263 / 200000 * (θ₂ * θ₂) := by
    simp [V, qf, toR, Data.P, z0, mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have mul : ∀ {s t : ℝ}, |s| ≤ 1 / 120 → |t| ≤ 1 / 120 → |s * t| ≤ 1 / 14400 := by
    intro s t hs ht
    rw [abs_mul]
    exact (mul_le_mul hs ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have t1 := (abs_le.mp (mul h₁ h₁)).2
  have t2 := (abs_le.mp (mul h₂ h₂)).2
  have t3 := (abs_le.mp (mul h₁ h₂)).1
  rw [eq]
  norm_num [rad]
  linarith

/-- 最初の計画：補正なし、管は半径 `rad j` の球 -/
noncomputable def plan0 : Plan (Fin 8 → ℝ) ℝ := ⟨fun _ => 0, fun j => {z | V z ≤ rad j ^ 2}⟩

/-- **最初の計画は検査に通る**：静止状態で、2 本の傾きがそれぞれ 1/120 rad（約 0.48°）以内なら、
傾きの向きの組み合わせによらない -/
theorem plan0_valid {θ₁ θ₂ : ℝ} (h₁ : |θ₁| ≤ 1 / 120) (h₂ : |θ₂| ≤ 1 / 120) :
    Valid step (errSet a₀ b₀) SafeP 0 Box (z0 θ₁ θ₂) plan0 where
  start := init_V h₁ h₂
  safe j z hz := term_safe (by
    have h1 : V z ≤ rad j ^ 2 := hz
    have h2 := rad_le j
    have h3 := rad_pos j
    change V z ≤ 126
    nlinarith)
  next j z hz p hp e he := by
    rw [zero_add] at he
    have h1 : V (F p *ᵥ z) ≤ rad j ^ 2 := by
      have h2 := robust_contract hp z
      have h3 : V z ≤ rad j ^ 2 := hz
      have h4 := V_nonneg z
      linarith
    have h5 := V_add (rad_pos j) (B := 107 / 100 * ((j + 1) * (1 / 2) ^ j)) (by positivity) h1
      (err_V he)
    have e0 : step p e z 0 = F p *ᵥ z
        + ![e 0, 25 / 2 * e 0, e 1, 25 / 2 * e 1, e 2, 25 / 2 * e 2, 0, 0] := by
      rw [step]; congr 1; ext i; fin_cases i <;> simp
    change V (step p e z 0) ≤ rad (j + 1) ^ 2
    rw [e0, rad_succ]
    exact h5

/-- **具体例**：台車の質量、2 本の振子の質量、モータの力が、それぞれ公称値から ±15 % 以内で
ずれているとする。静止状態で傾きが 1/120 rad 以内なら、学習器 `prop` が何を提案しても、
20 ms ごとのどの制御時刻でも、力の指令値は 20 N 以内、台車は ±1.001 m 以内、角度は ±0.201 rad 以内にとどまる。
さらに、コスト `J` の条件を満たす提案だけを採用すれば、直立に戻る。 -/
theorem uncertain_pendulum {M m₁ m₂ ρ θ₁ θ₂ : ℝ} (hM : |M - 1| ≤ 0.15)
    (hm₁ : |m₁ - 0.2| ≤ 0.15 * 0.2) (hm₂ : |m₂ - 0.2| ≤ 0.15 * 0.2) (hρ : |ρ - 1| ≤ 0.15)
    (h₁ : |θ₁| ≤ 1 / 120) (h₂ : |θ₂| ≤ 1 / 120)
    {x : ℕ → Fin 6 → ℝ} {z : ℕ → Fin 8 → ℝ} {π prop : ℕ → Plan (Fin 8 → ℝ) ℝ} {extra : ℕ → Prop}
    (hx0 : x 0 = ![0, 0, θ₁, 0, θ₂, 0]) (hz0 : z 0 = z0 θ₁ θ₂) (hπ0 : π 0 = plan0)
    (hrun : Run ![ρ / M, (m₁ + m₂) / M, (m₁ + m₂) / m₁] x z fun k => Kz (z k) + (π k).c 0)
    (hnext : ∀ k, π (k + 1) = supervise
      (Valid step (errSet a₀ b₀) SafeP (k + 1) (ident Box x z (eta a₀ b₀) (k + 1)) (z (k + 1))
        (prop (k + 1)) ∧ extra k) (prop (k + 1)) (π k)) :
    (∀ k, |Kz (z k) + (π k).c 0| ≤ 20 ∧ |x k 0| ≤ 1.001 ∧ |x k 2| ≤ 0.201 ∧ |x k 4| ≤ 0.201) ∧
    (∀ J : ℕ → ℝ, (∀ k, 0 ≤ J k) → (∀ k, J (k + 1) + (π k).c 0 ^ 2 ≤ J k) →
      Tendsto x atTop (𝓝 0)) := by
  have hp := ratios_mem_box hM hm₁ hm₂ hρ
  have h : Supervised _ a₀ b₀ x z π prop extra :=
    ⟨hrun, hp, fun i => by rw [hx0, hz0]; exact (init_err hp h₁ h₂ i).1,
      fun i => by rw [hx0, hz0]; exact (init_err hp h₁ h₂ i).2,
      by rw [hz0, hπ0]; exact plan0_valid h₁ h₂, hnext⟩
  have hg : ∀ k : ℕ, ((k : ℝ) + 1) * (1 / 2) ^ k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : (0 : ℝ) ≤ k * (1 / 2) ^ k := by positivity
      rw [pow_succ]; push_cast; nlinarith
  have small : ∀ k i, eta a₀ b₀ k i ≤ 1 / 1000 := by
    intro k i
    have h3 : 0 ≤ a₀ i + b₀ i / 25 := by fin_cases i <;> norm_num [a₀, b₀]
    have h4 : a₀ i + b₀ i / 25 ≤ 1 / 1000 := by fin_cases i <;> norm_num [a₀, b₀]
    have h5 := mul_le_mul_of_nonneg_right (hg k) h3
    linarith [eta_le k i]
  refine ⟨fun k => ?_, fun J hJ hd => h.upright hJ hd⟩
  obtain ⟨s0, s1, s2, s3⟩ := h.safe k
  have e0 := small k 0
  have e1 := small k 1
  have e2 := small k 2
  norm_num at s2 s3 ⊢
  exact ⟨s0, by linarith, by linarith, by linarith⟩

/-- 力の指令値 `u` が 20 N 以内なら、実際に出る力 `ρu` は 23 N 以内 -/
theorem actual_force_le {ρ u : ℝ} (hρ : |ρ - 1| ≤ 0.15) (hu : |u| ≤ 20) : |ρ * u| ≤ 23 := by
  rw [abs_mul]
  have h1 : |ρ| ≤ 1.15 := by
    rw [abs_le] at hρ ⊢; constructor <;> linarith [hρ.1, hρ.2]
  calc |ρ| * |u| ≤ 1.15 * 20 := mul_le_mul h1 hu (abs_nonneg _) (by norm_num)
    _ = 23 := by norm_num

/-- **予算の規則を使った直立への復帰**：最初に予算 `B` を決め、検査に通り、かつ残りの予算に収まる
提案だけを採用すれば、学習器 `prop` が何を提案しても、振子は直立に戻る。
`J` についての仮定は要らない。 -/
theorem uncertain_pendulum_upright {M m₁ m₂ ρ θ₁ θ₂ B : ℝ} {n : ℕ} (hB : 0 ≤ B)
    (hM : |M - 1| ≤ 0.15) (hm₁ : |m₁ - 0.2| ≤ 0.15 * 0.2) (hm₂ : |m₂ - 0.2| ≤ 0.15 * 0.2)
    (hρ : |ρ - 1| ≤ 0.15) (h₁ : |θ₁| ≤ 1 / 120) (h₂ : |θ₂| ≤ 1 / 120)
    {x : ℕ → Fin 6 → ℝ} {z : ℕ → Fin 8 → ℝ} {π prop : ℕ → Plan (Fin 8 → ℝ) ℝ}
    (hx0 : x 0 = ![0, 0, θ₁, 0, θ₂, 0]) (hz0 : z 0 = z0 θ₁ θ₂) (hπ0 : π 0 = plan0)
    (hrun : Run ![ρ / M, (m₁ + m₂) / M, (m₁ + m₂) / m₁] x z fun k => Kz (z k) + (π k).c 0)
    (hnext : ∀ k, π (k + 1) = supervise
      (Valid step (errSet a₀ b₀) SafeP (k + 1) (ident Box x z (eta a₀ b₀) (k + 1)) (z (k + 1))
        (prop (k + 1)) ∧ Within n (remaining B π (k + 1)) (prop (k + 1))) (prop (k + 1)) (π k)) :
    Tendsto x atTop (𝓝 0) := by
  have hw := within_budget (n := n) (B := B) (by rw [hπ0]; simp [Within, plan0, hB]) hnext
  refine (uncertain_pendulum hM hm₁ hm₂ hρ h₁ h₂ hx0 hz0 hπ0 hrun hnext).2 (remaining B π)
    (fun k => remaining_nonneg (hw k)) fun k => ?_
  rw [remaining, remaining, Finset.sum_range_succ]
  linarith

end Adaptive
