import AdaptiveBasic

/-! # 質量とモータの力に誤差がある二重倒立振子：分離の回復・安全な同定・範囲内の安定性 -/

open Matrix Filter Topology

namespace Adaptive

/-! ## 定理 1：4 つの未知の量は、3 つの比にまとまる -/

/-- 線形化した運動方程式。`M` 台車、`m₁ m₂` 振子の質量、`ρ` モータの力の倍率、
`a₀ a₁ a₂` 台車と 2 本の振子の加速度 -/
def EOM (M m₁ m₂ ρ l₁ l₂ g θ₁ θ₂ u a₀ a₁ a₂ : ℝ) : Prop :=
  (M + m₁ + m₂) * a₀ + (m₁ + m₂) * l₁ * a₁ + m₂ * l₂ * a₂ = ρ * u ∧
  (m₁ + m₂) * l₁ * a₀ + (m₁ + m₂) * l₁ ^ 2 * a₁ + m₂ * l₁ * l₂ * a₂ = (m₁ + m₂) * g * l₁ * θ₁ ∧
  m₂ * l₂ * a₀ + m₂ * l₁ * l₂ * a₁ + m₂ * l₂ ^ 2 * a₂ = m₂ * g * l₂ * θ₂

/-- **定理 1**：運動方程式は、3 つの比 `p₁ = ρ/M`、`p₂ = (m₁+m₂)/M`、`p₃ = (m₁+m₂)/m₁` だけで書ける -/
theorem eom_iff_ratios {M m₁ m₂ ρ l₁ l₂ g θ₁ θ₂ u a₀ a₁ a₂ : ℝ} (hM : 0 < M) (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    EOM M m₁ m₂ ρ l₁ l₂ g θ₁ θ₂ u a₀ a₁ a₂ ↔
      a₀ = ρ / M * u - (m₁ + m₂) / M * (g * θ₁) ∧
      l₁ * a₁ = g * θ₂ + (m₁ + m₂) / m₁ * (g * (θ₁ - θ₂)) + (m₁ + m₂) / M * (g * θ₁) - ρ / M * u ∧
      l₂ * a₂ = (m₁ + m₂) / m₁ * (g * (θ₂ - θ₁)) := by
  have hs : 0 < m₁ + m₂ := by positivity
  constructor
  · rintro ⟨e0, e1, e2⟩
    have f1 : (m₁ + m₂) * a₀ + (m₁ + m₂) * (l₁ * a₁) + m₂ * (l₂ * a₂) = (m₁ + m₂) * g * θ₁ :=
      mul_left_cancel₀ hl₁.ne' (by linear_combination e1)
    have f2 : a₀ + l₁ * a₁ + l₂ * a₂ = g * θ₂ :=
      mul_left_cancel₀ (mul_pos h₂ hl₂).ne' (by linear_combination e2)
    have g0 : M * a₀ = ρ * u - (m₁ + m₂) * g * θ₁ := by linear_combination e0 - f1
    have g2 : m₁ * (l₂ * a₂) = (m₁ + m₂) * (g * (θ₂ - θ₁)) := by
      linear_combination (m₁ + m₂) * f2 - f1
    have k0 : a₀ = ρ / M * u - (m₁ + m₂) / M * (g * θ₁) := by
      field_simp; linear_combination g0
    have k2 : l₂ * a₂ = (m₁ + m₂) / m₁ * (g * (θ₂ - θ₁)) := by
      field_simp; linear_combination g2
    exact ⟨k0, by linear_combination f2 - k0 - k2, k2⟩
  · rintro ⟨k0, k1, k2⟩
    have g0 : M * a₀ = ρ * u - (m₁ + m₂) * g * θ₁ := by rw [k0]; field_simp
    have g2 : m₁ * (l₂ * a₂) = (m₁ + m₂) * (g * (θ₂ - θ₁)) := by rw [k2]; field_simp
    have f2 : a₀ + l₁ * a₁ + l₂ * a₂ = g * θ₂ := by linear_combination k0 + k1 + k2
    have f1 : (m₁ + m₂) * a₀ + (m₁ + m₂) * (l₁ * a₁) + m₂ * (l₂ * a₂) = (m₁ + m₂) * g * θ₁ := by
      linear_combination (m₁ + m₂) * f2 - g2
    exact ⟨by linear_combination g0 + f1, by linear_combination l₁ * f1,
      by linear_combination m₂ * l₂ * f2⟩

/-- 質量と力をすべて同じ倍率で変えても、運動は変わらない（だから 1 つずつは特定できない） -/
theorem eom_scale {M m₁ m₂ ρ l₁ l₂ g θ₁ θ₂ u a₀ a₁ a₂ s : ℝ} (hs : s ≠ 0) :
    EOM (s * M) (s * m₁) (s * m₂) (s * ρ) l₁ l₂ g θ₁ θ₂ u a₀ a₁ a₂ ↔
      EOM M m₁ m₂ ρ l₁ l₂ g θ₁ θ₂ u a₀ a₁ a₂ := by
  unfold EOM
  refine and_congr ?_ (and_congr ?_ ?_) <;> constructor <;> intro h
  · exact mul_left_cancel₀ hs (by linear_combination h)
  · linear_combination s * h
  · exact mul_left_cancel₀ hs (by linear_combination h)
  · linear_combination s * h
  · exact mul_left_cancel₀ hs (by linear_combination h)
  · linear_combination s * h

/-! ## モデル：20 ミリ秒ごとの制御、棒の長さ 0.5 m、`g = 9.8` -/

/-- 振子の 1 ステップ。状態は（台車の位置、速度、下の角度、角速度、上の角度、角速度） -/
noncomputable def plant (p : Fin 3 → ℝ) (x : Fin 6 → ℝ) (u : ℝ) : Fin 6 → ℝ :=
  let a₀ := p 0 * u - p 1 * (49 / 5 * x 2)
  let a₁ := 2 * (49 / 5 * x 4 + p 2 * (49 / 5 * (x 2 - x 4)) + p 1 * (49 / 5 * x 2) - p 0 * u)
  let a₂ := 2 * (p 2 * (49 / 5 * (x 4 - x 2)))
  ![x 0 + 1 / 50 * x 1 + 1 / 5000 * a₀, x 1 + 1 / 50 * a₀,
    x 2 + 1 / 50 * x 3 + 1 / 5000 * a₁, x 3 + 1 / 50 * a₁,
    x 4 + 1 / 50 * x 5 + 1 / 5000 * a₂, x 5 + 1 / 50 * a₂]

/-- センサ：台車の位置と 2 つの角度だけ -/
def meas (x : Fin 6 → ℝ) : Fin 3 → ℝ := ![x 0, x 2, x 4]

/-- フィルタの 1 ステップ。測定値 `y` と入力 `u` だけを使い、**未知の `p` は現れない** -/
noncomputable def filt (z : Fin 8 → ℝ) (y : Fin 3 → ℝ) (u : ℝ) : Fin 8 → ℝ :=
  ![1 / 50 * z 1 + y 0, -(25 / 2) * z 0 + z 1 + 25 / 2 * y 0,
    1 / 50 * z 3 + y 1, -(25 / 2) * z 2 + z 3 + 25 / 2 * y 1,
    1 / 50 * z 5 + y 2, -(25 / 2) * z 4 + z 5 + 25 / 2 * y 2,
    1 / 50 * z 7 + 1 / 5000 * u, -(25 / 2) * z 6 + z 7 + 1 / 50 * u]

/-- 有理数の行列を実数の行列とみなす -/
noncomputable abbrev toR {m n : Type*} (M : Matrix m n ℚ) : Matrix m n ℝ := M.map (Rat.castHom ℝ)

/-- 状態の推定に使う行列。`p` の 1 次式 -/
noncomputable def X (p : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 8) ℝ :=
  toR Data.X0 + p 0 • toR Data.X1 + p 1 • toR Data.X2 + p 2 • toR Data.X3

/-- パラメータが `p` だとしたときの、状態の推定値 -/
noncomputable def est (p : Fin 3 → ℝ) (z : Fin 8 → ℝ) : Fin 6 → ℝ := X p *ᵥ z

/-- 1 つの軸の推定誤差の 1 ステップ -/
noncomputable def N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 50; -(25 / 2), 1]

/-- 軸 `i` の（位置、速度） -/
def axis (x : Fin 6 → ℝ) : Fin 3 → Fin 2 → ℝ := ![![x 0, x 1], ![x 2, x 3], ![x 4, x 5]]

/-- **定理 2（分離の回復）**：推定誤差は、入力 `u` が何であっても、同じ行列 `N` に従う -/
theorem separation (p : Fin 3 → ℝ) (x : Fin 6 → ℝ) (z : Fin 8 → ℝ) (u : ℝ) (i : Fin 3) :
    axis (plant p x u - est p (filt z (meas x) u)) i = N *ᵥ axis (x - est p z) i := by
  ext j
  fin_cases i <;> fin_cases j <;>
  · simp [axis, plant, est, filt, meas, X, N, toR, Data.X0, Data.X1, Data.X2, Data.X3, mulVec,
      dotProduct, Fin.sum_univ_succ, Matrix.add_apply]
    ring

/-! ## 閉ループ -/

/-- 振子とフィルタを一緒に動かした軌道。入力 `u` は任意 -/
structure Run (p : Fin 3 → ℝ) (x : ℕ → Fin 6 → ℝ) (z : ℕ → Fin 8 → ℝ) (u : ℕ → ℝ) : Prop where
  plant : ∀ k, x (k + 1) = plant p (x k) (u k)
  filt : ∀ k, z (k + 1) = filt (z k) (meas (x k)) (u k)

/-- 推定誤差は `Nᵏ` で決まる。入力の選び方は影響しない -/
theorem Run.err {p x z u} (h : Run p x z u) (i : Fin 3) (k : ℕ) :
    axis (x k - est p (z k)) i = (N ^ k) *ᵥ axis (x 0 - est p (z 0)) i := by
  induction k with
  | zero => simp
  | succ k ih => rw [h.plant, h.filt, separation, ih, mulVec_mulVec, ← pow_succ']

/-- 初期の誤差（位置が `a` 以下、速度が `b` 以下）から計算できる、時刻 `k` の位置の誤差の上限 -/
noncomputable def eta (a b : Fin 3 → ℝ) (k : ℕ) (i : Fin 3) : ℝ :=
  |(N ^ k) 0 0| * a i + |(N ^ k) 0 1| * b i

theorem Run.pos_err {p x z u} (h : Run p x z u) {a b : Fin 3 → ℝ}
    (ha : ∀ i, |axis (x 0 - est p (z 0)) i 0| ≤ a i)
    (hb : ∀ i, |axis (x 0 - est p (z 0)) i 1| ≤ b i) (k : ℕ) (i : Fin 3) :
    |axis (x k - est p (z k)) i 0| ≤ eta a b k i := by
  rw [h.err, mulVec, dotProduct, Fin.sum_univ_two, eta]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _))

/-! ## 定理 3：安全な同定 -/

/-- 測定値と矛盾しない `q` だけを残しながら、範囲を更新する -/
def ident (Θ₀ : Set (Fin 3 → ℝ)) (x : ℕ → Fin 6 → ℝ) (z : ℕ → Fin 8 → ℝ)
    (e : ℕ → Fin 3 → ℝ) : ℕ → Set (Fin 3 → ℝ)
  | 0 => Θ₀
  | k + 1 => {q ∈ ident Θ₀ x z e k | ∀ i, |meas (x k) i - meas (est q (z k)) i| ≤ e k i}

/-- 範囲は広がらない -/
theorem ident_antitone (Θ₀ x z e) : Antitone (ident Θ₀ x z e) :=
  antitone_nat_of_succ_le fun _ _ h => h.1

/-- **定理 3（安全な同定）**：入力が何であっても、真の `p` は範囲から外れない -/
theorem true_mem_ident {p x z u} (h : Run p x z u) {Θ₀ : Set (Fin 3 → ℝ)} (hp : p ∈ Θ₀)
    {a b : Fin 3 → ℝ} (ha : ∀ i, |axis (x 0 - est p (z 0)) i 0| ≤ a i)
    (hb : ∀ i, |axis (x 0 - est p (z 0)) i 1| ≤ b i) (k : ℕ) :
    p ∈ ident Θ₀ x z (eta a b) k := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    refine ⟨ih, fun i => ?_⟩
    have := h.pos_err ha hb k i
    fin_cases i <;> simpa [axis, meas] using this

/-! ## 定理 4：範囲内のどの値でも、共通の証明書が効く -/

/-- 比の範囲。各量が公称値から ±15 % ずれたときに取りうる値を含む -/
def lo : Fin 3 → ℚ := ![73 / 100, 59 / 200, 173 / 100]
def hi : Fin 3 → ℚ := ![34 / 25, 109 / 200, 59 / 25]
def Box : Set (Fin 3 → ℝ) := {p | ∀ i, (lo i : ℝ) ≤ p i ∧ p i ≤ (hi i : ℝ)}

/-- ±15 % の誤差は、`Box` に収まる -/
theorem ratios_mem_box {M m₁ m₂ ρ : ℝ} (hM : |M - 1| ≤ 0.15) (h₁ : |m₁ - 0.2| ≤ 0.15 * 0.2)
    (h₂ : |m₂ - 0.2| ≤ 0.15 * 0.2) (hρ : |ρ - 1| ≤ 0.15) :
    ![ρ / M, (m₁ + m₂) / M, (m₁ + m₂) / m₁] ∈ Box := by
  rw [abs_le] at hM h₁ h₂ hρ
  have hM0 : 0 < M := by linarith [hM.1]
  have hm0 : 0 < m₁ := by linarith [h₁.1]
  intro i
  fin_cases i <;> simp only [lo, hi, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val]
  · push_cast; rw [le_div_iff₀ hM0, div_le_iff₀ hM0]; constructor <;> linarith [hM.1, hM.2, hρ.1, hρ.2]
  · push_cast; rw [le_div_iff₀ hM0, div_le_iff₀ hM0]
    constructor <;> linarith [hM.1, hM.2, h₁.1, h₁.2, h₂.1, h₂.2]
  · push_cast; rw [le_div_iff₀ hm0, div_le_iff₀ hm0]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- 有理数の `M = Uᵀ D U`、`D ≥ 0` から、実数上の半正定値性が出る -/
theorem nonneg_of_ldl {k : ℕ} {M U : Matrix (Fin k) (Fin k) ℚ} {d : Fin k → ℚ}
    (hM : M = Uᵀ * diagonal d * U) (hd : ∀ i, 0 ≤ d i) (z : Fin k → ℝ) : 0 ≤ qf (toR M) z := by
  have h1 : toR M = (toR U)ᵀ * diagonal (fun i => (d i : ℝ)) * toR U := by
    rw [hM]
    simp only [toR, Matrix.map_mul, transpose_map, diagonal_map (map_zero _)]
    rfl
  have h2 : qf (toR M) z = ∑ i, (d i : ℝ) * (toR U *ᵥ z) i ^ 2 := by
    rw [h1, qf, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hd i) (sq_nonneg _)

/-- リアプノフ関数 -/
noncomputable def V (z : Fin 8 → ℝ) : ℝ := qf (toR Data.P) z

theorem P_symm : (toR Data.P)ᵀ = toR Data.P := by
  rw [toR, ← transpose_map, show Data.Pᵀ = Data.P by decide +kernel]

theorem V_nonneg (z : Fin 8 → ℝ) : 0 ≤ V z :=
  nonneg_of_ldl (U := Data.UP) (d := Data.DP) (by decide +kernel) (by decide +kernel) z

/-- 制御器 `u = Kz` を付けた閉ループの行列。`p` の 1 次式 -/
noncomputable def F (p : Fin 3 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  toR Data.A0 + p 0 • toR Data.A1 + p 1 • toR Data.A2 + p 2 • toR Data.A3

def Fq (a b c : ℚ) : Matrix (Fin 8) (Fin 8) ℚ :=
  Data.A0 + a • Data.A1 + b • Data.A2 + c • Data.A3

theorem F_cast (a b c : ℚ) : F ![(a : ℝ), b, c] = toR (Fq a b c) := by
  ext i j; simp [F, Fq, toR]

/-- 1 つの頂点での検査：`(199/200) P - FᵀPF` が半正定値 -/
theorem vertex {a b c : ℚ} {U : Matrix (Fin 8) (Fin 8) ℚ} {d : Fin 8 → ℚ}
    (h : (199 / 200 : ℚ) • Data.P - (Fq a b c)ᵀ * Data.P * Fq a b c = Uᵀ * diagonal d * U)
    (hd : ∀ i, 0 ≤ d i) (z : Fin 8 → ℝ) :
    V (F ![(a : ℝ), b, c] *ᵥ z) - 199 / 200 * V z ≤ 0 := by
  have h1 := nonneg_of_ldl h hd z
  have e : toR ((199 / 200 : ℚ) • Data.P - (Fq a b c)ᵀ * Data.P * Fq a b c)
      = (199 / 200 : ℝ) • toR Data.P - (toR (Fq a b c))ᵀ * toR Data.P * toR (Fq a b c) := by
    ext i j; simp [toR, Matrix.mul_apply]
  have e2 : qf ((toR (Fq a b c))ᵀ * toR Data.P * toR (Fq a b c)) z
      = V (toR (Fq a b c) *ᵥ z) := by
    rw [qf, V, qf, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [e, qf, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  rw [F_cast, ← e2]
  exact sub_nonpos.mpr (sub_nonneg.mp h1)

theorem F_line (a b s : ℝ) (y w : ℝ) (z : Fin 8 → ℝ) :
    F ![(1 - s) * a + s * b, y, w] *ᵥ z = (1 - s) • (F ![a, y, w] *ᵥ z) + s • (F ![b, y, w] *ᵥ z) ∧
    F ![y, (1 - s) * a + s * b, w] *ᵥ z = (1 - s) • (F ![y, a, w] *ᵥ z) + s • (F ![y, b, w] *ᵥ z) ∧
    F ![y, w, (1 - s) * a + s * b] *ᵥ z
      = (1 - s) • (F ![y, w, a] *ᵥ z) + s • (F ![y, w, b] *ᵥ z) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [F, add_mulVec, smul_mulVec, cons_val]
    module

/-- **定理 4（範囲内のどの値でも縮む）**：`Box` のどの `p` でも、`V` は 1 ステップで 199/200 倍以下になる -/
theorem robust_contract {p : Fin 3 → ℝ} (hp : p ∈ Box) (z : Fin 8 → ℝ) :
    V (F p *ᵥ z) ≤ 199 / 200 * V z := by
  have conv : ∀ (v w : Fin 8 → ℝ) (s : ℝ), 0 ≤ s → s ≤ 1 →
      V ((1 - s) • v + s • w) ≤ (1 - s) * V v + s * V w :=
    fun v w s h0 h1 => qf_convex P_symm V_nonneg v w h0 h1
  have key := box_le (h := fun a b c => V (F ![a, b, c] *ᵥ z) - 199 / 200 * V z) (B := 0)
    (lo := fun i => (lo i : ℝ)) (hi := fun i => (hi i : ℝ))
    (fun i => by exact_mod_cast (show ∀ i, lo i < hi i by decide +kernel) i)
    (fun y w a b s h0 h1 => by
      have := conv (F ![a, y, w] *ᵥ z) (F ![b, y, w] *ᵥ z) s h0 h1
      simp only [(F_line a b s y w z).1]; linarith)
    (fun y w a b s h0 h1 => by
      have := conv (F ![y, a, w] *ᵥ z) (F ![y, b, w] *ᵥ z) s h0 h1
      simp only [(F_line a b s y w z).2.1]; linarith)
    (fun y w a b s h0 h1 => by
      have := conv (F ![y, w, a] *ᵥ z) (F ![y, w, b] *ᵥ z) s h0 h1
      simp only [(F_line a b s y w z).2.2]; linarith)
    (vertex (U := Data.U0) (d := Data.D0) (by decide +kernel) (by decide +kernel) z)
    (vertex (U := Data.U1) (d := Data.D1) (by decide +kernel) (by decide +kernel) z)
    (vertex (U := Data.U2) (d := Data.D2) (by decide +kernel) (by decide +kernel) z)
    (vertex (U := Data.U3) (d := Data.D3) (by decide +kernel) (by decide +kernel) z)
    (vertex (U := Data.U4) (d := Data.D4) (by decide +kernel) (by decide +kernel) z)
    (vertex (U := Data.U5) (d := Data.D5) (by decide +kernel) (by decide +kernel) z)
    (vertex (U := Data.U6) (d := Data.D6) (by decide +kernel) (by decide +kernel) z)
    (vertex (U := Data.U7) (d := Data.D7) (by decide +kernel) (by decide +kernel) z)
    hp
  have e : ![p 0, p 1, p 2] = p := by ext i; fin_cases i <;> rfl
  simp only [e] at key
  linarith

end Adaptive
