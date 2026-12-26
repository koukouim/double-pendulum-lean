import Adaptive

/-! # 学習器は提案し、証明は検査する：安全な計画の継続と、直立への復帰 -/

open Matrix Filter Topology

namespace Adaptive

/-! ## 一般の系での、安全な計画 -/

section Abstract
variable {Z U W Par : Type*}

/-- 計画：補正の列 `c` と、状態が必ず入る集合の列（管）`T` -/
structure Plan (Z U : Type*) where
  c : ℕ → U
  T : ℕ → Set Z

/-- 1 ステップ進めた、残りの計画 -/
def Plan.shift (π : Plan Z U) : Plan Z U := ⟨fun j => π.c (j + 1), fun j => π.T (j + 1)⟩

/-- 時刻 `k`、状態 `z` で、計画 `π` が検査に通ること。`Θ` は未知パラメータの範囲、
`D j` は時刻 `j` の外乱の範囲、`Safe` は制約。`Θ` のどの値、どの外乱でも管から出ず、制約を守る -/
structure Valid (f : Par → W → Z → U → Z) (D : ℕ → Set W) (Safe : Z → U → Prop)
    (k : ℕ) (Θ : Set Par) (z : Z) (π : Plan Z U) : Prop where
  start : z ∈ π.T 0
  safe : ∀ j, ∀ x ∈ π.T j, Safe x (π.c j)
  next : ∀ j, ∀ x ∈ π.T j, ∀ θ ∈ Θ, ∀ w ∈ D (k + j), f θ w x (π.c j) ∈ π.T (j + 1)

variable {f : Par → W → Z → U → Z} {D : ℕ → Set W} {Safe : Z → U → Prop}

/-- **定理 5 (i)**：検査に通った計画は、1 ステップ進めても検査に通る -/
theorem Valid.shift {k Θ z π} (h : Valid f D Safe k Θ z π) {θ w} (hθ : θ ∈ Θ) (hw : w ∈ D k) :
    Valid f D Safe (k + 1) Θ (f θ w z (π.c 0)) π.shift where
  start := h.next 0 z h.start θ hθ w (by simpa using hw)
  safe j := h.safe (j + 1)
  next j x hx θ hθ w hw := h.next (j + 1) x hx θ hθ w (by rwa [show k + (j + 1) = k + 1 + j by omega])

/-- **定理 5 (ii)**：パラメータの範囲が狭まっても、検査に通った計画は通ったまま -/
theorem Valid.mono {k Θ Θ' z π} (h : Valid f D Safe k Θ z π) (hΘ : Θ' ⊆ Θ) :
    Valid f D Safe k Θ' z π :=
  ⟨h.start, h.safe, fun j x hx θ hθ => h.next j x hx θ (hΘ hθ)⟩

/-- 有限の長さの計画でも、最後の集合が「補正なしで安全に居続けられる集合」`S` に入れば足りる -/
theorem Valid.of_finite {k n Θ z} {c : ℕ → U} {T : ℕ → Set Z} {S : Set Z} {c₀ : U}
    (h0 : z ∈ T 0) (hs : ∀ j < n, ∀ x ∈ T j, Safe x (c j))
    (hn : ∀ j < n, ∀ x ∈ T j, ∀ θ ∈ Θ, ∀ w ∈ D (k + j), f θ w x (c j) ∈ T (j + 1))
    (hT : T n ⊆ S) (hS : ∀ x ∈ S, Safe x c₀)
    (hinv : ∀ j, ∀ x ∈ S, ∀ θ ∈ Θ, ∀ w ∈ D (k + j), f θ w x c₀ ∈ S) :
    Valid f D Safe k Θ z ⟨fun j => if j < n then c j else c₀, fun j => if j < n then T j else S⟩ where
  start := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using hT h0
    · simpa [hpos] using h0
  safe j x hx := by
    by_cases hj : j < n
    · simp only [hj, ite_true] at hx ⊢; exact hs j hj x hx
    · simp only [hj, ite_false] at hx ⊢; exact hS x hx
  next j x hx θ hθ w hw := by
    by_cases hj : j < n
    · simp only [hj, ite_true] at hx ⊢
      have h1 := hn j hj x hx θ hθ w hw
      by_cases hj' : j + 1 < n
      · simpa only [hj', ite_true] using h1
      · obtain rfl : j + 1 = n := by omega
        simpa using hT h1
    · have hj' : ¬ j + 1 < n := by omega
      simp only [hj, hj', ite_false] at hx ⊢
      exact hinv j x hx θ hθ w hw

open Classical in
/-- 監督器：提案が検査 `ok` に通れば採用し、通らなければ前の計画の続きを使う -/
noncomputable def supervise (ok : Prop) (proposal old : Plan Z U) : Plan Z U :=
  if ok then proposal else old.shift

/-- **定理 6**：提案 `prop k` を**誰がどう作っても**、制約は守られ続ける。
学習が収束することも、提案が最適であることも仮定していない。 -/
theorem always_safe {Θ : ℕ → Set Par} (hΘ : Antitone Θ) {θ : Par} (hθ : ∀ k, θ ∈ Θ k)
    {w : ℕ → W} (hw : ∀ k, w k ∈ D k) {z : ℕ → Z} {π : ℕ → Plan Z U} {prop : ℕ → Plan Z U}
    {extra : ℕ → Prop} (h0 : Valid f D Safe 0 (Θ 0) (z 0) (π 0))
    (hz : ∀ k, z (k + 1) = f θ (w k) (z k) ((π k).c 0))
    (hπ : ∀ k, π (k + 1) = supervise
      (Valid f D Safe (k + 1) (Θ (k + 1)) (z (k + 1)) (prop (k + 1)) ∧ extra k)
      (prop (k + 1)) (π k)) :
    ∀ k, Valid f D Safe k (Θ k) (z k) (π k) ∧ Safe (z k) ((π k).c 0) := by
  have key : ∀ k, Valid f D Safe k (Θ k) (z k) (π k) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [hπ, supervise]
      split_ifs with hok
      · exact hok.1
      · rw [hz]
        exact (ih.shift (hθ k) (hw k)).mono (hΘ k.le_succ)
  exact fun k => ⟨key k, (key k).safe 0 _ (key k).start⟩
end Abstract

/-! ## 補正の予算を守らせる規則 -/

section Budget
variable {Z : Type*}

/-- 計画 `π` の補正は長さ `n` で終わり、その 2 乗和は `r` 以下 -/
def Within (n : ℕ) (r : ℝ) (π : Plan Z ℝ) : Prop :=
  (∀ j, n ≤ j → π.c j = 0) ∧ ∑ j ∈ Finset.range n, π.c j ^ 2 ≤ r

/-- 時刻 `k` に残っている予算。最初の予算 `B` から、実際に使った補正の 2 乗を引いたもの -/
def remaining (B : ℝ) (π : ℕ → Plan Z ℝ) (k : ℕ) : ℝ :=
  B - ∑ i ∈ Finset.range k, (π i).c 0 ^ 2

/-- 計画の続きは、使った分だけ減った予算に収まる -/
theorem Within.shift {n : ℕ} {r : ℝ} {π : Plan Z ℝ} (h : Within n r π) :
    Within n (r - π.c 0 ^ 2) π.shift := by
  refine ⟨fun j hj => h.1 (j + 1) (by omega), ?_⟩
  have h1 := Finset.sum_range_succ' (fun j => π.c j ^ 2) n
  rw [Finset.sum_range_succ, h.1 n le_rfl] at h1
  have h2 := h.2
  change ∑ j ∈ Finset.range n, π.c (j + 1) ^ 2 ≤ _
  linarith

/-- **予算の規則**：残りの予算に収まる提案だけを採用すれば、どの時刻の計画も残りの予算に収まる -/
theorem within_budget {n : ℕ} {B : ℝ} {π prop : ℕ → Plan Z ℝ} {ok : ℕ → Prop}
    (h0 : Within n B (π 0))
    (hπ : ∀ k, π (k + 1) = supervise (ok k ∧ Within n (remaining B π (k + 1)) (prop (k + 1)))
      (prop (k + 1)) (π k)) (k : ℕ) : Within n (remaining B π k) (π k) := by
  induction k with
  | zero => simpa [remaining] using h0
  | succ k ih =>
    rw [hπ k, supervise]
    split_ifs with h
    · exact h.2
    · have e : remaining B π (k + 1) = remaining B π k - (π k).c 0 ^ 2 := by
        rw [remaining, remaining, Finset.sum_range_succ]; ring
      rw [e]
      exact ih.shift

theorem remaining_nonneg {n : ℕ} {B : ℝ} {π : ℕ → Plan Z ℝ} {k : ℕ}
    (h : Within n (remaining B π k) (π k)) : 0 ≤ remaining B π k :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans h.2
end Budget

/-! ## 二重倒立振子に当てはめる -/

/-- 補正 `c` を加えた閉ループ。`e` は位置と角度の推定誤差 -/
noncomputable def step (p : Fin 3 → ℝ) (e : Fin 3 → ℝ) (z : Fin 8 → ℝ) (c : ℝ) : Fin 8 → ℝ :=
  F p *ᵥ z + (![0, 0, 0, 0, 0, 0, c / 5000, c / 50]
    + ![e 0, 25 / 2 * e 0, e 1, 25 / 2 * e 1, e 2, 25 / 2 * e 2, 0, 0])

/-- 制御器のゲイン -/
noncomputable def Kz (z : Fin 8 → ℝ) : ℝ := (fun i => (Data.K i : ℝ)) ⬝ᵥ z

/-- フィルタの状態は、`step` に従う（外乱は推定誤差） -/
theorem filt_eq_step (p : Fin 3 → ℝ) (x : Fin 6 → ℝ) (z : Fin 8 → ℝ) (c : ℝ) :
    filt z (meas x) (Kz z + c) = step p (fun i => axis (x - est p z) i 0) z c := by
  ext i
  fin_cases i <;>
  · simp [filt, meas, Kz, step, F, est, X, axis, toR, Data.A0, Data.A1, Data.A2, Data.A3, Data.K,
      Data.X0, Data.X1, Data.X2, Data.X3, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.add_apply]
    ring

/-- 制約：範囲 `Θ` のどの `p` で推定しても、台車 ±1 m、角度 ±0.2 rad 以内。力の指令値は 20 N 以内 -/
def SafeP (z : Fin 8 → ℝ) (c : ℝ) : Prop :=
  |Kz z + c| ≤ 20 ∧ ∀ p ∈ Box, |meas (est p z) 0| ≤ 1 ∧ |meas (est p z) 1| ≤ 1 / 5
    ∧ |meas (est p z) 2| ≤ 1 / 5

/-- 証明済みの制御器だけで居続けられる集合 -/
def Term : Set (Fin 8 → ℝ) := {z | V z ≤ 126}

/-- 推定誤差が十分に小さいこと -/
def small : Set (Fin 3 → ℝ) :=
  {e | V ![e 0, 25 / 2 * e 0, e 1, 25 / 2 * e 1, e 2, 25 / 2 * e 2, 0, 0] ≤ 3 / 4000}

/-- `Term` は、範囲内のどの `p` でも、小さな推定誤差のもとで不変 -/
theorem term_invariant {p : Fin 3 → ℝ} (hp : p ∈ Box) {e : Fin 3 → ℝ} (he : e ∈ small)
    {z : Fin 8 → ℝ} (hz : z ∈ Term) : step p e z 0 ∈ Term := by
  have h1 := qf_add_le P_symm V_nonneg (F p *ᵥ z)
    ![e 0, 25 / 2 * e 0, e 1, 25 / 2 * e 1, e 2, 25 / 2 * e 2, 0, 0] (δ := 1 / 400) (by norm_num)
  have h2 := robust_contract hp z
  have h3 : V z ≤ 126 := hz
  have h4 : V ![e 0, 25 / 2 * e 0, e 1, 25 / 2 * e 1, e 2, 25 / 2 * e 2, 0, 0] ≤ 3 / 4000 := he
  have e0 : step p e z 0 = F p *ᵥ z
      + ![e 0, 25 / 2 * e 0, e 1, 25 / 2 * e 1, e 2, 25 / 2 * e 2, 0, 0] := by
    rw [step]; congr 1; ext i; fin_cases i <;> simp
  change V (step p e z 0) ≤ 126
  rw [e0]
  change V _ ≤ (1 + 1 / 400) * V _ + (1 + 1 / (1 / 400)) * V _ at h1
  linarith

/-- `P` の逆行列を使った、`V` による 1 次式の上界 -/
theorem lin_le (a : Fin 8 → ℚ) {b : ℚ} (hb : 0 ≤ b)
    (h : 126 * (a ⬝ᵥ (Data.Pi *ᵥ a)) ≤ b ^ 2) {z : Fin 8 → ℝ} (hz : V z ≤ 126) :
    |(fun i => (a i : ℝ)) ⬝ᵥ z| ≤ b := by
  have hPi : toR Data.P * toR Data.Pi = 1 := by
    simp only [toR]
    rw [← Matrix.map_mul, show Data.P * Data.Pi = 1 by decide +kernel,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h1 := sq_dot_le P_symm V_nonneg (a := fun i => (a i : ℝ))
    (s := toR Data.Pi *ᵥ fun i => (a i : ℝ)) (by rw [mulVec_mulVec, hPi, one_mulVec]) z
  have e : (fun i => (a i : ℝ)) ⬝ᵥ (toR Data.Pi *ᵥ fun i => (a i : ℝ))
      = ((a ⬝ᵥ (Data.Pi *ᵥ a) : ℚ) : ℝ) := by
    simp [dotProduct, mulVec, toR]
  rw [e] at h1
  have h2 : (126 : ℝ) * ((a ⬝ᵥ (Data.Pi *ᵥ a) : ℚ) : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast h
  have h3 : 0 ≤ V z := V_nonneg z
  have hz' : qf (toR Data.P) z = V z := rfl
  rw [hz'] at h1
  refine abs_le_of_sq_le_sq ?_ (by exact_mod_cast hb)
  rcases le_or_gt 0 ((a ⬝ᵥ (Data.Pi *ᵥ a) : ℚ) : ℝ) with h4 | h4
  · nlinarith
  · nlinarith [sq_nonneg (b : ℝ)]

/-- 推定の `i` 行目（有理数） -/
def rowq (a b c : ℚ) (i : Fin 6) : Fin 8 → ℚ :=
  (Data.X0 + a • Data.X1 + b • Data.X2 + c • Data.X3) i

theorem est_row (a b c : ℚ) (i : Fin 6) (z : Fin 8 → ℝ) :
    est ![(a : ℝ), b, c] z i = (fun j => (rowq a b c i j : ℝ)) ⬝ᵥ z := by
  simp [est, X, rowq, mulVec, toR]

theorem est_line (a b s y w : ℝ) (z : Fin 8 → ℝ) (i : Fin 6) :
    est ![(1 - s) * a + s * b, y, w] z i = (1 - s) * est ![a, y, w] z i + s * est ![b, y, w] z i ∧
    est ![y, (1 - s) * a + s * b, w] z i = (1 - s) * est ![y, a, w] z i + s * est ![y, b, w] z i ∧
    est ![y, w, (1 - s) * a + s * b] z i
      = (1 - s) * est ![y, w, a] z i + s * est ![y, w, b] z i := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [est, X, add_mulVec, smul_mulVec, cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem abs_conv (a b s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |(1 - s) * a + s * b| ≤ (1 - s) * |a| + s * |b| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)]

/-- 8 つの頂点で検査した上界は、範囲内のどの `p` でも成り立つ -/
theorem est_le (i : Fin 6) {b : ℚ} (hb : 0 ≤ b)
    (h : ∀ v₀ ∈ [lo 0, hi 0], ∀ v₁ ∈ [lo 1, hi 1], ∀ v₂ ∈ [lo 2, hi 2],
      126 * (rowq v₀ v₁ v₂ i ⬝ᵥ (Data.Pi *ᵥ rowq v₀ v₁ v₂ i)) ≤ b ^ 2)
    {p : Fin 3 → ℝ} (hp : p ∈ Box) {z : Fin 8 → ℝ} (hz : V z ≤ 126) : |est p z i| ≤ b := by
  have hv : ∀ v₀ ∈ [lo 0, hi 0], ∀ v₁ ∈ [lo 1, hi 1], ∀ v₂ ∈ [lo 2, hi 2],
      |est ![(v₀ : ℝ), v₁, v₂] z i| ≤ b := fun v₀ h₀ v₁ h₁ v₂ h₂ => by
    rw [est_row]; exact lin_le _ hb (h v₀ h₀ v₁ h₁ v₂ h₂) hz
  have key := box_le (h := fun a b c => |est ![a, b, c] z i|) (B := (b : ℝ))
    (lo := fun i => (lo i : ℝ)) (hi := fun i => (hi i : ℝ))
    (fun i => by exact_mod_cast (show ∀ i, lo i < hi i by decide +kernel) i)
    (fun y w a b s h0 h1 => by simp only [(est_line a b s y w z i).1]; exact abs_conv _ _ s h0 h1)
    (fun y w a b s h0 h1 => by simp only [(est_line a b s y w z i).2.1]; exact abs_conv _ _ s h0 h1)
    (fun y w a b s h0 h1 => by simp only [(est_line a b s y w z i).2.2]; exact abs_conv _ _ s h0 h1)
    (hv _ (by simp) _ (by simp) _ (by simp)) (hv _ (by simp) _ (by simp) _ (by simp))
    (hv _ (by simp) _ (by simp) _ (by simp)) (hv _ (by simp) _ (by simp) _ (by simp))
    (hv _ (by simp) _ (by simp) _ (by simp)) (hv _ (by simp) _ (by simp) _ (by simp))
    (hv _ (by simp) _ (by simp) _ (by simp)) (hv _ (by simp) _ (by simp) _ (by simp)) hp
  have e : ![p 0, p 1, p 2] = p := by ext i; fin_cases i <;> rfl
  simpa only [e] using key

/-- `Term` の中では、補正なしで制約が守られる -/
theorem term_safe {z : Fin 8 → ℝ} (hz : z ∈ Term) : SafeP z 0 := by
  refine ⟨?_, fun p hp => ⟨?_, ?_, ?_⟩⟩
  · rw [add_zero]
    exact_mod_cast lin_le Data.K (b := 20) (by norm_num) (by decide +kernel) hz
  · have := est_le 0 (b := 1) (by norm_num) (by decide +kernel) hp hz
    simpa [meas] using this
  · have := est_le 2 (b := 1 / 5) (by norm_num) (by decide +kernel) hp hz
    simpa [meas] using this
  · have := est_le 4 (b := 1 / 5) (by norm_num) (by decide +kernel) hp hz
    simpa [meas] using this

/-- 証明済みの制御器だけを使う計画は、いつでも検査に通る。監督器の出発点になる -/
theorem term_valid {D : ℕ → Set (Fin 3 → ℝ)} {k : ℕ} (hD : ∀ j, D (k + j) ⊆ small)
    {Θ : Set (Fin 3 → ℝ)} (hΘ : Θ ⊆ Box) {z : Fin 8 → ℝ} (hz : z ∈ Term) :
    Valid step D SafeP k Θ z ⟨fun _ => 0, fun _ => Term⟩ :=
  ⟨hz, fun _ _ h => term_safe h, fun j _ hx _ hθ _ hw => term_invariant (hΘ hθ) (hD j hw) hx⟩

/-! ## 定理 7：直立に戻る -/

theorem tendsto_of_sq {r : ℕ → ℝ} (h : Tendsto (fun k => r k ^ 2) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro e he
  obtain ⟨M, hM⟩ := h (e ^ 2) (by positivity)
  refine ⟨M, fun k hk => ?_⟩
  have h1 := hM k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero]
  exact abs_lt_of_sq_lt_sq h1 he.le

/-- `V` が 0 に近づけば、フィルタの状態も 0 に近づく -/
theorem tendsto_of_V {z : ℕ → Fin 8 → ℝ} (h : Tendsto (fun k => V (z k)) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  have hPi : toR Data.P * toR Data.Pi = 1 := by
    simp only [toR]
    rw [← Matrix.map_mul, show Data.P * Data.Pi = 1 by decide +kernel,
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [tendsto_pi_nhds]
  intro i
  have hb : ∀ k, (z k i) ^ 2 ≤ (Pi.single i 1 ⬝ᵥ (toR Data.Pi *ᵥ Pi.single i 1)) * V (z k) := by
    intro k
    have := sq_dot_le P_symm V_nonneg (a := Pi.single i 1) (s := toR Data.Pi *ᵥ Pi.single i 1)
      (by rw [mulVec_mulVec, hPi, one_mulVec]) (z k)
    rwa [single_one_dotProduct] at this
  have h2 : Tendsto (fun k => (z k i) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k => sq_nonneg _) hb (by simpa using h.const_mul _)
  exact tendsto_of_sq h2

/-- 補正と推定誤差が 0 に近づけば、フィルタの状態も 0 に近づく -/
theorem step_tendsto {p : Fin 3 → ℝ} (hp : p ∈ Box) {z : ℕ → Fin 8 → ℝ} {c : ℕ → ℝ}
    {e : ℕ → Fin 3 → ℝ} (hz : ∀ k, z (k + 1) = step p (e k) (z k) (c k))
    (hc : Tendsto c atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0)) : Tendsto z atTop (𝓝 0) := by
  apply tendsto_of_V
  let d : ℝ → (Fin 3 → ℝ) → Fin 8 → ℝ := fun c e => ![0, 0, 0, 0, 0, 0, c / 5000, c / 50]
    + ![e 0, 25 / 2 * e 0, e 1, 25 / 2 * e 1, e 2, 25 / 2 * e 2, 0, 0]
  have hdc : Continuous fun q : ℝ × (Fin 3 → ℝ) => V (d q.1 q.2) := by
    have : Continuous fun q : ℝ × (Fin 3 → ℝ) => d q.1 q.2 := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp [d] <;> fun_prop
    unfold V qf dotProduct mulVec dotProduct
    fun_prop
  have hd0 : V (d 0 0) = 0 := by
    have : d 0 0 = 0 := by ext i; fin_cases i <;> simp [d]
    rw [this]; simp [V, qf]
  have hd : Tendsto (fun k => (1 + 1 / (1 / 400 : ℝ)) * V (d (c k) (e k))) atTop (𝓝 0) := by
    have h1 := (hdc.tendsto (0, 0)).comp (hc.prodMk_nhds he)
    simp only [hd0] at h1
    simpa using h1.const_mul (1 + 1 / (1 / 400 : ℝ))
  refine tendsto_zero_of_contract (a := (1 + 1 / 400) * (199 / 200)) (by norm_num) (by norm_num)
    (fun k => V_nonneg _) (fun k => ?_) hd
  have h1 := qf_add_le P_symm V_nonneg (F p *ᵥ z k) (d (c k) (e k)) (δ := 1 / 400) (by norm_num)
  have h2 := robust_contract hp (z k)
  rw [hz k]
  change V _ ≤ (1 + 1 / 400) * V _ + (1 + 1 / (1 / 400)) * V _ at h1
  change V (F p *ᵥ z k + d (c k) (e k)) ≤ _
  nlinarith

/-- コスト `J` が毎回、使った補正の 2 乗以上減るなら、補正は 0 に近づく -/
theorem correction_tendsto {J c : ℕ → ℝ} (hJ : ∀ k, 0 ≤ J k)
    (h : ∀ k, J (k + 1) + c k ^ 2 ≤ J k) : Tendsto c atTop (𝓝 0) := by
  have hs : Summable fun k => c k ^ 2 := by
    refine summable_of_sum_range_le (c := J 0) (fun k => sq_nonneg _) fun n => ?_
    have : ∀ n, ∑ k ∈ Finset.range n, c k ^ 2 + J n ≤ J 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; linarith [h n]
    linarith [this n, hJ n]
  exact tendsto_of_sq hs.tendsto_atTop_zero

end Adaptive
