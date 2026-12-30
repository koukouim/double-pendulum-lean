import Mathlib

/-!
# 失敗から学ぶループは、有限回の失敗で終わる（第 6 回）

`F n φ s` は「値が `φ` で、最初の状態が `s` だったら、`n` 回目の挑戦の映像はこう見えたはず」という予測、
`y n` は実際の映像から読んだ記録です。最初の状態は測れないので、映像に合うように選んでよいものとします
（区間に分けて比べる場合は、`s` を全区間の最初の状態の組と考えます）。
学習器が値をどう選ぶかには、残った候補から選ぶこと以外の条件を付けません。
-/

open Set

namespace Learning

variable {Φ S E : Type*} [PseudoMetricSpace Φ] [SeminormedAddCommGroup E]

/-- `n` 回目の挑戦の前に残っている候補。これまでの記録のすべてと、誤差 `ε` 以内で合わせられる値だけを残す。 -/
def cand (K : Set Φ) (F : ℕ → Φ → S → E) (y : ℕ → E) (ε : ℝ) (n : ℕ) : Set Φ :=
  {φ | φ ∈ K ∧ ∀ m < n, ∃ s, ‖y m - F m φ s‖ ≤ ε}

omit [PseudoMetricSpace Φ] in
/-- 本当の値は、候補から消えない。 -/
theorem truth_kept {K : Set Φ} {F : ℕ → Φ → S → E} {y : ℕ → E} {ε : ℝ} {truth : Φ} (hK : truth ∈ K)
    (herr : ∀ n, ∃ s, ‖y n - F n truth s‖ ≤ ε) (n : ℕ) : truth ∈ cand K F y ε n :=
  ⟨hK, fun m _ => herr m⟩

omit [PseudoMetricSpace Φ] in
/-- だから、次に試す候補がなくなることもない。 -/
theorem cand_nonempty {K : Set Φ} {F : ℕ → Φ → S → E} {y : ℕ → E} {ε : ℝ} {truth : Φ} (hK : truth ∈ K)
    (herr : ∀ n, ∃ s, ‖y n - F n truth s‖ ≤ ε) (n : ℕ) : (cand K F y ε n).Nonempty :=
  ⟨truth, truth_kept hK herr n⟩

/-- 最初の状態をどう選んでも予測と映像がはっきり食い違うなら、信じていた値のまわり `r` が、
まるごと候補から消える。 -/
theorem failure_removes_ball {f : Φ → S → E} {z : E} {ε r : ℝ} {L : NNReal}
    (hL : ∀ s, LipschitzWith L fun φ => f φ s) {g φ : Φ} (hgap : ∀ s, ε + L * r < ‖z - f g s‖)
    (hφ : ∃ s, ‖z - f φ s‖ ≤ ε) : r < dist φ g := by
  obtain ⟨s, hs⟩ := hφ
  by_contra h
  have h1 : ‖f φ s - f g s‖ ≤ L * dist φ g := by simpa [dist_eq_norm] using (hL s).dist_le_mul φ g
  have h2 : (L : ℝ) * dist φ g ≤ L * r := mul_le_mul_of_nonneg_left (not_lt.mp h) L.coe_nonneg
  have h3 : ‖z - f g s‖ ≤ ‖z - f φ s‖ + ‖f φ s - f g s‖ := by
    simpa using norm_add_le (z - f φ s) (f φ s - f g s)
  linarith [hgap s]

/-- 同じ失敗は二度しない：失敗した 2 回の挑戦で信じていた値は、`r` より離れている。 -/
theorem failures_separated {K : Set Φ} {F : ℕ → Φ → S → E} {y : ℕ → E} {ε r : ℝ} {L : NNReal}
    (hL : ∀ n s, LipschitzWith L fun φ => F n φ s) {guess : ℕ → Φ} {fails : ℕ → Prop}
    (hpick : ∀ n, guess n ∈ cand K F y ε n)
    (hgap : ∀ n, fails n → ∀ s, ε + L * r < ‖y n - F n (guess n) s‖) {m n : ℕ} (hmn : m < n)
    (hm : fails m) : r < dist (guess n) (guess m) :=
  failure_removes_ball (hL m) (hgap m hm) ((hpick n).2 m hmn)

/-- **失敗は有限回で終わる**。上限 `N` は、候補の範囲 `K` と `r` だけで決まる。
学習器が値をどう選ぶか、映像がどうだったか、何回目に失敗するかにはよらない。 -/
theorem failures_bounded {K : Set Φ} (hK : TotallyBounded K) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ (F : ℕ → Φ → S → E) (y : ℕ → E) (ε : ℝ) (L : NNReal) (guess : ℕ → Φ) (fails : ℕ → Prop),
      (∀ n s, LipschitzWith L fun φ => F n φ s) → (∀ n, guess n ∈ cand K F y ε n) →
      (∀ n, fails n → ∀ s, ε + L * r < ‖y n - F n (guess n) s‖) →
      {n | fails n}.Finite ∧ {n | fails n}.ncard ≤ N := by
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp hK (r / 2) (half_pos hr)
  refine ⟨t.ncard, fun F y ε L guess fails hL hpick hgap => ?_⟩
  have hc : ∀ n, ∃ c ∈ t, dist (guess n) c < r / 2 := fun n => by
    simpa using hcov (hpick n).1
  choose c hct hcd using hc
  have hinj : InjOn c {n | fails n} := by
    have key : ∀ m n, m < n → fails m → c m = c n → False := fun m n hmn hm he => by
      have h1 := failures_separated hL hpick hgap hmn hm
      have h2 := dist_triangle_right (guess n) (guess m) (c n)
      have h3 := hcd n
      have h4 := hcd m
      rw [he] at h4
      linarith
    intro m hm n hn he
    rcases lt_trichotomy m n with h | h | h
    · exact (key m n h hm he).elim
    · exact h
    · exact (key n m h hn he.symm).elim
  have hmaps : MapsTo c {n | fails n} t := fun n _ => hct n
  exact ⟨Finite.of_injOn hmaps hinj ht, ncard_le_ncard_of_injOn c hmaps hinj ht⟩

/-- 上限の具体的な値。5 個の値がそれぞれ区間 `[a i, b i]` にあるなら、一辺 `r` のます目の数でよい。 -/
theorem failures_le_boxes {ι : Type*} [Fintype ι] {a b : ι → ℝ} {r : ℝ} (hr : 0 < r)
    {F : ℕ → (ι → ℝ) → S → E} {y : ℕ → E} {ε : ℝ} {L : NNReal} {guess : ℕ → ι → ℝ} {fails : ℕ → Prop}
    (hL : ∀ n s, LipschitzWith L fun φ => F n φ s) (hpick : ∀ n, guess n ∈ cand (Icc a b) F y ε n)
    (hgap : ∀ n, fails n → ∀ s, ε + L * r < ‖y n - F n (guess n) s‖) :
    {n | fails n}.Finite ∧ {n | fails n}.ncard ≤ ∏ i, (⌊(b i - a i) / r⌋₊ + 1) := by
  classical
  let cell : ℕ → ι → ℕ := fun n i => ⌊(guess n i - a i) / r⌋₊
  let T : Finset (ι → ℕ) := Fintype.piFinset fun i => Finset.range (⌊(b i - a i) / r⌋₊ + 1)
  have hmaps : MapsTo cell {n | fails n} (T : Set (ι → ℕ)) := fun n _ => by
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
    intro i
    exact Nat.floor_le_floor (by gcongr; exact (hpick n).1.2 i)
  have hinj : InjOn cell {n | fails n} := by
    have key : ∀ m n, m < n → fails m → cell m = cell n → False := fun m n hmn hm he => by
      have h1 := failures_separated hL hpick hgap hmn hm
      refine absurd h1 (not_lt.mpr ((dist_pi_le_iff hr.le).mpr fun i => ?_))
      have e : ⌊(guess m i - a i) / r⌋₊ = ⌊(guess n i - a i) / r⌋₊ := congrFun he i
      have pm : 0 ≤ (guess m i - a i) / r := div_nonneg (sub_nonneg.mpr ((hpick m).1.1 i)) hr.le
      have pn : 0 ≤ (guess n i - a i) / r := div_nonneg (sub_nonneg.mpr ((hpick n).1.1 i)) hr.le
      have m1 := Nat.floor_le pm
      have m2 := Nat.lt_floor_add_one ((guess m i - a i) / r)
      have n1 := Nat.floor_le pn
      have n2 := Nat.lt_floor_add_one ((guess n i - a i) / r)
      rw [e] at m1 m2
      have h3 : |(guess n i - a i) / r - (guess m i - a i) / r| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have h4 : (guess n i - a i) / r - (guess m i - a i) / r = (guess n i - guess m i) / r := by ring
      rw [h4, abs_div, abs_of_pos hr, div_le_one hr] at h3
      simpa [Real.dist_eq] using h3
    intro m hm n hn he
    rcases lt_trichotomy m n with h | h | h
    · exact (key m n h hm he).elim
    · exact h
    · exact (key n m h hn he.symm).elim
  refine ⟨Finite.of_injOn hmaps hinj T.finite_toSet, ?_⟩
  have h := ncard_le_ncard_of_injOn cell hmaps hinj T.finite_toSet
  rw [ncard_coe_finset, Fintype.card_piFinset] at h
  simpa only [Finset.card_range] using h

/-- だから、上限より 1 回多く挑戦すれば、その中に必ず成功がある。 -/
theorem exists_success {fails : ℕ → Prop} {N : ℕ} (hfin : {n | fails n}.Finite)
    (hN : {n | fails n}.ncard ≤ N) : ∃ n ≤ N, ¬ fails n := by
  by_contra h
  push Not at h
  have h1 : ((Finset.range (N + 1) : Finset ℕ) : Set ℕ) ⊆ {n | fails n} := fun n hn =>
    h n (by simpa [Nat.lt_succ_iff] using hn)
  have h2 := ncard_le_ncard h1 hfin
  rw [ncard_coe_finset, Finset.card_range] at h2
  omega

/-- 推定の精度は、測定の精度で決まる。値の違いが、最初の状態をどう選んでも、映像に `μ` 倍以上の違いとして
現れるなら、残った候補は、本当の値から `2ε/μ` 以内にある。 -/
theorem estimate_error {K : Set Φ} {F : ℕ → Φ → S → E} {y : ℕ → E} {ε μ : ℝ} (hμ : 0 < μ)
    {truth φ : Φ} {m n : ℕ} (hmn : m < n) (herr : ∃ s, ‖y m - F m truth s‖ ≤ ε)
    (hinfo : ∀ ψ s s', μ * dist ψ truth ≤ ‖F m ψ s - F m truth s'‖) (hφ : φ ∈ cand K F y ε n) :
    dist φ truth ≤ 2 * ε / μ := by
  rw [le_div_iff₀ hμ]
  obtain ⟨s', h0⟩ := herr
  obtain ⟨s, h1⟩ := hφ.2 m hmn
  have h2 : ‖F m φ s - F m truth s'‖ ≤ ‖y m - F m truth s'‖ + ‖y m - F m φ s‖ := by
    simpa using norm_sub_le (y m - F m truth s') (y m - F m φ s)
  linarith [hinfo φ s s']

/-- 学習器の提案を検査する。通らなければ、残った候補の中から選んだ代わりの値を使う。 -/
noncomputable def checked (C : Set Φ) (proposal fallback : Φ) : Φ :=
  open Classical in if proposal ∈ C then proposal else fallback

omit [PseudoMetricSpace Φ] in
/-- 提案がどれほどでたらめでも、検査を通した値は、必ず残った候補に入っている。 -/
theorem checked_mem {C : Set Φ} {proposal fallback : Φ} (h : fallback ∈ C) :
    checked C proposal fallback ∈ C := by
  unfold checked
  split_ifs with hp
  · exact hp
  · exact h

end Learning
