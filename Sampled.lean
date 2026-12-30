import Linear
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # 1 枚の画像だけでは、立てられない（1 コマごとに力を固定する場合） -/

open Matrix NormedSpace

namespace Control

/-- 離れていく成分がある：絶対値が 1 より大きい固有値が、少なくとも 1 つある -/
def HasGrowingMode {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), 1 < ‖z‖

theorem prod_norm_le_one (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | zero => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have h1 := hs a (Multiset.mem_cons_self a s)
    have h2 := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    nlinarith [norm_nonneg a, norm_nonneg s.prod]

theorem sum_norm_le_card (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) :
    ‖s.sum‖ ≤ Multiset.card s := by
  induction s using Multiset.induction_on with
  | zero => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := hs a (Multiset.mem_cons_self a s)
    have h2 := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have h3 := norm_add_le a s.sum
    push_cast
    linarith

/-- 離れていく成分がなければ、行列式は 1 以下で、対角の和は次元以下 -/
theorem det_trace_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : ¬ HasGrowingMode M) :
    M.det ≤ 1 ∧ M.trace ≤ n := by
  set N := M.map (algebraMap ℝ ℂ) with hN
  have hr : ∀ z ∈ N.charpoly.roots, ‖z‖ ≤ 1 := fun z hz => by
    by_contra hz1
    exact h ⟨z, mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz),
      not_le.mp hz1⟩
  have hc : Multiset.card N.charpoly.roots = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hd : (M.det : ℂ) = N.charpoly.roots.prod := by
    rw [← det_eq_prod_roots_charpoly, hN]
    exact RingHom.map_det (algebraMap ℝ ℂ) M
  have ht : (M.trace : ℂ) = N.charpoly.roots.sum := by
    rw [← trace_eq_sum_roots_charpoly, hN]
    simp [Matrix.trace]
  have h1 := prod_norm_le_one _ hr
  have h2 := sum_norm_le_card _ hr
  rw [← hd, Complex.norm_real] at h1
  rw [← ht, Complex.norm_real, hc] at h2
  exact ⟨(le_abs_self _).trans h1, (le_abs_self _).trans h2⟩

/-- 成分がすべて 0 以上の行列なら、指数関数の対角成分は `1 + (M²の対角成分) / 2` 以上 -/
theorem le_exp_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : ∀ i j, 0 ≤ M i j) (i : ι) :
    1 + (M ^ 2) i i / 2 ≤ exp M i i ∧ 0 ≤ (M ^ 2) i i := by
  refine ⟨?_, ?_⟩
  rotate_left
  · have e : (M ^ 2) i i = ∑ l, M i l * M l i := by rw [pow_two]; exact Matrix.mul_apply
    exact le_of_le_of_eq (Finset.sum_nonneg fun l _ => mul_nonneg (h i l) (h l i)) e.symm
  have hp : ∀ k : ℕ, ∀ i j, 0 ≤ (M ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      have e : (M ^ 0) i j = if i = j then 1 else 0 := by rw [pow_zero]; exact Matrix.one_apply
      refine le_of_le_of_eq ?_ e.symm
      split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      have e : (M ^ (k + 1)) i j = ∑ l, (M ^ k) i l * M l j := by
        rw [pow_succ]; exact Matrix.mul_apply
      refine le_of_le_of_eq ?_ e.symm
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (h l j)
  let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  have hs := exp_series_hasSum_exp' (𝕂 := ℝ) M
  have he : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • M ^ k) i i) (exp M i i) :=
    hs.map (Matrix.entryAddMonoidHom ℝ i i) (continuous_id.matrix_elem i i)
  have h3 := sum_le_hasSum (Finset.range 3) (fun k _ => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hp k i i)) he
  have e0 : (M ^ 0) i i = 1 := by rw [pow_zero]; exact Matrix.one_apply_eq i
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Matrix.smul_apply, smul_eq_mul, e0]
    at h3
  have h1 := hp 1 i i
  norm_num [Nat.factorial] at h3
  rw [pow_one] at h1
  linarith

/-- 左から掛けて 0 になる行列は、指数関数に掛けても何も変えない -/
theorem mul_exp_of_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : Matrix ι ι ℝ}
    (h : N * M = 0) : N * exp M = N := by
  let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  have hs := (exp_series_hasSum_exp' (𝕂 := ℝ) M).mul_left N
  have h1 := hasSum_single (f := fun k : ℕ => N * ((k.factorial : ℝ)⁻¹ • M ^ k)) 0 fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]
  have h2 := hs.unique h1
  rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, mul_one] at h2
  exact h2

end Control

open Control

namespace Pendulum

/-- 状態と、固定した力をまとめた 7 次元の系。力は 1 コマの間変わらない -/
noncomputable def held : Matrix (Fin 6 ⊕ Fin 1) (Fin 6 ⊕ Fin 1) ℝ :=
  fromBlocks (toR A) (toR B) 0 0

/-- 1 コマ（`h` 秒）後の状態は `Ah h * x + Bh h * u` -/
noncomputable def Ah (h : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := (exp (h • held)).toBlocks₁₁
noncomputable def Bh (h : ℝ) : Matrix (Fin 6) (Fin 1) ℝ := (exp (h • held)).toBlocks₁₂

theorem exp_held (h : ℝ) : exp (h • held) = fromBlocks (Ah h) (Bh h) 0 1 := by
  have hz : (fromBlocks 0 0 0 1 : Matrix (Fin 6 ⊕ Fin 1) (Fin 6 ⊕ Fin 1) ℝ) * (h • held) = 0 := by
    rw [mul_smul_comm, held, fromBlocks_multiply]; simp
  have e := mul_exp_of_mul_eq_zero hz
  rw [← fromBlocks_toBlocks (exp (h • held)), fromBlocks_multiply] at e
  simp only [Matrix.zero_mul, Matrix.one_mul, zero_add] at e
  obtain ⟨-, -, h1, h2⟩ := fromBlocks_inj.mp e
  conv_lhs => rw [← fromBlocks_toBlocks (exp (h • held)), h1, h2]
  rfl

/-- 速度の向きを裏返す行列 -/
def Rev : Matrix (Fin 6) (Fin 6) ℝ := diagonal ![1, 1, 1, -1, -1, -1]

theorem Rev_mul_Rev : Rev * Rev = 1 := by
  rw [Rev, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; fin_cases i <;> simp

/-- 逆再生：1 コマ進めてから裏返して進めると、元に戻る -/
theorem step_reverse (h : ℝ) : Ah h * (Rev * Ah h * Rev) = 1 ∧ Ah h * (Rev * Bh h) = -Bh h := by
  set R : Matrix (Fin 6 ⊕ Fin 1) (Fin 6 ⊕ Fin 1) ℝ := fromBlocks Rev 0 0 1 with hR
  have hRR : R * R = 1 := by
    rw [hR, fromBlocks_multiply]; simp [Rev_mul_Rev, fromBlocks_one]
  have hinv : R⁻¹ = R := inv_eq_right_inv hRR
  have hu : IsUnit R := IsUnit.of_mul_eq_one R hRR
  have hc : R * (h • held) * R = -(h • held) := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_neg, hR, held, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_neg]
    congr 2
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Rev, toR, A, diagonal_mul, mul_diagonal]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Rev, toR, B, diagonal_mul]
    · simp
    · simp
  have he : R * exp (h • held) * R = (exp (h • held))⁻¹ := by
    have := Matrix.exp_conj R (h • held) hu
    rw [hinv, hc, Matrix.exp_neg] at this
    exact this.symm
  have h1 : exp (h • held) * (R * exp (h • held) * R) = 1 := by
    rw [he]; exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
  rw [exp_held, hR, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply,
    ← fromBlocks_one] at h1
  obtain ⟨a, b, -, -⟩ := fromBlocks_inj.mp h1
  constructor
  · simpa using a
  · have b' : Ah h * (Rev * Bh h) + Bh h = 0 := by simpa using b
    exact eq_neg_of_add_eq_zero_left b'

theorem det_Ah (h : ℝ) : (Ah h).det = 1 := by
  have h2 : ((Ah h).det) ^ 2 = 1 := by
    have e := congrArg det (step_reverse h).1
    have s := congrArg det Rev_mul_Rev
    rw [det_mul, det_one] at s
    rw [det_mul, det_mul, det_mul, det_one] at e
    linear_combination e - (Ah h).det ^ 2 * s
  have hh : Ah h = Ah (h / 2) * Ah (h / 2) := by
    have e : exp (h • held) = exp ((h / 2) • held) * exp ((h / 2) • held) := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
    rw [exp_held, exp_held, fromBlocks_multiply] at e
    simpa using (fromBlocks_inj.mp e).1
  have h3 : 0 ≤ (Ah h).det := by rw [hh, det_mul]; exact mul_self_nonneg _
  have h4 : ((Ah h).det - 1) * ((Ah h).det + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h4 with h5 | h5 <;> linarith

/-- 放っておくと倒れる系なので、1 コマの対角の和は 6 より大きい -/
theorem trace_Ah {h : ℝ} (hh : 0 < h) : 6 < (Ah h).trace := by
  -- 下の棒の符号を裏返すと、すべての成分が 0 以上になる
  set d : Fin 6 ⊕ Fin 1 → ℝ := Sum.elim ![1, -1, 1, 1, -1, 1] ![1] with hd
  have hdd : ∀ i, d i * d i = 1 := by
    rintro (i | i) <;> fin_cases i <;> simp [hd]
  have hDD : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; exact hdd i
  have hinv : (diagonal d)⁻¹ = diagonal d := inv_eq_right_inv hDD
  set M := diagonal d * (h • held) * diagonal d with hM
  have hn : ∀ i j, 0 ≤ M i j := by
    have key : ∀ i j, 0 ≤ d i * held i j * d j := by
      rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        norm_num [hd, held, toR, A, B]
    intro i j
    rw [hM, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    have := mul_nonneg hh.le (key i j)
    linarith
  have hi : ∀ i, exp M i i = exp (h • held) i i := fun i => by
    have h2 := Matrix.exp_conj (diagonal d) (h • held) (IsUnit.of_mul_eq_one _ hDD)
    rw [hinv, ← hM] at h2
    rw [h2, mul_diagonal, diagonal_mul]
    linear_combination (exp (h • held) i i) * hdd i
  have hs : ∀ i : Fin 6, 1 ≤ Ah h i i := fun i => by
    have h1 := le_exp_diag hn (Sum.inl i)
    rw [hi] at h1
    have : Ah h i i = exp (h • held) (Sum.inl i) (Sum.inl i) := rfl
    linarith [h1.1, h1.2]
  -- 下の棒の対角成分だけは、1 より真に大きい
  have h1 : 1 < Ah h 1 1 := by
    have h1 := (le_exp_diag hn (Sum.inl 1)).1
    rw [hi] at h1
    have e : (M ^ 2) (Sum.inl 1) (Sum.inl 1) = h ^ 2 * (1176 / 25) := by
      have e1 : M ^ 2 = h ^ 2 • (diagonal d * (held * held) * diagonal d) := by
        rw [hM, pow_two, pow_two]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Matrix.mul_assoc]
        rw [Matrix.mul_assoc _ (diagonal d) (diagonal d), hDD, Matrix.mul_one]
      rw [e1, Matrix.smul_apply, mul_diagonal, diagonal_mul, held, fromBlocks_multiply]
      norm_num [hd, toR, A, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [e] at h1
    have : Ah h 1 1 = exp (h • held) (Sum.inl 1) (Sum.inl 1) := rfl
    have : 0 < h ^ 2 := by positivity
    linarith
  calc (6 : ℝ) = ∑ _i : Fin 6, (1 : ℝ) := by simp
    _ < _ := Finset.sum_lt_sum (fun i _ => hs i) ⟨1, Finset.mem_univ _, h1⟩

/-- **定理 2**：1 枚の画像から位置と角度を読み、それに比例する力を 1 コマ固定する。どんな長さの
コマでも、どんなゲイン `k` でも、直立から離れていく成分が必ず残る -/
theorem one_picture_sampled_grows {h : ℝ} (hh : 0 < h) (k : Matrix (Fin 1) (Fin 3) ℝ) :
    HasGrowingMode (Ah h + Bh h * (k * toR C)) := by
  by_contra hs
  obtain ⟨hdet, htr⟩ := det_trace_le hs
  set F := k * toR C with hF
  have hFS : F * Rev = F := by
    have : toR C * Rev = toR C := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Rev, toR, C, mul_diagonal]
    rw [hF, Matrix.mul_assoc, this]
  have e1 : Ah h + Bh h * F = Ah h * (1 - (Rev * Bh h) * F) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (Ah h), (step_reverse h).2,
      Matrix.neg_mul, sub_neg_eq_add]
  have e2 : (Ah h + Bh h * F).det = 1 - (F * Bh h) 0 0 := by
    rw [e1, det_mul, det_Ah, one_mul, det_one_sub_mul_comm, ← Matrix.mul_assoc, hFS, det_fin_one]
    simp
  have e3 : (Ah h + Bh h * F).trace = (Ah h).trace + (F * Bh h) 0 0 := by
    rw [trace_add, trace_mul_comm, trace_fin_one]
  have := trace_Ah hh
  rw [e2] at hdet
  rw [e3] at htr
  push_cast at htr
  linarith

end Pendulum
