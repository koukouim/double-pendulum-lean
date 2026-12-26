import Tube

/-! # 全体の定理：質量とモータの力に誤差がある二重倒立振子 -/

open Matrix Filter Topology

namespace Adaptive

/-- 推定誤差の行列のべき乗（固有値はどちらも 1/2） -/
theorem N_pow (k : ℕ) : N ^ k = (1 / 2 : ℝ) ^ k •
    !![1 - (k : ℝ), k / 25; -(25 * k), 1 + (k : ℝ)] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, pow_succ (1 / 2 : ℝ) k, mul_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [N, Matrix.mul_apply, Fin.sum_univ_two]
      ring

theorem N_pow_tendsto (i j : Fin 2) : Tendsto (fun k => (N ^ k) i j) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    refine tendsto_zero_of_contract (a := 1 / 2) (d := fun k => 1 / 2 * (1 / 2 : ℝ) ^ k)
      (by norm_num) (by norm_num) (fun k => by positivity) (fun k => ?_)
      (by have := h0.const_mul (1 / 2 : ℝ); rwa [mul_zero] at this)
    rw [pow_succ]; push_cast; linarith
  have h : ∀ a b : ℝ, Tendsto (fun k : ℕ => a * (1 / 2 : ℝ) ^ k + b * ((k : ℝ) * (1 / 2 : ℝ) ^ k))
      atTop (𝓝 0) := fun a b => by simpa using (h0.const_mul a).add (h1.const_mul b)
  simp only [N_pow, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · exact (h 1 (-1)).congr fun k => by simp; ring
  · exact (h 0 (1 / 25)).congr fun k => by simp; ring
  · exact (h 0 (-25)).congr fun k => by simp; ring
  · exact (h 1 1).congr fun k => by simp; ring

/-- 推定誤差は、入力や学習器が何であっても 0 に近づく -/
theorem Run.err_tendsto {p x z u} (h : Run p x z u) (i : Fin 3) (j : Fin 2) :
    Tendsto (fun k => axis (x k - est p (z k)) i j) atTop (𝓝 0) := by
  have e : ∀ k, axis (x k - est p (z k)) i j = (N ^ k) j 0 * axis (x 0 - est p (z 0)) i 0
      + (N ^ k) j 1 * axis (x 0 - est p (z 0)) i 1 := fun k => by
    rw [h.err, mulVec, dotProduct, Fin.sum_univ_two]
  refine Tendsto.congr (fun k => (e k).symm) ?_
  simpa using ((N_pow_tendsto j 0).mul_const _).add ((N_pow_tendsto j 1).mul_const _)

/-- 時刻 `k` に、推定誤差が取りうる範囲 -/
def errSet (a b : Fin 3 → ℝ) (k : ℕ) : Set (Fin 3 → ℝ) := {e | ∀ i, |e i| ≤ eta a b k i}

/-- 監督器つきの制御。`prop` は学習器の提案（何でもよい）、`extra` は採用の追加条件 -/
structure Supervised (p : Fin 3 → ℝ) (a b : Fin 3 → ℝ) (x : ℕ → Fin 6 → ℝ) (z : ℕ → Fin 8 → ℝ)
    (π prop : ℕ → Plan (Fin 8 → ℝ) ℝ) (extra : ℕ → Prop) : Prop where
  run : Run p x z fun k => Kz (z k) + (π k).c 0
  mem : p ∈ Box
  pos : ∀ i, |axis (x 0 - est p (z 0)) i 0| ≤ a i
  vel : ∀ i, |axis (x 0 - est p (z 0)) i 1| ≤ b i
  start : Valid step (errSet a b) SafeP 0 Box (z 0) (π 0)
  next : ∀ k, π (k + 1) = supervise
    (Valid step (errSet a b) SafeP (k + 1) (ident Box x z (eta a b) (k + 1)) (z (k + 1))
      (prop (k + 1)) ∧ extra k) (prop (k + 1)) (π k)

variable {p a b x z π prop extra}

theorem Supervised.z_step (h : Supervised p a b x z π prop extra) (k : ℕ) :
    z (k + 1) = step p (fun i => axis (x k - est p (z k)) i 0) (z k) ((π k).c 0) := by
  rw [h.run.filt, filt_eq_step]

/-- **全体の定理 (i) 安全性**：`Box` のどの `p` でも、学習器が何を提案しても、力の指令値は 20 N 以内、
台車と角度は「1 m・0.2 rad ＋ その時点の推定誤差の上限」以内にとどまる -/
theorem Supervised.safe (h : Supervised p a b x z π prop extra) (k : ℕ) :
    |Kz (z k) + (π k).c 0| ≤ 20 ∧ |x k 0| ≤ 1 + eta a b k 0 ∧
      |x k 2| ≤ 1 / 5 + eta a b k 1 ∧ |x k 4| ≤ 1 / 5 + eta a b k 2 := by
  have hs := (always_safe (f := step) (D := errSet a b) (Safe := SafeP)
    (Θ := ident Box x z (eta a b)) (ident_antitone _ _ _ _) (θ := p)
    (fun k => true_mem_ident h.run h.mem h.pos h.vel k)
    (w := fun k i => axis (x k - est p (z k)) i 0) (fun k => h.run.pos_err h.pos h.vel k)
    h.start h.z_step h.next k).2
  obtain ⟨hu, hx⟩ := hs
  obtain ⟨h0, h1, h2⟩ := hx p h.mem
  have e := h.run.pos_err h.pos h.vel k
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp only [axis, meas, cons_val, Pi.sub_apply] at e0 e1 e2 h0 h1 h2
  refine ⟨hu, ?_, ?_, ?_⟩
  · have := abs_add_le (x k 0 - est p (z k) 0) (est p (z k) 0); rw [sub_add_cancel] at this; linarith
  · have := abs_add_le (x k 2 - est p (z k) 2) (est p (z k) 2); rw [sub_add_cancel] at this; linarith
  · have := abs_add_le (x k 4 - est p (z k) 4) (est p (z k) 4); rw [sub_add_cancel] at this; linarith

/-- **全体の定理 (ii) 直立への復帰**：さらに、計画のコスト `J` が毎回、使った補正の 2 乗以上
減るような提案だけを採用すれば、振子は直立に戻る -/
theorem Supervised.upright (h : Supervised p a b x z π prop extra) {J : ℕ → ℝ}
    (hJ : ∀ k, 0 ≤ J k) (hdec : ∀ k, J (k + 1) + (π k).c 0 ^ 2 ≤ J k) :
    Tendsto x atTop (𝓝 0) := by
  have he : Tendsto (fun k i => axis (x k - est p (z k)) i 0) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => h.run.err_tendsto i 0
  have hz : Tendsto z atTop (𝓝 0) := step_tendsto h.mem h.z_step (correction_tendsto hJ hdec) he
  have hest : Tendsto (fun k => est p (z k)) atTop (𝓝 0) := by
    have hc : Continuous fun z => est p z := by unfold est mulVec dotProduct; fun_prop
    simpa [est, Function.comp_def] using (hc.tendsto 0).comp hz
  have hd : Tendsto (fun k => x k - est p (z k)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact h.run.err_tendsto 0 0
    · exact h.run.err_tendsto 0 1
    · exact h.run.err_tendsto 1 0
    · exact h.run.err_tendsto 1 1
    · exact h.run.err_tendsto 2 0
    · exact h.run.err_tendsto 2 1
  simpa using hd.add hest

end Adaptive
