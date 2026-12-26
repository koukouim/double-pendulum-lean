import Data

/-! # 線形化した二重倒立振子：可制御・可観測・LQR・オブザーバ -/

open Matrix Control

namespace Pendulum

/-- 有理数の行列を実数の行列とみなす -/
noncomputable abbrev toR {m n : Type*} (M : Matrix m n ℚ) : Matrix m n ℝ := M.map (Rat.castHom ℝ)

/-- `M = Uᵀ D U`（`D > 0`、`U` は可逆）なら、`M` は実数上で正定値 -/
theorem pos_of_ldl {k : ℕ} {M U Ui : Matrix (Fin k) (Fin k) ℚ} {d : Fin k → ℚ}
    (hM : M = Uᵀ * diagonal d * U) (hU : Ui * U = 1) (hd : ∀ i, 0 < d i) :
    ∀ x, x ≠ 0 → 0 < quad (toR M) x := by
  intro x hx
  have h1 : toR M = (toR U)ᵀ * diagonal (fun i => (d i : ℝ)) * toR U := by
    rw [hM]
    simp only [toR, Matrix.map_mul, transpose_map, diagonal_map (map_zero _)]
    rfl
  have h2 : toR Ui * toR U = 1 := by
    simp only [toR]
    rw [← Matrix.map_mul, hU, Matrix.map_one _ (map_zero _) (map_one _)]
  set y := toR U *ᵥ x with hy
  have hy0 : y ≠ 0 := fun h0 => hx <| by
    have := congrArg (toR Ui *ᵥ ·) (hy.symm.trans h0)
    simpa [mulVec_mulVec, h2] using this
  rw [h1, quad_congr, ← hy]
  have e : quad (diagonal fun i => (d i : ℝ)) y = ∑ i, (d i : ℝ) * y i ^ 2 := by
    simp only [quad, dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
  have hdr : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast hd i
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hdr j).le (sq_nonneg _)) ⟨i, Finset.mem_univ _, ?_⟩
  have : y i ≠ 0 := hi
  have := hdr i
  positivity

/-- 有理数の計算だけで、実数上のリアプノフ証明書が得られる -/
theorem cert_of_ldl {k : ℕ} {A P U Ui W Wi : Matrix (Fin k) (Fin k) ℚ} {d e : Fin k → ℚ}
    (hs : Pᵀ = P) (hP : P = Uᵀ * diagonal d * U) (hU : Ui * U = 1) (hd : ∀ i, 0 < d i)
    (hM : -(Aᵀ * P + P * A) = Wᵀ * diagonal e * W) (hW : Wi * W = 1) (he : ∀ i, 0 < e i) :
    IsLyapunovCert (toR A) (toR P) := by
  refine ⟨by rw [toR, ← transpose_map, hs], pos_of_ldl hP hU hd, fun x hx => ?_⟩
  have h := pos_of_ldl hM hW he x hx
  have e : toR (-(Aᵀ * P + P * A)) = -((toR A)ᵀ * toR P + toR P * toR A) := by
    ext i j
    simp [toR, Matrix.mul_apply]
  rw [e, quad_neg_matrix] at h
  linarith

/-- 可制御：台車を押す力だけで、6 つの状態すべてに影響できる -/
theorem controllable : (ctrb A (fun i => B i 0)).det ≠ 0 := by
  have step : ∀ (j : ℕ) (v w : Fin 6 → ℚ), A ^ j *ᵥ (fun i => B i 0) = v → A *ᵥ v = w →
      A ^ (j + 1) *ᵥ (fun i => B i 0) = w := fun j v w h1 h2 => by
    rw [pow_succ', ← mulVec_mulVec, h1, h2]
  have h0 : A ^ 0 *ᵥ (fun i => B i 0) = fun i => CT i 0 := by
    rw [pow_zero, one_mulVec]; decide +kernel
  have h1 := step 0 _ (fun i => CT i 1) h0 (by decide +kernel)
  have h2 := step 1 _ (fun i => CT i 2) h1 (by decide +kernel)
  have h3 := step 2 _ (fun i => CT i 3) h2 (by decide +kernel)
  have h4 := step 3 _ (fun i => CT i 4) h3 (by decide +kernel)
  have h5 := step 4 _ (fun i => CT i 5) h4 (by decide +kernel)
  have e : ctrb A (fun i => B i 0) = CT := by
    ext i j
    fin_cases j
    · exact congrFun h0 i
    · exact congrFun h1 i
    · exact congrFun h2 i
    · exact congrFun h3 i
    · exact congrFun h4 i
    · exact congrFun h5 i
  rw [e]
  exact det_ne_zero_of_right_inverse (show CT * CTi = 1 by decide +kernel)

/-- 可観測：台車の位置センサ **1 個だけ**でも、6 つの状態すべてを推定できる -/
theorem observable_from_cart : (obsv A (C 0)).det ≠ 0 := by
  have step : ∀ (j : ℕ) (v w : Fin 6 → ℚ), C 0 ᵥ* A ^ j = v → v ᵥ* A = w →
      C 0 ᵥ* A ^ (j + 1) = w := fun j v w h1 h2 => by
    rw [pow_succ, ← vecMul_vecMul, h1, h2]
  have h0 : C 0 ᵥ* A ^ 0 = OB 0 := by
    rw [pow_zero, vecMul_one]; decide +kernel
  have h1 := step 0 _ (OB 1) h0 (by decide +kernel)
  have h2 := step 1 _ (OB 2) h1 (by decide +kernel)
  have h3 := step 2 _ (OB 3) h2 (by decide +kernel)
  have h4 := step 3 _ (OB 4) h3 (by decide +kernel)
  have h5 := step 4 _ (OB 5) h4 (by decide +kernel)
  have e : obsv A (C 0) = OB := by
    ext i j
    fin_cases i
    · exact congrFun h0 j
    · exact congrFun h1 j
    · exact congrFun h2 j
    · exact congrFun h3 j
    · exact congrFun h4 j
    · exact congrFun h5 j
  rw [e]
  exact det_ne_zero_of_right_inverse (show OB * OBi = 1 by decide +kernel)

/-- 角度センサだけでは、台車の位置は見えない（ずらしても出力が変わらない） -/
theorem angles_blind_to_cart :
    A *ᵥ ![1, 0, 0, 0, 0, 0] = 0 ∧ C 1 ⬝ᵥ ![1, 0, 0, 0, 0, 0] = 0
      ∧ C 2 ⬝ᵥ ![1, 0, 0, 0, 0, 0] = 0 := by decide +kernel

/-- LQR 閉ループの証明書 -/
theorem lqr_cert : IsLyapunovCert (toR (A - B * K)) (toR P) :=
  cert_of_ldl (U := UP) (Ui := UPi) (d := DP) (W := UM) (Wi := UMi) (e := DM)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- オブザーバの推定誤差の証明書 -/
theorem observer_cert : IsLyapunovCert (toR (A - L * C)) (toR S) :=
  cert_of_ldl (U := US) (Ui := USi) (d := DS) (W := UN) (Wi := UNi) (e := DN)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **線形化した二重倒立振子は、丸めた LQR ゲインで大域指数安定** -/
theorem lqr_linear_stable : GloballyExpStable fun x => toR (A - B * K) *ᵥ x :=
  linear_stable lqr_cert

theorem toR_sub_mul {m : Type*} [Fintype m] (M : Matrix (Fin 6) (Fin 6) ℚ)
    (X : Matrix (Fin 6) m ℚ) (Y : Matrix m (Fin 6) ℚ) :
    toR (M - X * Y) = toR M - toR X * toR Y := by
  ext i j; simp [toR, Matrix.mul_apply]

/-- **オブザーバ併用でも全体が大域指数安定**（分離定理の適用） -/
theorem lqg_linear_stable :
    GloballyExpStable fun x => observerLoop (toR A) (toR B) (toR C) (toR K) (toR L) *ᵥ x := by
  obtain ⟨_, h⟩ := separation_lyapunov (toR_sub_mul A B K ▸ lqr_cert)
    (toR_sub_mul A L C ▸ observer_cert)
  exact linear_stable h

end Pendulum
