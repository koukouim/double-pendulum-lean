import AdaptiveData
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # 二次形式と、パラメータの範囲についての補題 -/

open Matrix Filter Topology

namespace Adaptive
variable {n : Type*} [Fintype n]

/-- 二次形式 `zᵀ P z` -/
def qf (P : Matrix n n ℝ) (z : n → ℝ) : ℝ := z ⬝ᵥ (P *ᵥ z)

theorem qf_smul (P : Matrix n n ℝ) (r : ℝ) (z : n → ℝ) : qf P (r • z) = r ^ 2 * qf P z := by
  simp only [qf, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

theorem bil_comm {P : Matrix n n ℝ} (hP : Pᵀ = P) (a b : n → ℝ) :
    a ⬝ᵥ (P *ᵥ b) = b ⬝ᵥ (P *ᵥ a) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]

/-- 二次形式を直線に沿って展開した式 -/
theorem qf_line {P : Matrix n n ℝ} (hP : Pᵀ = P) (a b : n → ℝ) (r t : ℝ) :
    qf P (r • a + t • b) = r ^ 2 * qf P a + 2 * r * t * (a ⬝ᵥ (P *ᵥ b)) + t ^ 2 * qf P b := by
  have h := bil_comm hP a b
  simp only [qf, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [← h]; ring

/-- 半正定値の二次形式は凸である -/
theorem qf_convex {P : Matrix n n ℝ} (hP : Pᵀ = P) (h0 : ∀ z, 0 ≤ qf P z) (a b : n → ℝ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    qf P ((1 - s) • a + s • b) ≤ (1 - s) * qf P a + s * qf P b := by
  have h1 := h0 ((1 : ℝ) • a + (-1 : ℝ) • b)
  rw [qf_line hP] at h1 ⊢
  nlinarith [mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) h1]

/-- ヤングの不等式：足し算の影響を 2 つに分ける -/
theorem qf_add_le {P : Matrix n n ℝ} (hP : Pᵀ = P) (h0 : ∀ z, 0 ≤ qf P z) (a b : n → ℝ)
    {δ : ℝ} (hδ : 0 < δ) : qf P (a + b) ≤ (1 + δ) * qf P a + (1 + 1 / δ) * qf P b := by
  have h1 := h0 (δ • a + (-1 : ℝ) • b)
  have h2 := qf_line hP a b 1 1
  rw [one_smul, one_smul] at h2
  rw [qf_line hP] at h1
  rw [h2]
  have h3 : 0 ≤ (δ ^ 2 * qf P a + 2 * δ * (-1) * (a ⬝ᵥ (P *ᵥ b)) + (-1) ^ 2 * qf P b) / δ :=
    div_nonneg h1 hδ.le
  have h4 : (δ ^ 2 * qf P a + 2 * δ * (-1) * (a ⬝ᵥ (P *ᵥ b)) + (-1) ^ 2 * qf P b) / δ
      = δ * qf P a - 2 * (a ⬝ᵥ (P *ᵥ b)) + 1 / δ * qf P b := by field_simp; ring
  rw [h4] at h3
  linarith

/-- コーシー・シュワルツ：`s = P⁻¹a` とすると `(a·z)² ≤ (a·s) · zᵀPz` -/
theorem sq_dot_le {P : Matrix n n ℝ} (hP : Pᵀ = P) (h0 : ∀ z, 0 ≤ qf P z) {a s : n → ℝ}
    (hs : P *ᵥ s = a) (z : n → ℝ) : (a ⬝ᵥ z) ^ 2 ≤ (a ⬝ᵥ s) * qf P z := by
  have e1 : z ⬝ᵥ (P *ᵥ s) = a ⬝ᵥ z := by rw [hs, dotProduct_comm]
  have e2 : qf P s = a ⬝ᵥ s := by rw [qf, hs, dotProduct_comm]
  have hq : ∀ r t : ℝ, 0 ≤ r ^ 2 * qf P z + 2 * r * t * (a ⬝ᵥ z) + t ^ 2 * (a ⬝ᵥ s) := fun r t => by
    have := h0 (r • z + t • s); rwa [qf_line hP, e1, e2] at this
  have hz := h0 z
  rcases hz.eq_or_lt with h | h
  · have ha := hq ((a ⬝ᵥ s) + 1) (-(a ⬝ᵥ z))
    have hs0 : 0 ≤ a ⬝ᵥ s := e2 ▸ h0 s
    rw [← h] at ha ⊢
    nlinarith [sq_nonneg (a ⬝ᵥ z)]
  · have h1 := hq (a ⬝ᵥ z) (-(qf P z))
    have h2 : 0 ≤ qf P z * ((a ⬝ᵥ s) * qf P z - (a ⬝ᵥ z) ^ 2) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right h2 h]

/-- 線分の上で、両端を結ぶ直線より下にある -/
def SegConvex (h : ℝ → ℝ) : Prop :=
  ∀ a b s : ℝ, 0 ≤ s → s ≤ 1 → h ((1 - s) * a + s * b) ≤ (1 - s) * h a + s * h b

theorem SegConvex.le {h : ℝ → ℝ} (hc : SegConvex h) {a b t B : ℝ} (hab : a < b)
    (hta : a ≤ t) (htb : t ≤ b) (ha : h a ≤ B) (hb : h b ≤ B) : h t ≤ B := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hs0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr hta) hd.le
  have hs1 : (t - a) / (b - a) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have h1 := hc a b _ hs0 hs1
  have e : (1 - (t - a) / (b - a)) * a + (t - a) / (b - a) * b = t := by field_simp; ring
  rw [e] at h1
  nlinarith [mul_le_mul_of_nonneg_left hb hs0, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs1)]

/-- **直方体の 8 つの頂点で成り立つ上界は、直方体の全体で成り立つ** -/
theorem box_le {h : ℝ → ℝ → ℝ → ℝ} {lo hi : Fin 3 → ℝ} {B : ℝ} (hlt : ∀ i, lo i < hi i)
    (c1 : ∀ y z, SegConvex fun x => h x y z) (c2 : ∀ x z, SegConvex fun y => h x y z)
    (c3 : ∀ x y, SegConvex fun z => h x y z)
    (h000 : h (lo 0) (lo 1) (lo 2) ≤ B) (h001 : h (lo 0) (lo 1) (hi 2) ≤ B)
    (h010 : h (lo 0) (hi 1) (lo 2) ≤ B) (h011 : h (lo 0) (hi 1) (hi 2) ≤ B)
    (h100 : h (hi 0) (lo 1) (lo 2) ≤ B) (h101 : h (hi 0) (lo 1) (hi 2) ≤ B)
    (h110 : h (hi 0) (hi 1) (lo 2) ≤ B) (h111 : h (hi 0) (hi 1) (hi 2) ≤ B)
    {p : Fin 3 → ℝ} (hp : ∀ i, lo i ≤ p i ∧ p i ≤ hi i) : h (p 0) (p 1) (p 2) ≤ B :=
  (c1 _ _).le (hlt 0) (hp 0).1 (hp 0).2
    ((c2 _ _).le (hlt 1) (hp 1).1 (hp 1).2
      ((c3 _ _).le (hlt 2) (hp 2).1 (hp 2).2 h000 h001)
      ((c3 _ _).le (hlt 2) (hp 2).1 (hp 2).2 h010 h011))
    ((c2 _ _).le (hlt 1) (hp 1).1 (hp 1).2
      ((c3 _ _).le (hlt 2) (hp 2).1 (hp 2).2 h100 h101)
      ((c3 _ _).le (hlt 2) (hp 2).1 (hp 2).2 h110 h111))

/-- 縮みながら小さくなる外乱を受ける列は 0 に収束する -/
theorem tendsto_zero_of_contract {r d : ℕ → ℝ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr : ∀ k, 0 ≤ r k) (h : ∀ k, r (k + 1) ≤ a * r k + d k) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro e he
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd ((1 - a) * (e / 2)) (by positivity)
  have key : ∀ m, r (N + m) ≤ a ^ m * r N + e / 2 := by
    intro m
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have h2 := h (N + m)
      have h3 := hN (N + m) (by omega)
      rw [Real.dist_eq, sub_zero] at h3
      have h4 := (abs_lt.mp h3).2
      have h5 := mul_le_mul_of_nonneg_left ih ha0
      calc r (N + (m + 1)) ≤ a * r (N + m) + d (N + m) := h2
        _ ≤ a ^ (m + 1) * r N + e / 2 := by rw [pow_succ]; nlinarith
  have hp : Tendsto (fun m => a ^ m * r N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const (r N)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hp (e / 2) (by positivity)
  refine ⟨N + M, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = N + m := ⟨k - N, by omega⟩
  have h6 := hM m (by omega)
  rw [Real.dist_eq, sub_zero] at h6 ⊢
  rw [abs_of_nonneg (hr _)]
  linarith [key m, (abs_lt.mp h6).2]

end Adaptive
