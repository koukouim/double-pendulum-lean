import Nonlinear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # 1 枚の画像だけでは、立てられない（力を絶え間なく変えられる場合） -/

open Set Filter Topology

namespace Control

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `x` は、時刻 0 から `T` まで `x' = g x` に従って動く -/
def MovesOn (g : X → X) (x : ℝ → X) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt x (g (x t)) (Icc 0 T) t

/-- 安定：十分近くから始めれば、動いている間ずっと、望んだ近さにとどまる -/
def StaysNear (g : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ T, 0 ≤ T → ∀ x, MovesOn g x T → ‖x 0‖ < δ → ∀ t ∈ Icc 0 T, ‖x t‖ < ε

/-- 逆再生しても同じ法則に従う：`R` は速度の向きを裏返す操作 -/
structure Reversible (g : X → X) (R : X →L[ℝ] X) : Prop where
  norm_eq : ∀ x, ‖R x‖ = ‖x‖
  rev : ∀ x, g (R x) = -R (g x)

/-- 動きを逆再生したものも、同じ法則に従う動きである -/
theorem MovesOn.reverse {g : X → X} {R : X →L[ℝ] X} (hR : Reversible g R) {x : ℝ → X} {T : ℝ}
    (hx : MovesOn g x T) : MovesOn g (fun t => R (x (T - t))) T := by
  intro t ht
  have hm : MapsTo (fun s => T - s) (Icc 0 T) (Icc 0 T) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 : HasDerivWithinAt (fun s => T - s) (-1) (Icc 0 T) t := by
    simpa using (hasDerivWithinAt_id t (Icc 0 T)).const_sub T
  have h2 := (hx (T - t) (hm ht)).scomp t h1 hm
  have h3 := R.hasFDerivAt.comp_hasDerivWithinAt t h2
  have e : R ((-1 : ℝ) • g (x (T - t))) = g (R (x (T - t))) := by
    rw [hR.rev, map_smul, neg_one_smul]
  rw [← e]
  exact h3

/-- 逆再生できる系が安定なら、原点以外から原点へ近づいていく動きは存在しない -/
theorem no_approach {g : X → X} {R : X →L[ℝ] X} (hR : Reversible g R) (hs : StaysNear g)
    {x : ℝ → X} (hx : ∀ T, 0 ≤ T → MovesOn g x T) (hlim : Tendsto x atTop (𝓝 0)) : x 0 = 0 := by
  by_contra h0
  obtain ⟨δ, hδ, h⟩ := hs ‖x 0‖ (norm_pos_iff.mpr h0)
  obtain ⟨T, hT, hT0⟩ := ((Metric.tendsto_nhds.mp hlim δ hδ).and (eventually_ge_atTop 0)).exists
  have h1 := h T hT0 _ ((hx T hT0).reverse hR) (by simpa [hR.norm_eq] using hT) T ⟨hT0, le_rfl⟩
  simp [hR.norm_eq] at h1

end Control

open Control

namespace Pendulum

/-- 速度の向きだけを裏返す -/
noncomputable def flip : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (![1, 1, 1, -1, -1, -1] i : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i

theorem flip_apply (x : Fin 6 → ℝ) : flip x = ![x 0, x 1, x 2, -x 3, -x 4, -x 5] := by
  ext i
  fin_cases i <;> simp [flip]

/-- 1 枚の画像に写るもの：台車の位置と 2 本の棒の角度。速度は写らない -/
def pose (x : Fin 6 → ℝ) : Fin 3 → ℝ := ![x 0, x 1, x 2]

/-- カメラ `camera` が撮った 1 枚の画像を `brain` に渡し、出てきた力で台車を押す -/
noncomputable def onePictureLoop {Picture : Type*} (camera : (Fin 3 → ℝ) → Picture)
    (brain : Picture → ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  plant x (brain (camera (pose x)))

theorem plant_flip (x : Fin 6 → ℝ) (u : ℝ) : plant (flip x) u = -flip (plant x u) := by
  rw [flip_apply, flip_apply]
  ext i
  fin_cases i <;> simp [plant, num₀, num₁, num₂, den]

theorem onePictureLoop_reversible {Picture : Type*} (camera : (Fin 3 → ℝ) → Picture)
    (brain : Picture → ℝ) : Reversible (onePictureLoop camera brain) flip where
  norm_eq x := by
    rw [flip_apply]
    simp only [Pi.norm_def]
    congr 1
    refine Finset.sup_congr rfl fun i _ => ?_
    fin_cases i <;> simp
  rev x := by
    have h : pose (flip x) = pose x := by rw [flip_apply]; simp [pose]
    rw [onePictureLoop, h, plant_flip, onePictureLoop]

/-- **定理 1**：どんなカメラと、どんなに賢い `brain` を使っても、1 枚の画像だけから力を決めるなら、
振子が直立の近くにとどまるとき、直立へ近づいていく動きは 1 つもない（最初から直立で静止している場合を除く） -/
theorem one_picture_never_approaches {Picture : Type*} (camera : (Fin 3 → ℝ) → Picture)
    (brain : Picture → ℝ) (hs : StaysNear (onePictureLoop camera brain)) {x : ℝ → Fin 6 → ℝ}
    (hx : ∀ T, 0 ≤ T → MovesOn (onePictureLoop camera brain) x T)
    (hlim : Tendsto x atTop (𝓝 0)) : x 0 = 0 :=
  no_approach (onePictureLoop_reversible camera brain) hs hx hlim

end Pendulum
