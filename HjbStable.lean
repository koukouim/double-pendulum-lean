import Hjb

/-! # HJB 方程式の解は、そのままリアプノフ関数になる

モデルは線形化しない。`V` は「残りのコスト」、`ℓ` は「いま払うコスト」。 -/

open Set Filter Topology

namespace Control

/-! ## 力に上限があるときの、HJB の最小化 -/
section MinInput
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **1 本の制御則**：`u = -(1/2R) ∇V·g` を、力の上限 `±M` で止めたもの -/
noncomputable def hjbInput (V' : E → E →L[ℝ] ℝ) (g : E → E) (R M : ℝ) (y : E) : ℝ :=
  max (-M) (min M (-(V' y (g y)) / (2 * R)))

theorem abs_hjbInput_le {V' : E → E →L[ℝ] ℝ} {g : E → E} {R M : ℝ} (hM : 0 ≤ M) (y : E) :
    |hjbInput V' g R M y| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- **定理 1**：この制御則は、上限の中のどんな力 `w` よりも、「残額の変化 + いま払う額」を小さくする -/
theorem hjbInput_min {V' : E → E →L[ℝ] ℝ} {f₀ g : E → E} {R M : ℝ} (hR : 0 < R) (y : E) {w : ℝ}
    (hw : |w| ≤ M) :
    V' y (f₀ y + hjbInput V' g R M y • g y) + R * hjbInput V' g R M y ^ 2 ≤
      V' y (f₀ y + w • g y) + R * w ^ 2 := by
  obtain ⟨w1, w2⟩ := abs_le.mp hw
  set β := V' y (g y) with hβ
  obtain ⟨s, hs⟩ : ∃ s, s = -β / (2 * R) := ⟨_, rfl⟩
  have hs' : β = -(2 * R * s) := by rw [hs]; field_simp
  have hu : hjbInput V' g R M y = max (-M) (min M s) := by rw [hs]; rfl
  simp only [map_add, map_smul, smul_eq_mul, ← hβ, hu, hs']
  have key : 0 ≤ (w - max (-M) (min M s)) * (max (-M) (min M s) - s) := by
    rcases le_total s (-M) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h]
      exact mul_nonneg (by linarith) (by linarith)
    · rcases le_total s M with h' | h'
      · rw [min_eq_right h', max_eq_right h]; simp
      · rw [min_eq_left h', max_eq_right (by linarith)]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  nlinarith [mul_nonneg hR.le (sq_nonneg (w - max (-M) (min M s))), mul_nonneg hR.le key]

end MinInput

/-! ## リアプノフの安定性定理 -/
section Stable
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {V q : E → ℝ} {V' : E → E →L[ℝ] ℝ} {Ω : Set E} {x : ℝ → E}

/-- 解が `Ω` の中で `V < c` を保つ間、`V` は `q` 以上の速さで減る -/
private theorem decrease_on (hV : ∀ y ∈ Ω, HasFDerivAt V (V' y) y) {c m a b : ℝ} (ha : 0 ≤ a)
    (hdec : ∀ y ∈ Ω, V y < c → V' y (F y) ≤ -q y)
    (hc : ContinuousOn x (Ici 0)) (hx : ∀ t, 0 < t → HasDerivAt x (F (x t)) t)
    (hin : ∀ t ∈ Icc a b, x t ∈ Ω) (hle : ∀ t ∈ Ioo a b, V (x t) < c ∧ m ≤ q (x t)) (hab : a ≤ b) :
    V (x b) ≤ V (x a) - m * (b - a) := by
  have hsub : Icc a b ⊆ Ici 0 := fun t ht => ha.trans ht.1
  have hcont : ContinuousOn (fun t => V (x t) + m * t) (Icc a b) := by
    refine ContinuousOn.add (fun t ht => ?_) (continuous_const.mul continuous_id).continuousOn
    exact ((hV _ (hin t ht)).continuousAt.comp_continuousWithinAt (hc.mono hsub t ht))
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun t => V (x t) + m * t) (V' (x t) (F (x t)) + m) t := by
    intro t ht
    have h1 := (hV _ (hin t (Ioo_subset_Icc_self ht))).comp_hasDerivAt t (hx t (ha.trans_lt ht.1))
    exact (h1.fun_add ((hasDerivAt_id' t).const_mul m)).congr_deriv (by simp)
  have hanti : AntitoneOn (fun t => V (x t) + m * t) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
    · intro t ht; rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      have := hdec _ (hin t (Ioo_subset_Icc_self ht)) (hle t ht).1
      linarith [(hle t ht).2]
  have := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only at this
  linarith

/-- **定理 2（HJB の解によるリアプノフの安定性定理）**
`V` は正定値で、`V < c` の範囲では、制御則 `F` に従うと 1 秒あたり `q` 以上減るとする（HJB から出る性質）。
`{V ≤ V(x₀)}` が `Ω` の中で有界閉なら、解はそこから出ず、`V` は減り続け、状態は目標 `0` に近づく。
線形化も、`x₀` が目標に近いことも、仮定していない -/
theorem hjb_lyapunov {c : ℝ} (hΩ : IsOpen Ω) (hV : ∀ y ∈ Ω, HasFDerivAt V (V' y) y)
    (hV0 : V 0 = 0) (hVpos : ∀ y ∈ Ω, y ≠ 0 → 0 < V y)
    (hq : ContinuousOn q Ω) (hq0 : 0 ≤ q 0) (hqpos : ∀ y ∈ Ω, y ≠ 0 → 0 < q y)
    (hdec : ∀ y ∈ Ω, V y < c → V' y (F y) ≤ -q y)
    (hK : IsCompact {y | y ∈ Ω ∧ V y ≤ V (x 0)})
    (hc : ContinuousOn x (Ici 0)) (hx : ∀ t, 0 < t → HasDerivAt x (F (x t)) t) (h0 : x 0 ∈ Ω)
    (h0c : V (x 0) < c) :
    (∀ t, 0 ≤ t → x t ∈ Ω ∧ V (x t) ≤ V (x 0)) ∧ AntitoneOn (fun t => V (x t)) (Ici 0) ∧
      Tendsto x atTop (𝓝 0) := by
  have hq' : ∀ y ∈ Ω, 0 ≤ q y := fun y hy => by
    rcases eq_or_ne y 0 with rfl | h
    · exact hq0
    · exact (hqpos y hy h).le
  -- `Ω` の中にいる間は、`V` は最初の値を超えられない
  have hloc : ∀ a z, 0 ≤ a → a ≤ z → (∀ s ∈ Icc a z, x s ∈ Ω) → V (x a) ≤ V (x 0) →
      V (x z) ≤ V (x 0) := by
    intro a z ha haz hΩs hVa
    have hVc : ContinuousOn (fun s => V (x s)) (Icc a z) := fun s hs =>
      ContinuousAt.comp_continuousWithinAt (f := x) (hV _ (hΩs s hs)).continuousAt
        (hc.mono (fun r (hr : r ∈ Icc a z) => ha.trans hr.1) s hs)
    have hlt : ∀ s ∈ Icc a z, V (x s) < c := by
      by_contra hcon
      push Not at hcon
      obtain ⟨T, hT, hTc⟩ := hcon
      have hclosed : IsClosed (Icc a z ∩ (fun s => V (x s)) ⁻¹' Ici c) :=
        hVc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      obtain ⟨s, hs, hleast⟩ :=
        (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast ⟨T, hT, hTc⟩
      have h1 := decrease_on (m := 0) (q := q) hV ha hdec hc hx
        (fun t ht => hΩs t ⟨ht.1, ht.2.trans hs.1.2⟩)
        (fun t ht => ⟨by
          by_contra hge
          exact absurd (hleast ⟨⟨ht.1.le, ht.2.le.trans hs.1.2⟩, not_lt.mp hge⟩) (not_le.mpr ht.2),
          hq' _ (hΩs t ⟨ht.1.le, ht.2.le.trans hs.1.2⟩)⟩) hs.1.1
      have h2 : c ≤ V (x s) := hs.2
      linarith
    have h1 := decrease_on (m := 0) (q := q) hV ha hdec hc hx hΩs
      (fun t ht => ⟨hlt t (Ioo_subset_Icc_self ht), hq' _ (hΩs t (Ioo_subset_Icc_self ht))⟩) haz
    linarith
  -- 範囲から出ない
  have hin : ∀ t, 0 ≤ t → x t ∈ {y | y ∈ Ω ∧ V y ≤ V (x 0)} := by
    intro T hT
    have hcl : IsClosed (x ⁻¹' {y | y ∈ Ω ∧ V y ≤ V (x 0)} ∩ Icc 0 T) := by
      rw [inter_comm]
      exact (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc hK.isClosed
    refine hcl.Icc_subset_of_forall_exists_gt ⟨h0, le_rfl⟩ ?_ (right_mem_Icc.mpr hT)
    rintro t ⟨ht, ht0, -⟩ y hy
    -- 少し先まで Ω の中にいる
    have hnear : ∀ᶠ s in 𝓝[>] t, x s ∈ Ω :=
      ((hc t ht0).mono_left (nhdsWithin_mono _ fun s hs => ht0.trans (le_of_lt hs))).eventually
        (hΩ.mem_nhds ht.1)
    obtain ⟨r, hr, hrΩ⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hnear
    -- `V` が `V(x 0)` を超えるなら、その区間で増えることになり矛盾
    have hbΩ : ∀ s ∈ Ico t r, x s ∈ Ω := fun s hs => by
      rcases hs.1.eq_or_lt with rfl | h
      · exact ht.1
      · exact hrΩ ⟨h, hs.2⟩
    obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min hr (mem_Ioi.mp hy))
    have hzr : z < r := hz2.trans_le (min_le_left _ _)
    refine ⟨z, ⟨hbΩ z ⟨hz1.le, hzr⟩, ?_⟩, hz1, (hz2.trans_le (min_le_right _ _)).le⟩
    exact hloc t z ht0 hz1.le (fun s hs => hbΩ s ⟨hs.1, hs.2.trans_lt hzr⟩) ht.2
  -- `V` は減り続ける
  have hstep : ∀ a b, 0 ≤ a → a ≤ b → V (x b) ≤ V (x a) := fun a b ha hab => by
    have := decrease_on (m := 0) hV ha hdec hc hx (fun t ht => (hin t (ha.trans ht.1)).1)
      (fun t ht => ⟨(hin t (ha.trans ht.1.le)).2.trans_lt h0c, hq' _ (hin t (ha.trans ht.1.le)).1⟩) hab
    simpa using this
  have hVx : ∀ y ∈ Ω, 0 ≤ V y := fun y hy => by
    rcases eq_or_ne y 0 with rfl | h
    · exact hV0.ge
    · exact (hVpos y hy h).le
  have hVcont : ContinuousOn V Ω := fun y hy => (hV y hy).continuousAt.continuousWithinAt
  -- `V` はいくらでも小さくなる
  have hsmall : ∀ ε > 0, ∃ T, 0 ≤ T ∧ V (x T) < ε := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hKε : IsCompact {y | (y ∈ Ω ∧ V y ≤ V (x 0)) ∧ ε ≤ V y} := by
      refine hK.of_isClosed_subset ?_ fun y hy => hy.1
      have hsub : {y | y ∈ Ω ∧ V y ≤ V (x 0)} ⊆ Ω := fun y hy => hy.1
      exact (hVcont.mono hsub).preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici
    obtain ⟨y₀, hy₀, hmin⟩ := hKε.exists_isMinOn ⟨x 0, ⟨h0, le_rfl⟩, hcon 0 le_rfl⟩
      (hq.mono fun y hy => hy.1.1)
    have hne : y₀ ≠ 0 := fun h => by have := hy₀.2; rw [h, hV0] at this; linarith
    have hm : 0 < q y₀ := hqpos _ hy₀.1.1 hne
    obtain ⟨T, hT, hT'⟩ : ∃ T, 0 ≤ T ∧ V (x 0) - q y₀ * T < 0 :=
      ⟨V (x 0) / q y₀ + 1, by have := hVx _ h0; positivity, by field_simp; linarith⟩
    have := decrease_on (m := q y₀) hV le_rfl hdec hc hx (fun t ht => (hin t ht.1).1)
      (fun t ht => ⟨(hin t ht.1.le).2.trans_lt h0c, hmin ⟨hin t ht.1.le, hcon t ht.1.le⟩⟩) hT
    have := hVx _ (hin T hT).1
    linarith
  refine ⟨hin, fun a ha b _ hab => hstep a b ha hab, ?_⟩
  rw [Metric.tendsto_atTop]
  intro r hr
  have hKr : IsCompact {y | (y ∈ Ω ∧ V y ≤ V (x 0)) ∧ r ≤ dist y 0} :=
    hK.inter_right (isClosed_le (f := fun _ => r) (g := fun y : E => dist y 0) continuous_const
      (continuous_id.dist continuous_const))
  rcases {y | (y ∈ Ω ∧ V y ≤ V (x 0)) ∧ r ≤ dist y 0}.eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun t ht => ?_⟩
    by_contra hcon
    have : x t ∈ {y | (y ∈ Ω ∧ V y ≤ V (x 0)) ∧ r ≤ dist y 0} := ⟨hin t ht, not_lt.mp hcon⟩
    rw [he] at this; exact this
  · obtain ⟨y₀, hy₀, hmin⟩ := hKr.exists_isMinOn hne (hVcont.mono fun y hy => hy.1.1)
    have hy0 : y₀ ≠ 0 := fun h => by have := hy₀.2; rw [h, dist_self] at this; linarith
    obtain ⟨T, hT, hVT⟩ := hsmall (V y₀) (hVpos _ hy₀.1.1 hy0)
    refine ⟨T, fun t ht => ?_⟩
    by_contra hcon
    have h1 : V y₀ ≤ V (x t) := hmin ⟨hin t (hT.trans ht), not_lt.mp hcon⟩
    linarith [hstep T t hT ht]

/-- 払ったコストの合計 `J` は、最初の残りコスト `V(x₀)` を超えない -/
theorem hjb_cost_le (hV : ∀ y ∈ Ω, HasFDerivAt V (V' y) y) (hVnn : ∀ y ∈ Ω, 0 ≤ V y) {L : E → ℝ}
    (hdec : ∀ y ∈ Ω, V y ≤ V (x 0) → V' y (F y) + L y ≤ 0)
    (hc : ContinuousOn x (Ici 0)) (hx : ∀ t, 0 < t → HasDerivAt x (F (x t)) t)
    (hin : ∀ t, 0 ≤ t → x t ∈ Ω ∧ V (x t) ≤ V (x 0)) {J : ℝ → ℝ} (hJ0 : J 0 = 0)
    (hJc : ContinuousOn J (Ici 0)) (hJ : ∀ t, 0 < t → HasDerivAt J (L (x t)) t) {T : ℝ}
    (hT : 0 ≤ T) : J T ≤ V (x 0) := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => V (x t) + J t) (V' (x t) (F (x t)) + L (x t)) t :=
    fun t ht => ((hV _ (hin t ht.le).1).comp_hasDerivAt t (hx t ht)).fun_add (hJ t ht)
  have hanti : AntitoneOn (fun t => V (x t) + J t) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · refine ContinuousOn.add (fun t ht => ?_) (hJc.mono Icc_subset_Ici_self)
      exact (hV _ (hin t ht.1).1).continuousAt.comp_continuousWithinAt
        (hc.mono Icc_subset_Ici_self t ht)
    · intro t ht; rw [interior_Icc] at ht
      exact (hd t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hd t ht.1).deriv]
      exact hdec _ (hin t ht.1.le).1 (hin t ht.1.le).2
  have := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [hJ0] at this
  linarith [hVnn _ (hin T hT).1]

end Stable
end Control
