module
public import SinkhornGradientFlow.Quantizer.Residuals

/-! # The moving exterior cuts

Manuscript, lines 12750–12776: for `a < z₁` the smallest admissible `b(a)` is the zero of `min(𝓡₁, -𝓡₂)`; it increases
strictly and continuously from `z_{n-1}` to infinity as `a` runs from `-∞` to `z₁`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- the rank of a position in `[-∞,∞]` -/
@[expose] def rankOf (p : Measure ℝ) (x : EReal) : ℝ := p.real {y : ℝ | (y : EReal) ≤ x}

theorem rankOf_coe (p : Measure ℝ) (x : ℝ) : rankOf p x = p.real (Iic x) := by simp only [rankOf, EReal.coe_le_coe_iff]; rfl

theorem rankOf_bot (p : Measure ℝ) : rankOf p ⊥ = 0 := by simp [rankOf]

theorem rankOf_top (p : Measure ℝ) [IsProbabilityMeasure p] : rankOf p ⊤ = 1 := by simp [rankOf]

/-- a strictly increasing surjection between intervals is continuous -/
theorem StrictMonoOn.continuousOn_of_surjOn_Icc {β : Type*} [LinearOrder β] [TopologicalSpace β] [OrderTopology β] {f : ℝ → β} {a b : ℝ} (hab : a ≤ b)
    (hf : StrictMonoOn f (Icc a b)) (hs : SurjOn f (Icc a b) (Icc (f a) (f b))) : ContinuousOn f (Icc a b) := by
  let F : Icc a b → Icc (f a) (f b) := fun x => ⟨f x, hf.monotoneOn (left_mem_Icc.2 hab) x.2 x.2.1, hf.monotoneOn x.2 (right_mem_Icc.2 hab) x.2.2⟩
  have hF : StrictMono F := fun x y h => hf x.2 y.2 h
  have hFs : Function.Surjective F := fun y => by
    obtain ⟨x, hx, e⟩ := hs y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_subtype_val.comp (hF.orderIsoOfSurjective F hFs).continuous

variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U) (hU : StrictConvexOn ℝ univ U) {N : ℕ} {z : ℕ → EReal}
include hp

theorem HasPotential.rankOf_eq (x : EReal) : rankOf p.meas x = p.meas.real (cell ⊥ x) := by
  have := hp.nullSingleton_line
  induction x with
  | bot => simp [rankOf_bot, cell_eq_empty le_rfl]
  | coe x =>
    rw [rankOf_coe]
    have : cell ⊥ (x : EReal) = Iio x := by ext y; simp [cell]
    rw [this]; exact measureReal_congr Iio_ae_eq_Iic.symm
  | top =>
    have : cell ⊥ ⊤ = univ := by ext y; simp [cell]
    rw [rankOf_top, this, probReal_univ]

theorem HasPotential.continuous_rankOf : Continuous (rankOf p.meas) := by
  have := hp.continuous_setIntegral_lower (integrable_const (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at this
  exact this.congr fun x => (hp.rankOf_eq x).symm

theorem HasPotential.strictMono_rankOf : StrictMono (rankOf p.meas) := fun x y h => by
  rw [hp.rankOf_eq, hp.rankOf_eq]
  induction x with
  | bot => rw [cell_eq_empty le_rfl, measureReal_empty]; exact hp.cell_pos h
  | coe x => rw [hp.real_cell_split (EReal.bot_lt_coe x) h]; linarith [hp.cell_pos h]
  | top => exact absurd h not_top_lt

theorem HasPotential.exists_rankOf {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∃ x, rankOf p.meas x = s :=
  mem_range_of_exists_le_of_exists_ge hp.continuous_rankOf ⟨⊥, by rwa [rankOf_bot]⟩ ⟨⊤, by rwa [rankOf_top]⟩

include hU

/-- `min(𝓡₁, -𝓡₂)` -/
@[expose] def residMin (p : Measure ℝ) (N : ℕ) (a b : ℝ) : ℝ := min (resid1 p N a b) (-(resid2 p N a b))

theorem HasPotential.residMin_anti (hN : 2 ≤ N) {a a' b : ℝ} (h : a < a') (hb : a' < b) : residMin p.meas N a' b < residMin p.meas N a b :=
  min_lt_min (hp.resid1_anti hU hN h (EReal.coe_lt_coe_iff.2 hb))
    (neg_lt_neg (hp.resid2_mono hU hN (EReal.coe_lt_coe_iff.2 h) (EReal.coe_lt_coe_iff.2 hb)))

theorem HasPotential.residMin_mono (hN : 2 ≤ N) {a b b' : ℝ} (hb : a < b) (h : b < b') : residMin p.meas N a b < residMin p.meas N a b' :=
  min_lt_min (hp.resid1_mono hU hN (EReal.coe_lt_coe_iff.2 hb) (EReal.coe_lt_coe_iff.2 h))
    (neg_lt_neg (hp.resid2_anti hU hN (EReal.coe_lt_coe_iff.2 hb) h))

theorem HasPotential.continuousAt_residMin (hN : 2 ≤ N) {a b : ℝ} (hab : a < b) :
    ContinuousAt (fun x : ℝ × ℝ => residMin p.meas N x.1 x.2) (a, b) := by
  have h1 : Tendsto (fun x : ℝ × ℝ => x.1) (𝓝 (a, b)) (𝓝 a) := continuous_fst.tendsto (a, b)
  have h2 : Tendsto (fun x : ℝ × ℝ => x.2) (𝓝 (a, b)) (𝓝 b) := continuous_snd.tendsto (a, b)
  have hab' := EReal.coe_lt_coe_iff.2 hab
  exact (hp.tendsto_resid1 hU hN h1 ((continuous_coe_real_ereal.tendsto b).comp h2) hab').min
    (hp.tendsto_resid2 hU hN ((continuous_coe_real_ereal.tendsto a).comp h1) h2 hab').neg

section cuts
variable (hN : 2 ≤ N) (hz : IsLloyd p.meas ⊥ ⊤ (N + 1) z) {c₁ c₂ : ℝ} (h1 : z 1 = c₁) (h2 : z N = c₂)
include hN hz h1 h2

theorem HasPotential.cuts_lt : c₁ < c₂ := by
  rw [← EReal.coe_lt_coe_iff, ← h1, ← h2]
  have key (k : ℕ) (hk : 1 + (k + 1) < N + 1) : z 1 < z (1 + (k + 1)) := by
    induction k with
    | zero => exact hz.2.2.1 1 (by omega)
    | succ k ih => exact (ih (by omega)).trans (hz.2.2.1 (1 + (k + 1)) (by omega))
  have := key (N - 2) (by omega)
  rwa [show 1 + (N - 2 + 1) = N by omega] at this

theorem HasPotential.resid1_first : resid1 p.meas N c₁ ⊤ = 0 := by
  have l := hz.tail
  rw [h1] at l
  have e := hp.optCuts_eq hU (EReal.coe_lt_top c₁) (by omega : 1 ≤ N) l (by omega : 1 ≤ N)
  have k := hz.2.2.2 0 (by omega)
  simp only [zero_add, hz.1, h1, EReal.coe_eq_coe_iff] at k
  simp only [resid1, e, show 1 + 1 = 2 from rfl]
  linarith

theorem HasPotential.resid2_last : resid2 p.meas N ⊥ c₂ = 0 := by
  have l := hz.init
  rw [h2] at l
  have e := hp.optCuts_eq hU (EReal.bot_lt_coe c₂) (by omega : 1 ≤ N) l (by omega : N - 1 ≤ N)
  have k := hz.2.2.2 (N - 1) (by omega)
  rw [show N - 1 + 1 = N by omega, show N - 1 + 2 = N + 1 by omega, h2, hz.2.1, EReal.coe_eq_coe_iff] at k
  simp only [resid2, e]
  linarith

theorem HasPotential.residMin_last_neg {a : ℝ} (ha : a < c₂) : residMin p.meas N a c₂ < 0 := by
  refine (min_le_right _ _).trans_lt (neg_neg_iff_pos.2 ?_)
  rw [← hp.resid2_last hU hN hz h1 h2]
  exact hp.resid2_mono hU hN (EReal.bot_lt_coe a) (EReal.coe_lt_coe_iff.2 ha)

theorem HasPotential.residMin_first_neg {b : ℝ} (hb : c₁ < b) : residMin p.meas N c₁ b < 0 := by
  refine (min_le_left _ _).trans_lt ?_
  rw [← hp.resid1_first hU hN hz h1 h2]
  exact hp.resid1_mono hU hN (EReal.coe_lt_coe_iff.2 hb) (EReal.coe_lt_top b)

/-- for every `a < z₁` there is a zero `b(a) > z_{n-1}` -/
theorem HasPotential.exists_residMin_right {a : ℝ} (ha : a < c₁) : ∃ b, c₂ < b ∧ residMin p.meas N a b = 0 := by
  have h12 := hp.cuts_lt hU hN hz h1 h2
  obtain ⟨c, hc⟩ := hp.resid2_le hU hN a
  have k1 : 0 < resid1 p.meas N a ⊤ := by
    rw [← hp.resid1_first hU hN hz h1 h2]; exact hp.resid1_anti hU hN ha (EReal.coe_lt_top _)
  have k2 : Tendsto (fun b : ℝ => resid1 p.meas N a b) atTop (𝓝 (resid1 p.meas N a ⊤)) :=
    hp.tendsto_resid1 hU hN tendsto_const_nhds EReal.tendsto_coe_atTop (EReal.coe_lt_top a)
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := ((k2.eventually (lt_mem_nhds k1)).and ((eventually_gt_atTop c₂).and
    ((eventually_gt_atTop 0).and (eventually_gt_atTop c)))).exists
  have hBp : 0 < residMin p.meas N a B := lt_min hB1 (neg_pos.2 (lt_of_le_of_lt (hc B (by linarith) hB3) (by linarith)))
  have cont : ContinuousOn (fun b => residMin p.meas N a b) (Icc c₂ B) := fun b hb =>
    ((hp.continuousAt_residMin hU hN (show a < b by linarith [hb.1])).comp (f := fun b : ℝ => (a, b)) (by fun_prop)).continuousWithinAt
  obtain ⟨b, hb, e⟩ := intermediate_value_Icc hB2.le cont ⟨(hp.residMin_last_neg hU hN hz h1 h2 (ha.trans h12)).le, hBp.le⟩
  refine ⟨b, lt_of_le_of_ne hb.1 fun h => ?_, e⟩
  subst h
  exact (hp.residMin_last_neg hU hN hz h1 h2 (ha.trans h12)).ne e

/-- for every `b > z_{n-1}` there is a zero `a < z₁` -/
theorem HasPotential.exists_residMin_left {b : ℝ} (hb : c₂ < b) : ∃ a, a < c₁ ∧ residMin p.meas N a b = 0 := by
  have h12 := hp.cuts_lt hU hN hz h1 h2
  obtain ⟨c, hc⟩ := hp.le_resid1 hU hN b
  have k1 : resid2 p.meas N ⊥ b < 0 := by
    rw [← hp.resid2_last hU hN hz h1 h2]; exact hp.resid2_anti hU hN (EReal.bot_lt_coe _) hb
  have k2 : Tendsto (fun a : ℝ => resid2 p.meas N a b) atBot (𝓝 (resid2 p.meas N ⊥ b)) :=
    hp.tendsto_resid2 hU hN EReal.tendsto_coe_atBot tendsto_const_nhds (EReal.bot_lt_coe b)
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := ((k2.eventually (gt_mem_nhds k1)).and ((eventually_lt_atBot c₁).and
    ((eventually_lt_atBot 0).and (eventually_lt_atBot c)))).exists
  have hAp : 0 < residMin p.meas N A b := lt_min (lt_of_lt_of_le (by linarith) (hc A (by linarith) hA3)) (neg_pos.2 hA1)
  have cont : ContinuousOn (fun a => residMin p.meas N a b) (Icc A c₁) := fun a ha =>
    ((hp.continuousAt_residMin hU hN (show a < b by linarith [ha.2])).comp (f := fun a : ℝ => (a, b)) (by fun_prop)).continuousWithinAt
  obtain ⟨a, ha, e⟩ := intermediate_value_Icc' hA2.le cont ⟨(hp.residMin_first_neg hU hN hz h1 h2 (h12.trans hb)).le, hAp.le⟩
  refine ⟨a, lt_of_le_of_ne ha.2 fun h => ?_, e⟩
  subst h
  exact (hp.residMin_first_neg hU hN hz h1 h2 (h12.trans hb)).ne e

/-- `b(a)` increases strictly -/
theorem HasPotential.residMin_zero_lt {a a' b b' : ℝ} (ha' : a' < c₁) (hb' : c₂ < b') (hb : c₂ < b) (h : a < a')
    (e : residMin p.meas N a b = 0) (e' : residMin p.meas N a' b' = 0) : b < b' := by
  have h12 := hp.cuts_lt hU hN hz h1 h2
  by_contra hn
  have k1 := hp.residMin_anti hU hN h (show a' < b by linarith)
  rcases (not_lt.1 hn).eq_or_lt with rfl | h3
  · linarith
  · have := hp.residMin_mono hU hN (show a' < b' by linarith) h3
    linarith

theorem HasPotential.residMin_zero_unique {a b b' : ℝ} (ha : a < c₁) (hb' : c₂ < b') (hb : c₂ < b)
    (e : residMin p.meas N a b = 0) (e' : residMin p.meas N a b' = 0) : b = b' := by
  have h12 := hp.cuts_lt hU hN hz h1 h2
  rcases lt_trichotomy b b' with h | h | h
  · have := hp.residMin_mono hU hN (show a < b by linarith) h; linarith
  · exact h
  · have := hp.residMin_mono hU hN (show a < b' by linarith) h; linarith

/-- the exterior cuts as functions of `θ ∈ [0,1]` -/
theorem HasPotential.exists_exterior : ∃ α β : ℝ → EReal, α 0 = ⊥ ∧ β 0 = z N ∧ α 1 = z 1 ∧ β 1 = ⊤ ∧
    ContinuousOn α (Icc 0 1) ∧ ContinuousOn β (Icc 0 1) ∧ StrictMonoOn α (Icc 0 1) ∧ StrictMonoOn β (Icc 0 1) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, rankOf p.meas (α θ) = θ * rankOf p.meas (z 1)) ∧
    ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ a b : ℝ, α θ = a ∧ β θ = b ∧ a < c₁ ∧ c₂ < b ∧ residMin p.meas N a b = 0 := by
  have h12 := hp.cuts_lt hU hN hz h1 h2
  have hs := hp.strictMono_rankOf
  have r0 : 0 < rankOf p.meas (z 1) := by rw [h1, ← rankOf_bot p.meas]; exact hs (EReal.bot_lt_coe _)
  have r1 : rankOf p.meas (z 1) ≤ 1 := by rw [← rankOf_top p.meas]; exact hs.monotone le_top
  have ex (θ : ℝ) : ∃ x : EReal, θ ∈ Icc (0 : ℝ) 1 → rankOf p.meas x = θ * rankOf p.meas (z 1) := by
    by_cases h : θ ∈ Icc (0 : ℝ) 1
    · obtain ⟨x, hx⟩ := hp.exists_rankOf (mul_nonneg h.1 r0.le) (mul_le_one₀ h.2 r0.le r1)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨⊥, fun h' => absurd h' h⟩
  choose α hα using ex
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have a0 : α 0 = ⊥ := hs.injective (by rw [hα 0 h01, zero_mul, rankOf_bot])
  have a1 : α 1 = z 1 := hs.injective (by rw [hα 1 h11, one_mul])
  have aS : StrictMonoOn α (Icc 0 1) := fun x hx y hy hxy => hs.lt_iff_lt.1 (by rw [hα x hx, hα y hy]; exact mul_lt_mul_of_pos_right hxy r0)
  have aSurj : SurjOn α (Icc 0 1) (Icc (α 0) (α 1)) := fun x hx => by
    have k1 : rankOf p.meas x / rankOf p.meas (z 1) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by rw [← rankOf_bot p.meas]; exact hs.monotone bot_le) r0.le, (div_le_one r0).2 ?_⟩
      rw [← a1]; exact hs.monotone hx.2
    exact ⟨_, k1, hs.injective (by rw [hα _ k1, div_mul_cancel₀ _ r0.ne'])⟩
  have aR (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) : ∃ a : ℝ, α θ = a ∧ a < c₁ := by
    have k1 := aS h01 (Ioo_subset_Icc_self hθ) hθ.1
    have k2 := aS (Ioo_subset_Icc_self hθ) h11 hθ.2
    rw [a0] at k1; rw [a1, h1] at k2
    generalize α θ = x at k1 k2
    induction x with
    | bot => exact absurd k1 (lt_irrefl _)
    | coe x => exact ⟨x, rfl, EReal.coe_lt_coe_iff.1 k2⟩
    | top => exact absurd k2 not_top_lt
  have ex2 (θ : ℝ) : ∃ y : EReal, (θ = 0 → y = c₂) ∧ (θ = 1 → y = ⊤) ∧
      (θ ∈ Ioo (0 : ℝ) 1 → ∃ a b : ℝ, α θ = a ∧ y = b ∧ a < c₁ ∧ c₂ < b ∧ residMin p.meas N a b = 0) := by
    by_cases h0 : θ = 0
    · subst h0; exact ⟨c₂, fun _ => rfl, fun h => absurd h (by norm_num), fun h => absurd h.1 (lt_irrefl _)⟩
    by_cases h1' : θ = 1
    · subst h1'; exact ⟨⊤, fun h => absurd h (by norm_num), fun _ => rfl, fun h => absurd h.2 (lt_irrefl _)⟩
    by_cases h : θ ∈ Ioo (0 : ℝ) 1
    · obtain ⟨a, e, ha⟩ := aR θ h
      obtain ⟨b, hb, e'⟩ := hp.exists_residMin_right hU hN hz h1 h2 ha
      exact ⟨b, fun h => absurd h h0, fun h => absurd h h1', fun _ => ⟨a, b, e, rfl, ha, hb, e'⟩⟩
    · exact ⟨⊤, fun h' => absurd h' h0, fun h' => absurd h' h1', fun h' => absurd h' h⟩
  choose β b0 b1 bR using ex2
  have b0' := b0 0 rfl
  have b1' := b1 1 rfl
  have cases01 (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : θ = 0 ∨ θ ∈ Ioo (0 : ℝ) 1 ∨ θ = 1 := by
    rcases hθ.1.eq_or_lt with h | h
    · exact .inl h.symm
    rcases hθ.2.eq_or_lt with h' | h'
    · exact .inr (.inr h')
    · exact .inr (.inl ⟨h, h'⟩)
  have bS : StrictMonoOn β (Icc 0 1) := fun x hx y hy hxy => by
    rcases cases01 x hx with rfl | hx' | rfl
    · rw [b0']
      rcases cases01 y hy with rfl | hy' | rfl
      · exact absurd hxy (lt_irrefl _)
      · obtain ⟨a, b, -, e, -, hb, -⟩ := bR y hy'
        rw [e]; exact EReal.coe_lt_coe_iff.2 hb
      · rw [b1']; exact EReal.coe_lt_top _
    · obtain ⟨a, b, ea, e, ha, hb, h0⟩ := bR x hx'
      rcases cases01 y hy with rfl | hy' | rfl
      · exact absurd hxy (not_lt.2 hx.1)
      · obtain ⟨a', b', ea', e', ha', hb', h0'⟩ := bR y hy'
        have := aS hx hy hxy
        rw [ea, ea', EReal.coe_lt_coe_iff] at this
        rw [e, e', EReal.coe_lt_coe_iff]
        exact hp.residMin_zero_lt hU hN hz h1 h2 ha' hb' hb this h0 h0'
      · rw [b1', e]; exact EReal.coe_lt_top _
    · exact absurd hxy (not_lt.2 hy.2)
  have bSurj : SurjOn β (Icc 0 1) (Icc (β 0) (β 1)) := fun x hx => by
    rw [b0', b1'] at hx
    rcases hx.1.eq_or_lt with h | h
    · exact ⟨0, h01, by rw [b0', h]⟩
    induction x with
    | bot => exact absurd h not_lt_bot
    | top => exact ⟨1, h11, b1'⟩
    | coe b =>
      have hb := EReal.coe_lt_coe_iff.1 h
      obtain ⟨a, ha, e⟩ := hp.exists_residMin_left hU hN hz h1 h2 hb
      obtain ⟨θ, hθ, eθ⟩ := aSurj (show (a : EReal) ∈ Icc (α 0) (α 1) from ⟨by rw [a0]; exact bot_le, by rw [a1, h1]; exact EReal.coe_le_coe_iff.2 ha.le⟩)
      rcases cases01 θ hθ with rfl | hθ' | rfl
      · rw [a0] at eθ; exact absurd eθ.symm (EReal.coe_ne_bot a)
      · obtain ⟨a', b', ea', e', ha', hb', h0'⟩ := bR θ hθ'
        rw [eθ, EReal.coe_eq_coe_iff] at ea'
        subst ea'
        exact ⟨θ, hθ, by rw [e', hp.residMin_zero_unique hU hN hz h1 h2 ha hb hb' h0' e]⟩
      · rw [a1, h1, EReal.coe_eq_coe_iff] at eθ; exact absurd eθ ha.ne'
  exact ⟨α, β, a0, by rw [b0', h2], a1, b1', StrictMonoOn.continuousOn_of_surjOn_Icc zero_le_one aS aSurj,
    StrictMonoOn.continuousOn_of_surjOn_Icc zero_le_one bS bSurj, aS, bS, hα, bR⟩

end cuts

end SGF
