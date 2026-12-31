module
public import SinkhornGradientFlow.Nested.RankWidth

/-! # The width of a rank interval with its ends

N298, l. 13352–13355 of the manuscript, for all `0 ≤ u < v ≤ 1`: the essential diameter of `X_q((u,v))` is `X_q(v-) - X_q(u+)`. The one-sided
limits are taken in the extended reals; they can be `-∞` at `u = 0` and `+∞` at `v = 1`. `width_eq` is the case `0 < u < v < 1`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- the diameter of the image of `(u,v)` without a null set is the difference of the one-sided limits of the quantile function; the limits are real at inner
ends, and the diameter is infinite if one of them is infinite -/
theorem width_eq_ends (q : PTwo ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : ∃ a b : EReal,
    Tendsto (fun t => (q.meas.quantile t : EReal)) (𝓝[>] u) (𝓝 a) ∧ Tendsto (fun t => (q.meas.quantile t : EReal)) (𝓝[<] v) (𝓝 b) ∧
    a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧
    (∀ N : Set ℝ, volume N = 0 → Metric.ediam (q.meas.quantile '' (Ioo u v \ N)) = (b - a).toENNReal) ∧
    Metric.ediam (q.meas.quantile '' Ioo u v) = (b - a).toENNReal ∧
    (a = ⊥ ∨ b = ⊤ → Metric.ediam (q.meas.quantile '' Ioo u v) = ⊤) ∧
    (0 < u → a = q.meas.upperQuantile u) ∧ (v < 1 → b = q.meas.quantile v) := by
  set F := q.meas.quantile with hF
  set G : ℝ → EReal := fun t => (F t : EReal) with hG
  have mono : MonotoneOn F (Ioo u v) := (Measure.monotoneOn_quantile q.meas).mono (Ioo_subset_Ioo hu hv)
  have monoG : MonotoneOn G (Ioo u v) := fun x hx y hy h => EReal.coe_le_coe_iff.2 (mono hx hy h)
  have hne : (Ioo u v).Nonempty := nonempty_Ioo.2 huv
  set a := sInf (G '' Ioo u v)
  set b := sSup (G '' Ioo u v)
  have La : Tendsto G (𝓝[>] u) (𝓝 a) := monoG.tendsto_nhdsWithin_Ioo_right hne (OrderBot.bddBelow _)
  have Lb : Tendsto G (𝓝[<] v) (𝓝 b) := monoG.tendsto_nhdsWithin_Ioo_left hne (OrderTop.bddAbove _)
  have ha {t : ℝ} (ht : t ∈ Ioo u v) : a ≤ G t := sInf_le (mem_image_of_mem G ht)
  have hb {t : ℝ} (ht : t ∈ Ioo u v) : G t ≤ b := le_sSup (mem_image_of_mem G ht)
  obtain ⟨t₀, ht₀⟩ := hne
  have a1 : a ≠ ⊤ := ((ha ht₀).trans_lt (EReal.coe_lt_top _)).ne
  have b1 : b ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le (hb ht₀)).ne'
  have ofR (r : ℝ) : ENNReal.ofReal r = (r : EReal).toENNReal := (EReal.real_coe_toENNReal r).symm
  have up : Metric.ediam (F '' Ioo u v) ≤ (b - a).toENNReal := by
    refine Metric.ediam_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have key {x y : ℝ} (hx : x ∈ Ioo u v) (hy : y ∈ Ioo u v) (h : F y ≤ F x) : edist (F x) (F y) ≤ (b - a).toENNReal := by
      rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), ofR, EReal.coe_sub]
      exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub (hb hx) (ha hy))
    rcases le_total (F y) (F x) with h | h
    · exact key hx hy h
    · rw [edist_comm]; exact key hy hx h
  have low (N : Set ℝ) (hN : volume N = 0) : (b - a).toENNReal ≤ Metric.ediam (F '' (Ioo u v \ N)) := by
    have ex {c d : ℝ} (h : c < d) : (Ioo c d ∩ Nᶜ).Nonempty := by
      by_contra h0
      have h1 : Ioo c d ⊆ N := fun t ht => by_contra fun h2 => h0 ⟨t, ht, h2⟩
      have := measure_mono_null h1 hN
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
      linarith
    have n1 : (𝓝[>] u ⊓ 𝓟 Nᶜ).NeBot := inf_principal_neBot_iff.2 fun U hU => by
      obtain ⟨c, hc, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
      exact (ex hc).mono (inter_subset_inter_left _ h)
    have n2 : (𝓝[<] v ⊓ 𝓟 Nᶜ).NeBot := inf_principal_neBot_iff.2 fun U hU => by
      obtain ⟨c, hc, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hU
      exact (ex hc).mono (inter_subset_inter_left _ h)
    have k : Tendsto (fun z : ℝ × ℝ => (G z.1 - G z.2).toENNReal) ((𝓝[<] v ⊓ 𝓟 Nᶜ) ×ˢ (𝓝[>] u ⊓ 𝓟 Nᶜ)) (𝓝 (b - a).toENNReal) := by
      refine (EReal.continuous_toENNReal.tendsto _).comp ?_
      simp only [sub_eq_add_neg]
      refine (EReal.continuousAt_add (p := (b, -a)) (.inr ?_) (.inl b1)).tendsto.comp
        (((Lb.mono_left inf_le_left).comp tendsto_fst).prodMk_nhds ((continuous_neg.tendsto a).comp ((La.mono_left inf_le_left).comp tendsto_snd)))
      simpa using a1
    refine le_of_tendsto k ?_
    filter_upwards [prod_mem_prod (inter_mem_inf (Ioo_mem_nhdsLT huv) (mem_principal_self _)) (inter_mem_inf (Ioo_mem_nhdsGT huv) (mem_principal_self _))] with z hz
    have := Metric.edist_le_ediam_of_mem (mem_image_of_mem F (show z.1 ∈ Ioo u v \ N from hz.1)) (mem_image_of_mem F (show z.2 ∈ Ioo u v \ N from hz.2))
    rw [edist_dist, Real.dist_eq] at this
    refine le_trans ?_ this
    simp only [hG]
    rw [← EReal.coe_sub, ← ofR]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have eN (N : Set ℝ) (hN : volume N = 0) : Metric.ediam (F '' (Ioo u v \ N)) = (b - a).toENNReal :=
    le_antisymm ((Metric.ediam_mono (image_mono diff_subset)).trans up) (low N hN)
  have e0 : Metric.ediam (F '' Ioo u v) = (b - a).toENNReal := by simpa using eN ∅ measure_empty
  refine ⟨a, b, La, Lb, (ha ht₀).trans (hb ht₀), a1, b1, eN, e0, fun h => ?_, fun h0 => ?_, fun h1 => ?_⟩
  · rw [e0, EReal.toENNReal_eq_top_iff]
    rcases h with h | h
    · rw [h]; exact EReal.sub_bot b1
    · rw [h]; exact EReal.top_sub a1
  · obtain ⟨c, h1, h2⟩ := exists_between huv
    exact tendsto_nhds_unique La ((continuous_coe_real_ereal.tendsto _).comp (width_eq q h0 h1 (h2.trans_le hv)).2.2.2)
  · obtain ⟨c, h2, h3⟩ := exists_between huv
    exact tendsto_nhds_unique Lb ((continuous_coe_real_ereal.tendsto _).comp (width_eq q (hu.trans_lt h2) h3 h1).2.2.1)

end SGF
