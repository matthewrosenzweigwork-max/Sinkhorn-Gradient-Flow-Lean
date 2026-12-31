module
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Flow.MaximalVariance
import SinkhornGradientFlow.Ranks.LineLimit
import SinkhornGradientFlow.Flow.StationaryDensity
import SinkhornGradientFlow.Flow.TimeIntegral
import SinkhornGradientFlow.Plans.SelfFactor

/-! # The set of limits of an orbit that does not converge

Manuscript lines 8144-8165, for an atomless initial law. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
noncomputable section
namespace SGF

/-- a decreasing intersection of compact connected sets is connected -/
theorem isPreconnected_iInter_of_antitone {X : Type*} [TopologicalSpace X] [T2Space X] {K : ℕ → Set X} (hK : Antitone K) (hc : ∀ n, IsCompact (K n))
    (hp : ∀ n, IsPreconnected (K n)) (hne : ∀ n, (K n).Nonempty) : (⋂ n, K n).Nonempty ∧ IsPreconnected (⋂ n, K n) := by
  have hcl : IsClosed (⋂ n, K n) := isClosed_iInter fun n => (hc n).isClosed
  have hcp : IsCompact (⋂ n, K n) := (hc 0).of_isClosed_subset hcl (iInter_subset _ 0)
  have hnonempty : (⋂ n, K n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K (fun n => hK n.le_succ) hne (hc 0) fun n => (hc n).isClosed
  refine ⟨hnonempty, (isPreconnected_iff_subset_of_fully_disjoint_closed hcl).2 fun u v hu hv huv hd => ?_⟩
  have hd' : Disjoint ((⋂ n, K n) ∩ u) ((⋂ n, K n) ∩ v) := hd.mono inter_subset_right inter_subset_right
  obtain ⟨A, B, hA, hB, huA, hvB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact (hcp.inter_right hu) (hcp.inter_right hv) hd'
  have hsub : (⋂ n, K n) ⊆ A ∪ B := fun x hx => (huv hx).imp (fun h => huA ⟨hx, h⟩) fun h => hvB ⟨hx, h⟩
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact hK.directed_ge hc ((hA.union hB).mem_nhdsSet.2 hsub)
  rcases (hp n).subset_or_subset hA hB hAB hn with h | h
  · refine .inl fun x hx => (huv hx).resolve_right fun hxv => ?_
    exact hAB.le_bot ⟨h (mem_iInter.1 hx n), hvB ⟨hx, hxv⟩⟩
  · refine .inr fun x hx => (huv hx).resolve_left fun hxu => ?_
    exact hAB.le_bot ⟨huA ⟨hx, hxu⟩, h (mem_iInter.1 hx n)⟩

/-- if `q₀` has no atoms and `q_t` does not converge to `p`, the set of limits is `⋂_n` of the closed tails, is nonempty, compact and connected,
and contains more than one measure; every limit is stationary, with the same positive energy `lim S_ε(q_t, p) = inf S_ε(q_t, p)` -/
theorem line_limitSet (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p : PTwo ℝ} (hp : p ∈ targetClass 2 m L) {q : ℝ → PTwo ℝ}
    (hq : IsFlow (fun _ => ε) p q) (h0 : ∀ x, (q 0).meas {x} = 0) (hlim : ¬Tendsto q atTop (𝓝 p)) :
    limitSet q = ⋂ n : ℕ, closure (q '' Ici (n : ℝ)) ∧ IsCompact (limitSet q) ∧ IsConnected (limitSet q) ∧ (limitSet q).Nontrivial ∧
      ∀ s ∈ limitSet q, IsStationary ε s p ∧ 0 < sinkhornDiv ε s p ∧ Tendsto (fun t => sinkhornDiv ε (q t) p) atTop (𝓝 (sinkhornDiv ε s p)) ∧
        sinkhornDiv ε s p = ⨅ t : Ici (0 : ℝ), sinkhornDiv ε (q t) p := by
  have hlc : IsStronglyLogConcave m p := by
    obtain ⟨U, hU, hge, hle, hpU⟩ := hp
    exact ⟨U, hU, hge, hpU⟩
  have hG := hlc.hasGaussianMoment hm
  have hanti := hq.antitoneOn_sinkhornDiv
  have hcont := continuous_sinkhornDiv ε p
  have e1 : limitSet q = ⋂ n : ℕ, closure (q '' Ici (n : ℝ)) := by
    ext s
    rw [mem_limitSet_iff, mem_iInter, mapClusterPt_iff_frequently]
    refine ⟨fun h n => mem_closure_iff_nhds.2 fun O hO => ?_, fun h O hO => frequently_atTop.2 fun a => ?_⟩
    · obtain ⟨t, ht, hn⟩ := ((h O hO).and_eventually (eventually_ge_atTop (n : ℝ))).exists
      exact ⟨q t, ht, mem_image_of_mem q hn⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge a
      obtain ⟨_, h1, t, ht, rfl⟩ := mem_closure_iff_nhds.1 (h n) O hO
      exact ⟨t, hn.trans ht, h1⟩
  have hKc (n : ℕ) : IsCompact (closure (q '' Ici (n : ℝ))) :=
    (hq.isCompact_closure hG).of_isClosed_subset isClosed_closure (closure_mono (image_mono (Ici_subset_Ici.2 n.cast_nonneg)))
  have hKp (n : ℕ) : IsPreconnected (closure (q '' Ici (n : ℝ))) :=
    (isPreconnected_Ici.image q (hq.continuousOn.mono (Ici_subset_Ici.2 n.cast_nonneg))).closure
  have hcon := isPreconnected_iInter_of_antitone (K := fun n : ℕ => closure (q '' Ici (n : ℝ)))
    (fun a b hab => closure_mono (image_mono (Ici_subset_Ici.2 (Nat.cast_le.2 hab)))) hKc hKp fun n => (nonempty_Ici.image q).closure
  rw [← e1] at hcon
  have hall (s) (hs : s ∈ limitSet q) : Tendsto (fun t => sinkhornDiv ε (q t) p) atTop (𝓝 (sinkhornDiv ε s p)) ∧
        sinkhornDiv ε s p = ⨅ t : Ici (0 : ℝ), sinkhornDiv ε (q t) p := by
    obtain ⟨τ, hτ, hs'⟩ := hs
    have h1 := (hcont.tendsto s).comp hs'
    have hlow (t : ℝ) (ht : 0 ≤ t) : sinkhornDiv ε s p ≤ sinkhornDiv ε (q t) p := by
      refine le_of_tendsto h1 ?_
      filter_upwards [hτ.eventually_ge_atTop t] with j hj using hanti ht (ht.trans hj) hj
    have h2 : Tendsto (fun t => sinkhornDiv ε (q t) p) atTop (𝓝 (sinkhornDiv ε s p)) := by
      refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
      · filter_upwards [eventually_ge_atTop 0] with t ht using ha.trans_le (hlow t ht)
      · obtain ⟨j, hj, hj0⟩ := ((h1.eventually (gt_mem_nhds hb)).and (hτ.eventually_ge_atTop 0)).exists
        filter_upwards [eventually_ge_atTop (τ j)] with t ht using (hanti hj0 (hj0.trans ht) ht).trans_lt hj
    have hbdd : BddBelow (range fun t : Ici (0 : ℝ) => sinkhornDiv ε (q t) p) := ⟨sinkhornDiv ε s p, by rintro _ ⟨t, rfl⟩; exact hlow t t.2⟩
    refine ⟨h2, le_antisymm (le_ciInf fun t => hlow t t.2) ?_⟩
    refine ge_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using ciInf_le hbdd ⟨t, ht⟩
  -- a single limit is the limit of the flow
  have hsingle (s) (hs : ∀ r ∈ limitSet q, r = s) : Tendsto q atTop (𝓝 s) := by
    refine tendsto_of_subseq_tendsto fun σ hσ => ?_
    obtain ⟨r, -, k, hk, hr⟩ := (hq.isCompact_closure hG).tendsto_subseq' (x := fun n => q (σ n)) (by
      refine Eventually.frequently ?_
      filter_upwards [hσ.eventually_ge_atTop 0] with n hn using subset_closure (mem_image_of_mem q hn))
    exact ⟨k, hs r ⟨σ ∘ k, hσ.comp hk.tendsto_atTop, hr⟩ ▸ hr⟩
  refine ⟨e1, hq.isCompact_limitSet hG, hcon, ?_, fun s hs => ⟨hq.isStationary_of_mapClusterPt hm hlc hG (mem_limitSet_iff.1 hs), ?_, hall s hs⟩⟩
  · by_contra hnt
    rw [not_nontrivial_iff] at hnt
    obtain ⟨s, hs⟩ := hcon.1
    have h1 := hsingle s fun r hr => hnt hr hs
    exact hlim ((line_expanding_atom ε hm hp).2 q hq h0 ⟨_, ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := ℝ)).tendsto s).comp h1⟩)
  · refine lt_of_le_of_ne (sinkhornDiv_nonneg ε s p) fun h => hlim (hsingle p fun r hr => ?_)
    have h1 := tendsto_nhds_unique (hall r hr).1 (hall s hs).1
    exact (sinkhornDiv_eq_zero_iff ε r p).1 (h1.trans h.symm)

end SGF
