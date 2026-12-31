module
public import SinkhornGradientFlow.Flow.Selection
public import SinkhornGradientFlow.Flow.Average

/-! # Limits of maximal total variance

The remarks after Lemma 3.4 of the manuscript (lines 3346–3375): the lower limit of the mean divergence is attained
exactly at the limits of maximal total variance, these belong to `𝒲_ε(p)`, and the time average of the total variance
is asymptotically at least that of the target. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p s : PTwo V} {q : ℝ → PTwo V} {m : ℝ}

/-- the set `Ω` of `W₂` limits of `q_t` as `t → ∞` (line 3346) -/
@[expose] def limitSet (q : ℝ → PTwo V) : Set (PTwo V) :=
  {s | ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ Tendsto (fun j => q (τ j)) atTop (𝓝 s)}

theorem mem_limitSet_iff : s ∈ limitSet q ↔ MapClusterPt s atTop q :=
  ⟨fun ⟨_, hτ, hs⟩ => MapClusterPt.of_comp hτ hs.mapClusterPt, fun h =>
    let ⟨τ, h1, h2⟩ := h.exists_seq_tendsto
    ⟨τ, h2, h1⟩⟩

theorem isClosed_limitSet (q : ℝ → PTwo V) : IsClosed (limitSet q) := by
  have e : limitSet q = {s | ClusterPt s (map q atTop)} := by ext s; exact mem_limitSet_iff
  rw [e]
  exact isClosed_setOf_clusterPt

theorem IsFlow.isCompact_limitSet (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q) :
    IsCompact (limitSet q) := by
  refine (hq.isCompact_closure hp).of_isClosed_subset (isClosed_limitSet q) fun s ⟨τ, hτ, hs⟩ => ?_
  refine mem_closure_of_tendsto hs ?_
  filter_upwards [hτ.eventually_ge_atTop 0] with j hj using mem_image_of_mem q hj

/-- a closed condition holding at arbitrarily large times holds at some limit -/
theorem IsFlow.exists_mem_limitSet (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q) {C : Set (PTwo V)}
    (hC : IsClosed C) (h : ∃ᶠ t in atTop, q t ∈ C) : ∃ s ∈ limitSet q, s ∈ C := by
  have key (n : ℕ) : ∃ t : ℝ, (n : ℝ) ≤ t ∧ q t ∈ C := by
    obtain ⟨t, h1, h2⟩ := (h.and_eventually (eventually_ge_atTop (n : ℝ))).exists
    exact ⟨t, h2, h1⟩
  choose t ht htC using key
  have htop : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨s, -, σ, hσ, hs⟩ := (hq.isCompact_closure hp).tendsto_subseq (x := fun n => q (t n))
    fun n => subset_closure (mem_image_of_mem q (n.cast_nonneg.trans (ht n)))
  exact ⟨s, ⟨t ∘ σ, htop.comp hσ.tendsto_atTop, hs⟩, hC.mem_of_tendsto hs (Eventually.of_forall fun n => htC (σ n))⟩

/-- the mean is `1`-Lipschitz in `W₂` -/
theorem norm_integral_sub_le_dist (q q' : PTwo V) : ‖∫ x, x ∂q.meas - ∫ x, x ∂q'.meas‖ ≤ dist q q' := by
  obtain ⟨π, _, X, Y, _, _, _, hX, hY, hd⟩ := exists_isCoupling_norm_eq_dist q q'
  have e (Z : Lp V 2 π) : ∫ x, x ∂(lawOf Z).meas = ∫ w, Z w ∂π := by
    rw [lawOf_meas, integral_map (f := fun x : V => x) (Lp.aestronglyMeasurable Z).aemeasurable aestronglyMeasurable_id]
  have hi (Z : Lp V 2 π) : Integrable Z π := (Lp.memLp Z).integrable (by norm_num)
  have h1 : ∫ x, x ∂q.meas - ∫ x, x ∂q'.meas = ∫ w, (X - Y : Lp V 2 π) w ∂π := by
    rw [← hX, ← hY, e, e, ← integral_sub (hi X) (hi Y)]
    exact integral_congr_ae ((Lp.coeFn_sub X Y).mono fun w hw => by rw [hw, Pi.sub_apply])
  rw [h1, ← hd]
  have h2 : ‖∫ w, (X - Y : Lp V 2 π) w ∂π‖ ^ 2 ≤ ‖X - Y‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    have hY' : MemLp (fun w => ‖(X - Y : Lp V 2 π) w‖) 2 π := (Lp.memLp (X - Y)).norm
    have h3 := variance_nonneg (fun w => ‖(X - Y : Lp V 2 π) w‖) π
    rw [variance_eq_sub hY'] at h3
    have h4 : ‖∫ w, (X - Y : Lp V 2 π) w ∂π‖ ^ 2 ≤ (∫ w, ‖(X - Y : Lp V 2 π) w‖ ∂π) ^ 2 := by
      gcongr; exact norm_integral_le_integral_norm _
    exact h4.trans (sub_nonneg.1 h3)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- the total variance is continuous in `W₂` -/
theorem continuous_totalVar : Continuous (totalVar : PTwo V → ℝ) := by
  have h : Continuous fun q : PTwo V => ∫ x, x ∂q.meas :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun q q' => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm]; exact norm_integral_sub_le_dist q q').continuous
  exact (continuous_integral_norm_sq.sub (h.norm.pow 2)).congr fun q => (totalVar_eq q).symm

/-- **the lower limit of the mean divergence** (lines 3346–3353) -/
theorem IsFlow.liminf_integral_divergence (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hq : IsFlow (fun _ => ε) p q) :
    ∃ M : ℝ, IsGreatest (totalVar '' limitSet q) M ∧
      IsLeast ((fun s => ε.1 * ∫ x, divergence (velocity ε s p) x ∂s.meas) '' limitSet q) (totalVar p - M) ∧
      (ε.1 : EReal) * liminf (fun t => ((∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas : ℝ) : EReal)) atTop =
        ((totalVar p - M : ℝ) : EReal) := by
  have hp' := hp.hasGaussianMoment hm
  have hε := ε.2
  have hst (s) (hs : s ∈ limitSet q) : ε.1 * ∫ x, divergence (velocity ε s p) x ∂s.meas = totalVar p - totalVar s :=
    (hq.isStationary_of_mapClusterPt hm hp hp' (mem_limitSet_iff.1 hs)).integral_divergence_eq hp'
  have hne : (limitSet q).Nonempty := by
    obtain ⟨s, hs, -⟩ := hq.exists_mem_limitSet hp' isClosed_univ (Frequently.of_forall fun _ => mem_univ _)
    exact ⟨s, hs⟩
  obtain ⟨M, hM⟩ := ((hq.isCompact_limitSet hp').image continuous_totalVar).exists_isGreatest (hne.image _)
  obtain ⟨s₀, hs₀, hs₀M⟩ := hM.1
  refine ⟨M, hM, ⟨⟨s₀, hs₀, by simp only [hst s₀ hs₀, hs₀M]⟩, ?_⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    simp only [hst s hs]
    linarith [hM.2 (mem_image_of_mem _ hs)]
  set φ : PTwo V → ℝ := fun s => ∫ x, divergence (velocity ε s p) x ∂s.meas with hφ
  have hφc : Continuous φ := continuous_integral_divergence ε hp'
  set c : ℝ := (totalVar p - M) / ε.1 with hc
  have hφL (s) (hs : s ∈ limitSet q) : φ s = (totalVar p - totalVar s) / ε.1 := by
    rw [eq_div_iff hε.ne', mul_comm]; exact hst s hs
  have key : liminf (fun t => ((φ (q t) : ℝ) : EReal)) atTop = (c : EReal) := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
      obtain ⟨b, hcb, hbz⟩ := EReal.lt_iff_exists_real_btwn.1 hz
      have hcb' : c < b := by exact_mod_cast hcb
      refine (liminf_le_of_frequently_le' ?_).trans hbz.le
      obtain ⟨τ, hτ, hs⟩ := hs₀
      have h1 : Tendsto (fun j => φ (q (τ j))) atTop (𝓝 c) := by
        have := (hφc.tendsto s₀).comp hs
        rwa [hφL s₀ ⟨τ, hτ, hs⟩, hs₀M] at this
      refine hτ.frequently (Eventually.frequently ?_)
      filter_upwards [h1.eventually (gt_mem_nhds hcb')] with j hj
      exact_mod_cast hj.le
    · refine le_of_forall_lt fun z hz => ?_
      obtain ⟨b, hzb, hbc⟩ := EReal.lt_iff_exists_real_btwn.1 hz
      have hbc' : b < c := by exact_mod_cast hbc
      refine hzb.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
      by_contra hcon
      obtain ⟨s, hs, hsb⟩ := hq.exists_mem_limitSet hp' (isClosed_le hφc continuous_const) (C := {s | φ s ≤ b})
        ((not_eventually.1 hcon).mono fun t ht => by
          have h1 := not_le.1 ht
          have h2 : φ (q t) < b := by exact_mod_cast h1
          exact h2.le)
      have h1 : φ s ≤ b := hsb
      rw [hφL s hs] at h1
      have h2 : c ≤ (totalVar p - totalVar s) / ε.1 := by
        rw [hc]; gcongr; exact hM.2 (mem_image_of_mem _ hs)
      linarith
  rw [key, ← EReal.coe_mul, hc, mul_div_cancel₀ _ hε.ne']

/-- **the limits obtained by the choice of times in Lemma 3.4** are precisely those of maximal total variance
(lines 3354–3356) -/
theorem IsFlow.exists_tendsto_liminf_iff (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hq : IsFlow (fun _ => ε) p q)
    (s : PTwo V) :
    (∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      Tendsto (fun j => ((∫ x, divergence (velocity ε (q (τ j)) p) x ∂(q (τ j)).meas : ℝ) : EReal)) atTop
        (𝓝 (liminf (fun t => ((∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas : ℝ) : EReal)) atTop)) ∧
      Tendsto (fun j => q (τ j)) atTop (𝓝 s)) ↔
    s ∈ limitSet q ∧ ∀ s' ∈ limitSet q, totalVar s' ≤ totalVar s := by
  have hp' := hp.hasGaussianMoment hm
  have hε := ε.2
  obtain ⟨M, hM, -, hlim⟩ := hq.liminf_integral_divergence hm hp
  have hst (s) (hs : s ∈ limitSet q) : ε.1 * ∫ x, divergence (velocity ε s p) x ∂s.meas = totalVar p - totalVar s :=
    (hq.isStationary_of_mapClusterPt hm hp hp' (mem_limitSet_iff.1 hs)).integral_divergence_eq hp'
  set φ : PTwo V → ℝ := fun s => ∫ x, divergence (velocity ε s p) x ∂s.meas with hφ
  have hφc : Continuous φ := continuous_integral_divergence ε hp'
  set I := liminf (fun t => ((φ (q t) : ℝ) : EReal)) atTop with hI
  have hIc : I = (((totalVar p - M) / ε.1 : ℝ) : EReal) := by
    have h1 : ((ε.1⁻¹ : ℝ) : EReal) * ((ε.1 : EReal) * I) = I := by
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hε.ne', EReal.coe_one, one_mul]
    rw [← h1, hlim, ← EReal.coe_mul, inv_mul_eq_div]
  have hval {τ : ℕ → ℝ} (hs : Tendsto (fun j => q (τ j)) atTop (𝓝 s)) :
      Tendsto (fun j => ((φ (q (τ j)) : ℝ) : EReal)) atTop (𝓝 ((φ s : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp ((hφc.tendsto s).comp hs)
  constructor
  · rintro ⟨τ, hτ, h1, hs⟩
    have hsL : s ∈ limitSet q := ⟨τ, hτ, hs⟩
    refine ⟨hsL, fun s' hs' => ?_⟩
    have h2 := tendsto_nhds_unique h1 (hval hs)
    rw [hIc, EReal.coe_eq_coe_iff, div_eq_iff hε.ne', mul_comm] at h2
    have h3 := hst s hsL
    have h4 := hM.2 (mem_image_of_mem _ hs')
    have h5 : ε.1 * φ s = totalVar p - totalVar s := h3
    linarith
  · rintro ⟨⟨τ, hτ, hs⟩, hmax⟩
    refine ⟨τ, hτ, ?_, hs⟩
    have hsL : s ∈ limitSet q := ⟨τ, hτ, hs⟩
    have h1 : totalVar s = M := by
      obtain ⟨s', hs', hs'M⟩ := hM.1
      exact le_antisymm (hM.2 (mem_image_of_mem _ hsL)) (hs'M ▸ hmax s' hs')
    have h2 : I = ((φ s : ℝ) : EReal) := by
      rw [hIc, EReal.coe_eq_coe_iff, div_eq_iff hε.ne', mul_comm]
      exact (h1 ▸ hst s hsL).symm
    rw [h2]
    exact hval hs

/-- **limits of maximal total variance belong to `𝒲_ε(p)`** for initial data having a density (lines 1136, 3354) -/
theorem IsFlow.mem_stationaryAbove_of_maximal (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hq : IsFlow (fun _ => ε) p q) (hac : (q 0).meas ≪ volume) (hs : s ∈ limitSet q)
    (hmax : ∀ s' ∈ limitSet q, totalVar s' ≤ totalVar s) : s ∈ stationaryAbove ε p := by
  obtain ⟨-, τ, s', hτ, hs', h⟩ := stationary_selection ε hm hp hq hac
  exact ⟨hq.isStationary_of_mapClusterPt hm hp (hp.hasGaussianMoment hm) (mem_limitSet_iff.1 hs),
    h.2.trans (hmax s' ⟨τ, hτ, hs'⟩)⟩

/-- **the mean divergence and the total variance balance along the flow** (lines 3360–3365) -/
theorem IsFlow.tendsto_divergence_add_totalVar (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    (hq : IsFlow (fun _ => ε) p q) :
    Tendsto (fun t => ε.1 * ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas + totalVar (q t) - totalVar p) atTop
      (𝓝 0) := by
  have hp' := hp.hasGaussianMoment hm
  set h : PTwo V → ℝ := fun s => ε.1 * ∫ x, divergence (velocity ε s p) x ∂s.meas + totalVar s - totalVar p with hh
  have hc : Continuous h := (((continuous_integral_divergence ε hp').const_mul _).add continuous_totalVar).sub continuous_const
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  by_contra hcon
  obtain ⟨s, hs, hsη⟩ := hq.exists_mem_limitSet hp' (isClosed_le continuous_const (hc.dist continuous_const))
    (C := {s | η ≤ dist (h s) 0}) ((not_eventually.1 hcon).mono fun t ht => not_lt.1 ht)
  have h1 := (hq.isStationary_of_mapClusterPt hm hp hp' (mem_limitSet_iff.1 hs)).integral_divergence_eq hp'
  have h2 : h s = 0 := by simp only [hh, h1]; ring
  have h3 : η ≤ dist (h s) 0 := hsη
  rw [h2, dist_self] at h3
  linarith

/-- **the time average of the total variance** (lines 3366–3373), the equality -/
theorem IsFlow.liminf_average_totalVar (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hq : IsFlow (fun _ => ε) p q) :
    liminf (fun T : ℝ => ((T⁻¹ * ∫ t in (0 : ℝ)..T, totalVar (q t) : ℝ) : EReal)) atTop =
      (totalVar p : EReal) - (ε.1 : EReal) * limsup (fun T : ℝ =>
        ((T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas : ℝ) : EReal)) atTop := by
  have hp' := hp.hasGaussianMoment hm
  have hε := ε.2
  have hd := hq.continuousOn_integral_divergence hp'
  have hqc : ContinuousOn q (Ici 0) := by
    obtain ⟨Ω, _, P, _, X, hX, hXq⟩ := hq
    exact (continuous_lawOf.comp_continuousOn hX.continuousOn).congr fun t ht => hXq t ht
  have hv : ContinuousOn (fun t => totalVar (q t)) (Ici 0) := continuous_totalVar.comp_continuousOn hqc
  set D : ℝ → ℝ := fun T => T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas with hD
  -- the antitone map
  have h1 : (totalVar p : EReal) - (ε.1 : EReal) * limsup (fun T => (D T : EReal)) atTop =
      liminf (fun T => ((totalVar p - ε.1 * D T : ℝ) : EReal)) atTop := by
    have hanti : Antitone fun x : EReal => (totalVar p : EReal) - (ε.1 : EReal) * x := fun x y hxy =>
      EReal.sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hxy (by exact_mod_cast hε.le))
    have hcont : Continuous fun x : EReal => (totalVar p : EReal) - (ε.1 : EReal) * x := by
      have c1 : Continuous fun x : EReal => (ε.1 : EReal) * x :=
        continuous_iff_continuousAt.2 fun x =>
          have h0 : (ε.1 : EReal) ≠ 0 := by exact_mod_cast hε.ne'
          (EReal.continuousAt_mul (p := ((ε.1 : EReal), x)) (Or.inl h0) (Or.inl h0) (Or.inl (EReal.coe_ne_bot _))
            (Or.inl (EReal.coe_ne_top _))).comp (continuousAt_const.prodMk continuousAt_id)
      refine continuous_iff_continuousAt.2 fun x => ?_
      simp only [sub_eq_add_neg]
      exact (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))).comp
        (continuousAt_const.prodMk (continuous_neg.comp c1).continuousAt)
    have := hanti.map_limsup_of_continuousAt (F := atTop) (fun T => (D T : EReal)) hcont.continuousAt
    rw [this]
    congr 1
  rw [h1]
  refine liminf_eq_liminf_of_tendsto_sub ?_
  have h2 := tendsto_average_zero (((hd.const_smul ε.1).add hv).sub continuousOn_const)
    (hq.tendsto_divergence_add_totalVar hm hp)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hint {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 0)) : IntervalIntegrable h volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT.le]; exact hc.mono Icc_subset_Ici_self
  have i1 := (hint hd).const_mul ε.1
  have i2 := hint hv
  have h3 : ∫ t in (0 : ℝ)..T, (ε.1 * ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas + totalVar (q t) - totalVar p) =
      ε.1 * (∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas) +
        (∫ t in (0 : ℝ)..T, totalVar (q t)) - T * totalVar p := by
    rw [intervalIntegral.integral_sub (i1.add i2) intervalIntegrable_const, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  change T⁻¹ * ∫ t in (0 : ℝ)..T, (ε.1 * ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas + totalVar (q t) - totalVar p) = _
  rw [h3, hD]
  field_simp
  ring

/-- **the time average of the total variance** (lines 3366–3373), the lower bound -/
theorem IsFlow.totalVar_le_liminf_average (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hq : IsFlow (fun _ => ε) p q)
    (hac : (q 0).meas ≪ volume) :
    (totalVar p : EReal) ≤ liminf (fun T : ℝ => ((T⁻¹ * ∫ t in (0 : ℝ)..T, totalVar (q t) : ℝ) : EReal)) atTop := by
  rw [hq.liminf_average_totalVar hm hp]
  have h1 := (stationary_selection ε hm hp hq hac).1
  have h2 : (ε.1 : EReal) * limsup (fun T : ℝ =>
      ((T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, divergence (velocity ε (q t) p) x ∂(q t).meas : ℝ) : EReal)) atTop ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast ε.2.le) h1
  calc (totalVar p : EReal) = (totalVar p : EReal) - 0 := (sub_zero _).symm
    _ ≤ _ := EReal.sub_le_sub le_rfl h2

end SGF
