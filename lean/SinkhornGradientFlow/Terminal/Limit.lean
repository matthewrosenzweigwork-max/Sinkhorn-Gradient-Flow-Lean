module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Particles
import SinkhornGradientFlow.Terminal.Moment
import SinkhornGradientFlow.Strict.MomentCompact
import SinkhornGradientFlow.Strict.Closeness
import SinkhornGradientFlow.Flow.Field
import SinkhornGradientFlow.Interval.ExpandingAtom

/-! # The limit of the terminal measures

Manuscript, Section 6.2, lines 8340–8398. The dynamics enter only through stationarity and (sc:one-label). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

/-- on the line the derivatives of the velocities converge locally uniformly when the target varies as well -/
theorem tendsto_deriv_velocity_prod {ε : Coeff} {sn νn : ℕ → PTwo ℝ} {s ν : PTwo ℝ} (hs : Tendsto sn atTop (𝓝 s))
    (hν : Tendsto νn atTop (𝓝 ν)) (hG : HasGaussianMoment ν.meas) {a : ℝ} (ha : 0 < a) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hmom : ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(νn n).meas ≤ K) (x : ℝ) :
    Tendsto (fun z : ℕ × ℝ => velocity ε (sn z.1) (νn z.1) z.2) (atTop ×ˢ 𝓝 x) (𝓝 (velocity ε s ν x)) ∧
      Tendsto (fun z : ℕ × ℝ => deriv (velocity ε (sn z.1) (νn z.1)) z.2) (atTop ×ˢ 𝓝 x) (𝓝 (deriv (velocity ε s ν) x)) := by
  have hc := WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := ℝ)
  have key (u : ℕ → ℕ × ℝ) (hu : Tendsto u atTop (atTop ×ˢ 𝓝 x)) := tendsto_velocity_of_moment (tendsto_const_nhds (x := ε))
    ((hc.tendsto s).comp (hs.comp (tendsto_fst.comp hu))) ((hc.tendsto ν).comp (hν.comp (tendsto_fst.comp hu))) hG ha hK
    (fun n => hmom (u n).1) (tendsto_snd.comp hu)
  refine ⟨tendsto_of_seq_tendsto fun u hu => (key u hu).1, tendsto_of_seq_tendsto fun u hu => ?_⟩
  have := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _).comp (key u hu).2
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv] using this

/-- every point of the support of a weak limit is a limit of points of the supports -/
theorem exists_mem_support_tendsto {sn : ℕ → PTwo ℝ} {s : PTwo ℝ} (hs : Tendsto sn atTop (𝓝 s)) {x : ℝ}
    (hx : x ∈ s.meas.support) : ∃ xn : ℕ → ℝ, (∀ n, xn n ∈ (sn n).meas.support) ∧ Tendsto xn atTop (𝓝 x) := by
  have hw : Tendsto (fun n => (sn n : ProbabilityMeasure ℝ)) atTop (𝓝 s) :=
    ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := ℝ)).tendsto s).comp hs
  have hne : ∀ n, ((sn n).meas.support).Nonempty := fun n => Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)
  choose xn h1 h2 using fun n => Measure.isClosed_support.exists_infDist_eq_dist (hne n) x
  refine ⟨xn, h1, tendsto_iff_dist_tendsto_zero.2 (tendsto_order.2 ⟨fun r hr => .of_forall fun _ => hr.trans_le dist_nonneg,
    fun r hr => ?_⟩)⟩
  have h3 : 0 < s.meas (Metric.ball x r) := (Measure.mem_support_iff_forall x).1 hx _ (Metric.ball_mem_nhds x hr)
  have h4 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw (Metric.isOpen_ball (x := x) (ε := r))
  filter_upwards [eventually_lt_of_lt_liminf (h3.trans_le h4)] with n hn
  obtain ⟨y, hy, hy'⟩ : ((sn n).meas.support ∩ Metric.ball x r).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h5 : (sn n).meas (Metric.ball x r) ≤ (sn n).meas ((sn n).meas.support)ᶜ :=
      measure_mono fun y hy hy' => (h ▸ (⟨hy', hy⟩ : y ∈ (sn n).meas.support ∩ Metric.ball x r) : y ∈ (∅ : Set ℝ))
    rw [Measure.measure_compl_support] at h5
    exact absurd hn (not_lt.2 h5)
  rw [dist_comm, ← h2 n]
  exact (Metric.infDist_le_dist_of_mem hy).trans_lt (by rwa [dist_comm])

/-- **the limit of the terminal measures**: let `s_n` be stationary for `ν_n → p`, with atoms of mass at most `c_n → 0` at the
points with `V_{s_n,ν_n}' > 0`. Then `s_n → p` in `W₂`. -/
theorem tendsto_of_terminal (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p : PTwo ℝ} (hp : p ∈ targetClass 2 m L)
    {sn νn : ℕ → PTwo ℝ} (hν : Tendsto νn atTop (𝓝 p)) {a C : ℝ} (ha : 0 < a)
    (hmom : ∀ n, Integrable (fun y => Real.exp (a * y ^ 2)) (νn n).meas ∧ ∫ y, Real.exp (a * y ^ 2) ∂(νn n).meas ≤ C)
    (hst : ∀ n, IsStationary ε (sn n) (νn n)) {c : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 0))
    (hatom : ∀ n z, 0 < deriv (velocity ε (sn n) (νn n)) z → (sn n).meas {z} ≤ c n) : Tendsto sn atTop (𝓝 p) := by
  obtain ⟨U, hU, hge, hle, hpU⟩ := hp
  have hG : HasGaussianMoment p.meas := IsStronglyLogConcave.hasGaussianMoment (m := m) hm ⟨U, hU, hge, hpU⟩
  have hε := ε.2
  -- the common moments
  set b := min (a / 4) (1 / (16 * ε.1)) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : 4 * b ≤ a := by linarith [min_le_left (a / 4) (1 / (16 * ε.1))]
  have hb2 : 8 * b * ε.1 < 1 := by
    have h1 : b ≤ 1 / (16 * ε.1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have to_lint {q : PTwo ℝ} {r D : ℝ} (h : Integrable (fun y => Real.exp (r * y ^ 2)) q.meas ∧ ∫ y, Real.exp (r * y ^ 2) ∂q.meas ≤ D) :
      ∫⁻ y, ENNReal.ofReal (Real.exp (r * ‖y‖ ^ 2)) ∂q.meas ≤ ENNReal.ofReal D := by
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal h.2
  have hmem : ∀ n, sn n ∈ gaussianSet ℝ b (ENNReal.ofReal ((1 - 8 * b * ε.1) ^ (-(1 / 4) : ℝ) * C ^ (1 / 2 : ℝ))) := fun n =>
    to_lint ((hst n).integral_exp_sq_le hb0 hb1 hb2 (hmom n).1 (hmom n).2)
  refine tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨s, -, φ, hφ, hs⟩ := (isCompact_gaussianSet hb0 ENNReal.ofReal_ne_top).tendsto_subseq fun n => hmem (σ n)
  refine ⟨φ, ?_⟩
  have hσφ := hσ.comp hφ.tendsto_atTop
  suffices hsp : s = p by rw [← hsp]; exact hs
  have hw : Tendsto (fun n => (sn (σ (φ n)) : ProbabilityMeasure ℝ)) atTop (𝓝 s) :=
    ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := ℝ)).tendsto s).comp hs
  have hV := tendsto_deriv_velocity_prod (ε := ε) hs (hν.comp hσφ) hG ha ENNReal.ofReal_ne_top
    fun n => to_lint (hmom (σ (φ n)))
  -- the limit is stationary
  have hsst : IsStationary ε s p := fun x hx => by
    obtain ⟨xn, h1, h2⟩ := exists_mem_support_tendsto hs hx
    have h3 := (hV x).1.comp (tendsto_id.prodMk h2)
    refine tendsto_nhds_unique (h3.congr fun n => ?_) tendsto_const_nhds
    exact hst _ _ (h1 n)
  by_contra hne
  obtain ⟨x, -, hx, hx'⟩ := exists_expanding_atom ε hm hU hge hle hpU hsst hne
  -- on an interval about the expanding atom the velocities are strictly increasing
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 ((hV x).2.eventually (lt_mem_nhds hx'))
  obtain ⟨r, hr, hrB⟩ := Metric.eventually_nhds_iff_ball.1 hB
  have hball : ∀ᶠ n in atTop, (sn (σ (φ n))).meas (Metric.ball x r) ≤ c (σ (φ n)) := by
    filter_upwards [hA] with n hn
    set q := sn (σ (φ n))
    set ν := νn (σ (φ n))
    have hd : ∀ y ∈ Metric.ball x r, 0 < deriv (velocity ε q ν) y := fun y hy => hAB hn (hrB y hy)
    have hνG : HasGaussianMoment ν.meas := ⟨a, ha, by simpa only [Real.norm_eq_abs, sq_abs] using (hmom (σ (φ n))).1⟩
    have hmono : StrictMonoOn (velocity ε q ν) (Metric.ball x r) := by
      refine strictMonoOn_of_deriv_pos (convex_ball x r) (differentiable_velocity ε q hνG).continuous.continuousOn fun y hy => ?_
      rw [Metric.isOpen_ball.interior_eq] at hy
      exact hd y hy
    have h1 : q.meas (Metric.ball x r) = q.meas (Metric.ball x r ∩ q.meas.support) :=
      (measure_inter_conull Measure.measure_compl_support).symm
    rw [h1]
    rcases (Metric.ball x r ∩ q.meas.support).eq_empty_or_nonempty with h2 | ⟨z, hz, hz'⟩
    · rw [h2, measure_empty]; exact zero_le
    · refine (measure_mono fun y hy => ?_).trans (hatom _ z (hd z hz))
      exact hmono.injOn hy.1 hz ((hst _ y hy.2).trans (hst _ z hz').symm)
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw (Metric.isOpen_ball (x := x) (ε := r))
  have h2 : liminf (fun n => (sn (σ (φ n))).meas (Metric.ball x r)) atTop ≤ 0 :=
    (liminf_le_liminf hball).trans_eq (hc.comp hσφ).liminf_eq
  have h3 : s.meas {x} ≤ 0 := (measure_mono (singleton_subset_iff.2 (Metric.mem_ball_self hr))).trans (h1.trans h2)
  exact absurd hx (not_lt.2 h3)

/-- **one `n₀` for all terminal configurations** -/
theorem exists_forall_dist_empirical_le (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p : PTwo ℝ} (hp : p ∈ targetClass 2 m L)
    {pM : ℕ → PTwo ℝ} (hlim : Tendsto pM atTop (𝓝 p))
    (hmom : ∃ a > 0, ∃ C : ℝ, ∀ M, Integrable (fun y => Real.exp (a * y ^ 2)) (pM M).meas ∧
      ∫ y, Real.exp (a * y ^ 2) ∂(pM M).meas ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N], n₀ ≤ N → n₀ ≤ M → ∀ y : Fin N → ℝ, IsStationary ε (empirical y) (pM M) →
      (∀ z, 0 < deriv (velocity ε (empirical y) (pM M)) z → (empirical y).meas {z} ≤ (N : ℝ≥0∞)⁻¹) →
        dist (empirical y) p ≤ δ := by
  obtain ⟨a, ha, C, hC⟩ := hmom
  by_contra hcon
  push Not at hcon
  choose N M hN h1 h2 y h3 h4 h5 using hcon
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono h1 tendsto_id
  have hMt : Tendsto M atTop atTop := tendsto_atTop_mono h2 tendsto_id
  have h6 := tendsto_of_terminal ε hm hp (hlim.comp hMt) ha (fun n => hC (M n)) h3
    (ENNReal.tendsto_inv_nat_nhds_zero.comp hNt) h4
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 h6) δ hδ).exists
  exact absurd hn (not_lt.2 (h5 n).le)

end SGF
