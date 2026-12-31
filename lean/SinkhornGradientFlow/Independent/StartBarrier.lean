module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.L2Space

/-! # A barrier for the pointwise size of a differentiable curve in `L²`

The squared `L²` distance of `U s` to the set `{‖Z‖ ≤ ρ s}` obeys a Gronwall inequality when the radial speed of `U` at its
radial projection is below `ρ'`. This replaces the "first contact" arguments (lines 17445 to 17458). -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- the radial projection on the ball of radius `ρ` -/
@[expose] def radProj (ρ : ℝ) (x : E) : E := (min 1 (ρ / ‖x‖)) • x

lemma radProj_of_le {ρ : ℝ} {x : E} (h : ‖x‖ ≤ ρ) : radProj ρ x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [radProj, smul_zero]
  · rw [radProj, min_eq_left ((one_le_div (norm_pos_iff.2 hx)).2 h), one_smul]

lemma norm_radProj_le_self {ρ : ℝ} (ρ0 : 0 ≤ ρ) (x : E) : ‖radProj ρ x‖ ≤ ‖x‖ := by
  have m0 : 0 ≤ min 1 (ρ / ‖x‖) := le_min zero_le_one (div_nonneg ρ0 (norm_nonneg x))
  rw [radProj, norm_smul, Real.norm_of_nonneg m0]
  exact mul_le_of_le_one_left (norm_nonneg x) (min_le_left _ _)

lemma norm_radProj_le {ρ : ℝ} (ρ0 : 0 ≤ ρ) (x : E) : ‖radProj ρ x‖ ≤ ρ := by
  rcases le_or_gt ‖x‖ ρ with h | h
  · rwa [radProj_of_le h]
  have x0 : 0 < ‖x‖ := ρ0.trans_lt h
  have m : min 1 (ρ / ‖x‖) = ρ / ‖x‖ := min_eq_right ((div_le_one x0).2 h.le)
  rw [radProj, m, norm_smul, Real.norm_of_nonneg (div_nonneg ρ0 x0.le), div_mul_cancel₀ _ x0.ne']

lemma norm_sub_radProj {ρ : ℝ} (ρ0 : 0 ≤ ρ) (x : E) : ‖x - radProj ρ x‖ = max (‖x‖ - ρ) 0 := by
  rcases le_or_gt ‖x‖ ρ with h | h
  · rw [radProj_of_le h, sub_self, norm_zero, max_eq_right (sub_nonpos.2 h)]
  have x0 : 0 < ‖x‖ := ρ0.trans_lt h
  have m : min 1 (ρ / ‖x‖) = ρ / ‖x‖ := min_eq_right ((div_le_one x0).2 h.le)
  have le : ρ / ‖x‖ ≤ 1 := (div_le_one x0).2 h.le
  have e : x - radProj ρ x = (1 - ρ / ‖x‖) • x := by rw [radProj, m, sub_smul, one_smul]
  rw [e, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 le), max_eq_left (sub_nonneg.2 h.le), sub_mul, one_mul,
    div_mul_cancel₀ _ x0.ne']

/-- the inner product of the excess with the projection -/
lemma inner_sub_radProj {ρ : ℝ} (ρ0 : 0 ≤ ρ) (x : E) :
    ⟪x - radProj ρ x, radProj ρ x⟫ = ρ * ‖x - radProj ρ x‖ := by
  rcases le_or_gt ‖x‖ ρ with h | h
  · rw [radProj_of_le h, sub_self, inner_zero_left, norm_zero, mul_zero]
  have x0 : 0 < ‖x‖ := ρ0.trans_lt h
  have m : min 1 (ρ / ‖x‖) = ρ / ‖x‖ := min_eq_right ((div_le_one x0).2 h.le)
  have le : ρ / ‖x‖ ≤ 1 := (div_le_one x0).2 h.le
  have e : x - radProj ρ x = (1 - ρ / ‖x‖) • x := by rw [radProj, m, sub_smul, one_smul]
  rw [e, radProj, m, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.2 le)]
  field_simp

lemma measurable_radProj [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (ρ : ℝ) :
    Measurable (radProj ρ : E → E) := by
  unfold radProj
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma memLp_radProj {ρ : ℝ} (ρ0 : 0 ≤ ρ) (U : Lp E 2 P) : MemLp (fun ω => radProj ρ (U ω)) 2 P := by
  have m : AEStronglyMeasurable (fun ω => radProj ρ (U ω)) P := by
    have a := Lp.aestronglyMeasurable U
    have c : AEStronglyMeasurable (fun ω => min 1 (ρ / ‖U ω‖)) P :=
      (measurable_const.min (measurable_const.div measurable_id)).comp_aemeasurable a.norm.aemeasurable
        |>.aestronglyMeasurable
    exact c.smul a
  exact (Lp.memLp U).of_le m (.of_forall fun ω => norm_radProj_le_self ρ0 _)

/-- the radial projection as an element of `L²` -/
def radLp (ρ : ℝ) (ρ0 : 0 ≤ ρ) (U : Lp E 2 P) : Lp E 2 P := (memLp_radProj ρ0 U).toLp _

lemma coeFn_radLp (ρ : ℝ) (ρ0 : 0 ≤ ρ) (U : Lp E 2 P) : radLp ρ ρ0 U =ᵐ[P] fun ω => radProj ρ (U ω) :=
  MemLp.coeFn_toLp _

/-- **the barrier**: if at every time the excess `U - Π U` has radial speed at most `K` times itself, then a curve that starts
below `ρ` stays below `ρ` -/
theorem ae_norm_le_of_barrier {U U' : ℝ → Lp E 2 P} {ρ ρ' : ℝ → ℝ} {a b K : ℝ}
    (dU : ∀ s ∈ Icc a b, HasDerivWithinAt U (U' s) (Icc a b) s) (dρ : ∀ s ∈ Icc a b, HasDerivAt ρ (ρ' s) s)
    (ρ0 : ∀ s ∈ Icc a b, 0 < ρ s) (start : ∀ᵐ ω ∂P, ‖U a ω‖ ≤ ρ a)
    (speed : ∀ s ∈ Ico a b, ∀ Q : Lp E 2 P, (Q =ᵐ[P] fun ω => radProj (ρ s) (U s ω)) →
      2 * ⟪U s - Q, U' s - (ρ' s / ρ s) • Q⟫ ≤ K * ‖U s - Q‖ ^ 2) :
    ∀ s ∈ Icc a b, ∀ᵐ ω ∂P, ‖U s ω‖ ≤ ρ s := by
  intro s0 hs0
  have ab : a ≤ b := hs0.1.trans hs0.2
  -- the excess
  have mem : ∀ s ∈ Icc a b, MemLp (fun ω => max (‖U s ω‖ - ρ s) 0) 2 P := fun s hs => by
    have c : Continuous fun x : ℝ => max (x - ρ s) 0 := (continuous_id.sub continuous_const).max continuous_const
    refine (Lp.memLp (U s)).norm.of_le (c.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (U s)).norm)
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (norm_nonneg _)]
    exact max_le (by linarith [(ρ0 s hs).le]) (norm_nonneg _)
  set φ : ℝ → ℝ := fun s => ∫ ω, max (‖U s ω‖ - ρ s) 0 ^ 2 ∂P with hφ
  have dist : ∀ s ∈ Icc a b, ∀ Q : Lp E 2 P, (Q =ᵐ[P] fun ω => radProj (ρ s) (U s ω)) → φ s = ‖U s - Q‖ ^ 2 := by
    intro s hs Q hQ
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U s) Q, hQ] with ω h1 h2
    rw [h1, Pi.sub_apply, h2, real_inner_self_eq_norm_sq, norm_sub_radProj (ρ0 s hs).le]
  have best : ∀ s ∈ Icc a b, ∀ Q : Lp E 2 P, (∀ᵐ ω ∂P, ‖Q ω‖ ≤ ρ s) → φ s ≤ ‖U s - Q‖ ^ 2 := by
    intro s hs Q hQ
    have e : ‖U s - Q‖ ^ 2 = ∫ ω, ‖U s ω - Q ω‖ ^ 2 ∂P := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (U s) Q] with ω h1
      rw [h1, Pi.sub_apply, real_inner_self_eq_norm_sq]
    have i : Integrable (fun ω => ‖U s ω - Q ω‖ ^ 2) P :=
      ((Lp.memLp (U s)).sub (Lp.memLp Q)).integrable_norm_pow two_ne_zero
    rw [e]
    refine integral_mono_ae (mem s hs).integrable_sq i (hQ.mono fun ω hω => ?_)
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (norm_nonneg _)) 2
    linarith [norm_sub_norm_le (U s ω) (Q ω)]
  have cU : ContinuousOn U (Icc a b) := fun s hs => (dU s hs).continuousWithinAt
  have cφ : ContinuousOn φ (Icc a b) := by
    have cΦ : ContinuousOn (fun s => if h : s ∈ Icc a b then (mem s h).toLp _ else 0) (Icc a b) := by
      intro s hs
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have lim : Tendsto (fun z => ‖U z - U s‖ + |ρ z - ρ s|) (𝓝[Icc a b] s) (𝓝 0) := by
        have h1 := tendsto_iff_norm_sub_tendsto_zero.1 (cU s hs)
        have h2 : Tendsto (fun z => |ρ z - ρ s|) (𝓝[Icc a b] s) (𝓝 0) := by
          have h3 := tendsto_iff_norm_sub_tendsto_zero.1 ((dρ s hs).continuousAt.continuousWithinAt (s := Icc a b))
          exact h3
        simpa using h1.add h2
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [dif_pos hz, dif_pos hs]
      have i1 : MemLp (fun ω => ‖U z ω - U s ω‖) 2 P := ((Lp.memLp (U z)).sub (Lp.memLp (U s))).norm
      have i2 : MemLp (fun _ : Ω => |ρ z - ρ s|) 2 P := memLp_const _
      have le : ‖(mem z hz).toLp _ - (mem s hs).toLp _‖ ≤ ‖i1.toLp _ + i2.toLp _‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [Lp.coeFn_sub ((mem z hz).toLp _) ((mem s hs).toLp _), (mem z hz).coeFn_toLp,
          (mem s hs).coeFn_toLp, Lp.coeFn_add (i1.toLp _) (i2.toLp _), i1.coeFn_toLp, i2.coeFn_toLp]
          with ω h1 h2 h3 h4 h5 h6
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply, h5, h6,
          Real.norm_of_nonneg (show 0 ≤ ‖U z ω - U s ω‖ + |ρ z - ρ s| by positivity), Real.norm_eq_abs]
        refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
        have e : ‖U z ω‖ - ρ z - (‖U s ω‖ - ρ s) = (‖U z ω‖ - ‖U s ω‖) - (ρ z - ρ s) := by ring
        rw [e]
        exact (abs_sub _ _).trans (add_le_add (abs_norm_sub_norm_le _ _) le_rfl)
      refine le.trans ((norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_)))
      · rw [Lp.norm_toLp, Lp.norm_def]
        congr 1
        have m : AEStronglyMeasurable (fun ω => U z ω - U s ω) P :=
          (Lp.aestronglyMeasurable (U z)).sub (Lp.aestronglyMeasurable (U s))
        refine (eLpNorm_norm (fun ω => U z ω - U s ω) m).trans ?_
        exact (eLpNorm_congr_ae (Lp.coeFn_sub (U z) (U s))).symm
      · rw [Lp.norm_toLp, eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
          ENNReal.one_rpow, mul_one, toReal_enorm, Real.norm_eq_abs, abs_abs]
    have e : EqOn φ (fun s => ‖if h : s ∈ Icc a b then (mem s h).toLp _ else 0‖ ^ 2) (Icc a b) := by
      intro s hs
      dsimp only
      rw [dif_pos hs, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(mem s hs).coeFn_toLp] with ω h
      rw [h, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (le_max_right _ _)]
    exact (cΦ.norm.pow 2).congr e
  have za : φ a = 0 := by
    refine integral_eq_zero_of_ae (start.mono fun ω h => ?_)
    change max (‖U a ω‖ - ρ a) 0 ^ 2 = 0
    rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
  -- Gronwall
  have key : ∀ s ∈ Icc a b, φ s ≤ gronwallBound 0 K 0 (s - a) := by
    refine le_gronwallBound_of_liminf_deriv_right_le (f' := fun s => K * φ s) cφ (fun s hs r hr => ?_) za.le
      (fun s _ => (add_zero _).ge)
    have hs' : s ∈ Icc a b := Ico_subset_Icc_self hs
    have rs : 0 < ρ s := ρ0 s hs'
    set Q := radLp (ρ s) rs.le (U s) with hQd
    have hQ : Q =ᵐ[P] fun ω => radProj (ρ s) (U s ω) := coeFn_radLp _ _ _
    set g : ℝ → ℝ := fun z => ‖U z - (ρ z / ρ s) • Q‖ ^ 2 with hg
    have gs : g s = φ s := by
      rw [hg]
      dsimp only
      rw [div_self rs.ne', one_smul, ← dist s hs' Q hQ]
    have nh : Icc a b ∈ 𝓝[Ioi s] s :=
      mem_of_superset (Ioc_mem_nhdsGT hs.2) fun z hz => ⟨hs.1.trans hz.1.le, hz.2⟩
    have dg : HasDerivWithinAt g (2 * ⟪U s - Q, U' s - (ρ' s / ρ s) • Q⟫) (Ioi s) s := by
      have d1 : HasDerivWithinAt U (U' s) (Ioi s) s := (dU s hs').mono_of_mem_nhdsWithin nh
      have d2 : HasDerivWithinAt (fun z => (ρ z / ρ s) • Q) ((ρ' s / ρ s) • Q) (Ioi s) s :=
        (((dρ s hs').div_const (ρ s)).smul_const Q).hasDerivWithinAt
      have d3 := (d1.sub d2).norm_sq
      have e : U s - (ρ s / ρ s) • Q = U s - Q := by rw [div_self rs.ne', one_smul]
      simp only [Pi.sub_apply, e] at d3
      exact d3
    have slope_lt : 2 * ⟪U s - Q, U' s - (ρ' s / ρ s) • Q⟫ < r := by
      refine lt_of_le_of_lt ?_ hr
      rw [dist s hs' Q hQ]
      exact speed s hs Q hQ
    have ev := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 dg |>.eventually_lt_const slope_lt
    refine (Eventually.and ev nh |>.and self_mem_nhdsWithin).frequently.mono fun z hz => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    have zs : 0 < z - s := sub_pos.2 h3
    refine lt_of_le_of_lt ?_ h1
    rw [slope_def_field, inv_mul_eq_div]
    refine (div_le_div_iff_of_pos_right zs).2 (sub_le_sub ?_ gs.le)
    refine best z h2 _ ?_
    have rz : 0 < ρ z := ρ0 z h2
    filter_upwards [Lp.coeFn_smul (ρ z / ρ s) Q, hQ] with ω e1 e2
    rw [e1, Pi.smul_apply, e2, norm_smul, Real.norm_of_nonneg (div_nonneg rz.le rs.le)]
    refine (mul_le_mul_of_nonneg_left (norm_radProj_le rs.le _) (div_nonneg rz.le rs.le)).trans_eq ?_
    rw [div_mul_cancel₀ _ rs.ne']
  have z0 : φ s0 ≤ 0 := by
    have h := key s0 hs0
    have e : gronwallBound 0 K 0 (s0 - a) = 0 := by
      by_cases hK : K = 0
      · rw [hK, gronwallBound_K0]
        ring
      · rw [gronwallBound_of_K_ne_0 hK]
        ring
    rwa [e] at h
  have zero : ∫ ω, max (‖U s0 ω‖ - ρ s0) 0 ^ 2 ∂P = 0 :=
    le_antisymm z0 (integral_nonneg fun _ => sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (mem s0 hs0).integrable_sq] at zero
  refine zero.mono fun ω h => ?_
  have h' : max (‖U s0 ω‖ - ρ s0) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h
  have := le_max_left (‖U s0 ω‖ - ρ s0) 0
  linarith

end SGF.StartText
