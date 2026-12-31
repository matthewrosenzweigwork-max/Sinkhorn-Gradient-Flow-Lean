module
public import SinkhornGradientFlow.Strip.Cutoff
public import SinkhornGradientFlow.Strip.HeatC
import SinkhornGradientFlow.Strip.Shift
import SinkhornGradientFlow.Functional.Moments
import SinkhornGradientFlow.Strict.TargetBounds
import SinkhornGradientFlow.Generic.LogRatio
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.Strong
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # The limit law has a positive analytic density in the class

Manuscript, l. 7898–7923. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SGF.Strip

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m L c : ℝ}

/-- lower bounds of the Hessian pass to pointwise limits -/
theorem hessianGE_of_tendsto {Uj : ℕ → V → ℝ} {U : V → ℝ} (hj : ∀ j, StrongConvexOn univ c (Uj j)) (h : ∀ x, Tendsto (fun j => Uj j x) atTop (𝓝 (U x))) (hU : ContDiff ℝ 2 U) :
    HessianGE c U := by
  have h1 : StrongConvexOn univ c U := by
    rw [strongConvexOn_iff_convex]
    exact convexOn_of_tendsto (l := atTop) (.of_forall fun j => strongConvexOn_iff_convex.1 (hj j)) fun x _ => (h x).sub_const _
  intro x v
  rw [iteratedFDeriv_two_apply]
  exact _root_.StrongConvexOn.le_fderiv_fderiv_self h1 univ_mem (.of_forall fun y => (hU.differentiable (by norm_num)) y)
    ((hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x) v

end general

variable {d : ℕ} {m L ϱ : ℝ}

theorem continuous_reC : Continuous (reC : CE d → E d) := by unfold reC; fun_prop
theorem continuous_imC : Continuous (imC : CE d → E d) := by unfold imC; fun_prop

/-- the limit of the extensions -/
theorem exists_limit_extension (hϱ : 0 < ϱ) {F : ℕ → CE d → ℂ} {W : ℕ → Set (CE d)} (hWt : ∀ j : ℕ, tube d j ϱ ⊆ W j) (hF : ∀ j, DifferentiableOn ℂ (F j) (W j))
    (h : ∀ j : ℕ, ∀ z ∈ tube d j ϱ, ‖F (j + 1) z - F j z‖ ≤ (1 / 2) ^ (j + 1)) :
    ∃ G : CE d → ℂ, (∀ n : ℕ, ∀ z ∈ tube d n ϱ, ‖F n z - G z‖ ≤ (1 / 2) ^ n) ∧ AnalyticOnNhd ℝ (fun x : E d => (G (toC x)).re) univ := by
  have h1 : ∀ z : CE d, ∃ c : ℂ, ‖imC z‖ ≤ ϱ → ∀ n : ℕ, ‖reC z‖ ≤ n → ‖F n z - c‖ ≤ (1 / 2) ^ n := fun z => by
    by_cases hz : ‖imC z‖ ≤ ϱ
    · obtain ⟨J, hJ⟩ := exists_nat_ge ‖reC z‖
      have h2 : ∀ n : ℕ, ‖reC z‖ ≤ n → ∀ k, dist (F (k + n) z) (F (k + 1 + n) z) ≤ (1 / 2) ^ n / 2 / 2 ^ k := fun n hn k => by
        rw [dist_comm, dist_eq_norm, show k + 1 + n = k + n + 1 by ring]
        refine (h (k + n) z ⟨hn.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]), hz⟩).trans (le_of_eq ?_)
        rw [pow_succ, pow_add]; field_simp; rw [← mul_pow]; norm_num
      obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (h2 J hJ))
      have hc' : Tendsto (fun k => F k z) atTop (𝓝 c) := (tendsto_add_atTop_iff_nat J).1 hc
      refine ⟨c, fun _ n hn => ?_⟩
      have := dist_le_of_le_geometric_two_of_tendsto₀ (h2 n hn) ((tendsto_add_atTop_iff_nat n).2 hc')
      rwa [zero_add, dist_eq_norm] at this
    · exact ⟨0, fun h => absurd h hz⟩
  choose G hG using h1
  have hG' : ∀ n : ℕ, ∀ z ∈ tube d n ϱ, ‖F n z - G z‖ ≤ (1 / 2) ^ n := fun n z hz => hG z hz.2 n hz.1
  refine ⟨G, hG', fun x _ => ?_⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt ‖x‖
  let T : Set (CE d) := {z | ‖reC z‖ < J ∧ ‖imC z‖ < ϱ}
  have hT : IsOpen T := (isOpen_lt continuous_reC.norm continuous_const).inter (isOpen_lt continuous_imC.norm continuous_const)
  have hTt : ∀ n ≥ J, T ⊆ tube d n ϱ := fun n hn z hz => ⟨hz.1.le.trans (by exact_mod_cast hn), hz.2.le⟩
  have h2 : TendstoUniformlyOn F G atTop T := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).eventually (gt_mem_nhds he), eventually_ge_atTop J] with n h3 h4 z hz
    rw [dist_comm, dist_eq_norm]
    exact (hG' n z (hTt n h4 hz)).trans_lt h3
  have h3 : DifferentiableOn ℂ G T := h2.differentiableOn ((eventually_ge_atTop J).mono fun n hn => (hF n).mono ((hTt n hn).trans (hWt n))) hT
  have hx : toC x ∈ T := by
    refine ⟨by rw [reC_toC]; exact hJ, ?_⟩
    rw [imC_toC, norm_zero]; exact hϱ
  have h4 : AnalyticAt ℂ G (toC x) := h3.analyticAt_of_finiteDimensional (hT.mem_nhds hx)
  have h5 : AnalyticAt ℝ (fun x : E d => G (toCL x)) x := AnalyticAt.comp (g := G) (f := (toCL : E d →L[ℝ] CE d)) (h4.restrictScalars (𝕜 := ℝ)) ((toCL : E d →L[ℝ] CE d).analyticAt x)
  exact (Complex.reCLM.analyticAt _).comp h5

/-- **l. 7898–7923**: the limit law has a positive analytic density in the class -/
theorem limit_density (hϱ : 0 < ϱ) {pj : ℕ → PTwo (E d)} {ν : PTwo (E d)} (hν : Tendsto pj atTop (𝓝 ν)) {U : ℕ → E d → ℝ} {F : ℕ → CE d → ℂ} {W : ℕ → Set (CE d)}
    (hU : ∀ j, IsClass m L (U j)) (hp : ∀ j, HasPotential (pj j) (U j)) (hWt : ∀ j : ℕ, tube d j ϱ ⊆ W j) (hF : ∀ j, DifferentiableOn ℂ (F j) (W j))
    (hFU : ∀ (j : ℕ) x, ‖x‖ ≤ j → F j (toC x) = (dens (U j) x : ℝ)) (h : ∀ j : ℕ, ∀ z ∈ tube d j ϱ, ‖F (j + 1) z - F j z‖ ≤ (1 / 2) ^ (j + 1)) :
    ν ∈ targetClass ⊤ m L ∧ HasAnalyticDensity ν.meas := by
  obtain ⟨G, hG, hGa⟩ := exists_limit_extension hϱ hWt hF h
  set f : E d → ℝ := fun x => (G (toC x)).re with hfd
  have cf : Continuous f := hGa.continuous
  have hdp : ∀ j x, 0 < dens (U j) x := fun j x => dens_pos (hp j) x
  have hdc : ∀ j, Continuous (dens (U j)) := fun j => continuous_dens (hU j).1.continuous
  have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnear : ∀ (n : ℕ) (x : E d), ‖x‖ ≤ n → |dens (U n) x - f x| ≤ (1 / 2) ^ n := fun n x hx => by
    have h1 := hG n (toC x) ⟨by rw [reC_toC]; exact hx, by rw [imC_toC, norm_zero]; exact hϱ.le⟩
    refine le_trans ?_ h1
    have e : dens (U n) x - f x = (F n (toC x) - G (toC x)).re := by rw [hFU n x hx]; simp [hfd]
    rw [e]; exact Complex.abs_re_le_norm _
  have hlim : ∀ x, Tendsto (fun n => dens (U n) x) atTop (𝓝 (f x)) := fun x => by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h0
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn using hnear n x hn
  have hf0 : ∀ x, 0 ≤ f x := fun x => ge_of_tendsto' (hlim x) fun n => (hdp n x).le
  -- the density of the limit law
  have hνf : ν.meas = volume.withDensity fun x => ENNReal.ofReal (f x) := by
    have : IsLocallyFiniteMeasure ((volume : Measure (E d)).withDensity fun x => ENNReal.ofReal (f x)) := IsLocallyFiniteMeasure.withDensity_ofReal cf
    refine Measure.ext_of_integral_eq_on_compactlySupported fun φ => ?_
    have cφ : Continuous φ := φ.continuous
    obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous cφ
    let ψ : E d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ cφ C hC
    have h1 : Tendsto (fun n => ∫ x, φ x ∂(pj n).meas) atTop (𝓝 (∫ x, φ x ∂ν.meas)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := E d)).tendsto ν).comp hν) ψ
    have e : ∀ {g : E d → ℝ}, Continuous g → (∀ x, 0 ≤ g x) → ∫ x, φ x ∂((volume : Measure (E d)).withDensity fun x => ENNReal.ofReal (g x)) = ∫ x, g x * φ x := fun {g} hg hg0 => by
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul]
    rw [e cf hf0]
    simp_rw [fun n => meas_eq_dens (hp n), fun n => e (hdc n) fun x => (hdp n x).le] at h1
    refine tendsto_nhds_unique h1 ?_
    obtain ⟨B, hB⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (|f x| + 1) * |φ x|) (.of_forall fun n => ((hdc n).mul cφ).aestronglyMeasurable) ?_ ?_ (ae_of_all _ fun x => (hlim x).mul_const _)
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with n hn
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hx : φ x = 0
      · rw [hx, abs_zero, mul_zero, mul_zero]
      · have h2 := hnear n x ((hB x (subset_tsupport _ hx)).trans hn)
        have h3 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        gcongr
        calc |dens (U n) x| = |f x + (dens (U n) x - f x)| := by congr 1; ring
          _ ≤ |f x| + 1 := (abs_add_le _ _).trans (by linarith)
    · exact (by fun_prop : Continuous fun x => (|f x| + 1) * |φ x|).integrable_of_hasCompactSupport (φ.hasCompactSupport.comp_left (g := fun t : ℝ => |t|) abs_zero).mul_left
  -- positivity
  have hmid : ∀ x z, f x ^ 2 ≤ Real.exp (L * ‖z‖ ^ 2) * (f (x + z) * f (x - z)) := fun x z => by
    refine le_of_tendsto_of_tendsto' ((hlim x).pow 2) (((hlim (x + z)).mul (hlim (x - z))).const_mul _) fun n => ?_
    have h1 := HessianLE.midpoint (hU n).contDiff_two (hU n).2.2 x z
    simp only [dens]
    set c := (∫ y, Real.exp (-U n y))⁻¹
    calc (c * Real.exp (-U n x)) ^ 2 = c ^ 2 * Real.exp (-U n x + -U n x) := by rw [Real.exp_add]; ring
      _ ≤ c ^ 2 * Real.exp (L * ‖z‖ ^ 2 + (-U n (x + z) + -U n (x - z))) := by gcongr ?_ * Real.exp ?_; linarith
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  have hfp : ∀ x, 0 < f x := fun y => by
    refine (hf0 y).lt_of_ne fun hy => ?_
    have h1 : ∀ x, f x = 0 := fun x => by
      have h2 := hmid x (y - x)
      rw [add_sub_cancel, ← hy, zero_mul, mul_zero] at h2
      exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg _))
    have h2 : ν.meas univ = 1 := measure_univ
    rw [hνf] at h2
    simp [h1] at h2
  -- the class
  have hlog : ∀ j x, Real.log (dens (U j) x) = -U j x - Real.log (∫ y, Real.exp (-U j y)) := fun j x => by
    rw [dens, Real.log_mul (inv_pos.2 (hp j).density.1).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv]; ring
  have hls : ContDiff ℝ ∞ fun x => Real.log (f x) := contDiff_iff_contDiffAt.2 fun x => ((hGa x (mem_univ x)).contDiffAt).log (hfp x).ne'
  have hls2 : ContDiff ℝ 2 fun x => Real.log (f x) := hls.of_le (by simp)
  have hll : ∀ x, Tendsto (fun j => Real.log (dens (U j) x)) atTop (𝓝 (Real.log (f x))) := fun x => (hlim x).log (hfp x).ne'
  have hcc : ∀ {c : ℝ} {W : E d → ℝ} (t : ℝ), StrongConvexOn univ c W → StrongConvexOn univ c fun x => W x + t := fun {c W} t h1 => by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
    have h2 := h1.2 hx hy ha hb hab
    have h5 : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul] at h2 ⊢
    linarith
  refine ⟨⟨fun x => -Real.log (f x), hls.neg, ?_, ?_, ?_⟩, f, hGa, hfp, hνf⟩
  · refine hessianGE_of_tendsto (Uj := fun j x => -Real.log (dens (U j) x)) (fun j => ?_) (fun x => (hll x).neg) hls2.neg
    have h1 := hcc (Real.log (∫ y, Real.exp (-U j y))) (HessianGE.strongConvexOn (hU j).contDiff_two (hU j).2.1)
    have e : (fun x => -Real.log (dens (U j) x)) = fun x => U j x + Real.log (∫ y, Real.exp (-U j y)) := funext fun x => by rw [hlog]; ring
    rw [e]; exact h1
  · have h3 : HessianGE (-L) fun x => Real.log (f x) := by
      refine hessianGE_of_tendsto (Uj := fun j x => Real.log (dens (U j) x)) (fun j => ?_) hll hls2
      have h4 : HessianGE (-L) fun x => -U j x := fun x v => by
        rw [show iteratedFDeriv ℝ 2 (fun y => -U j y) x = -iteratedFDeriv ℝ 2 (U j) x from iteratedFDeriv_neg_apply (f := U j), neg_mul]
        exact neg_le_neg ((hU j).2.2 x v)
      have h1 := hcc (-Real.log (∫ y, Real.exp (-U j y))) (HessianGE.strongConvexOn (hU j).contDiff_two.neg h4)
      have e : (fun x => Real.log (dens (U j) x)) = fun x => -U j x + -Real.log (∫ y, Real.exp (-U j y)) := funext fun x => by rw [hlog]; ring
      rw [e]; exact h1
    intro x v
    rw [show iteratedFDeriv ℝ 2 (fun y => -Real.log (f y)) x = -iteratedFDeriv ℝ 2 (fun y => Real.log (f y)) x from iteratedFDeriv_neg_apply (f := fun y => Real.log (f y))]
    have := h3 x v
    rw [neg_mul] at this
    exact neg_le.1 this
  · refine hasPotential_of_density one_pos hls.neg.continuous.measurable ?_
    simp only [neg_neg, one_mul, Real.exp_log (hfp _)]
    exact hνf

end SGF.Strip
