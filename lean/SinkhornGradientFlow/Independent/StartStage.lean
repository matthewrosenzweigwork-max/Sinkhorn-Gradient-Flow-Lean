module

public import SinkhornGradientFlow.Independent.StartPerturb
public import SinkhornGradientFlow.Independent.StartSpeed
public import SinkhornGradientFlow.Independent.StartResp
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # The perturbed target satisfies the hypotheses of the first stage (lines 17250 to 17270) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- a bound for `E[F · g(V)]` from a bound for `E[F | V]` -/
lemma lintegral_mul_le_of_condExp {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {μ : @Measure Ω m0}
    [IsProbabilityMeasure μ] {F g : Ω → ℝ} {C : ℝ} (F0 : ∀ x, 0 ≤ F x) (g0 : ∀ x, 0 ≤ g x)
    (iF : Integrable F μ) (mg : StronglyMeasurable[m] g) (ig : Integrable g μ) (C0 : 0 ≤ C)
    (ce : μ[F | m] ≤ᵐ[μ] fun _ => C) :
    ∫⁻ x, ENNReal.ofReal (F x * g x) ∂μ ≤ ENNReal.ofReal (C * ∫ x, g x ∂μ) := by
  set gn : ℕ → Ω → ℝ := fun n x => min (g x) n with hgn
  have mgn : ∀ n, StronglyMeasurable[m] (gn n) := fun n =>
    (mg.measurable.min measurable_const).stronglyMeasurable
  have gn0 : ∀ n x, 0 ≤ gn n x := fun n x => le_min (g0 x) (Nat.cast_nonneg n)
  have ign : ∀ n, Integrable (gn n) μ := fun n => by
    refine ig.mono' ((mgn n).mono hm).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (gn0 n x)]
    exact min_le_left _ _
  have ipr : ∀ n, Integrable (gn n * F) μ := fun n => by
    refine iF.bdd_mul (c := n) ((mgn n).mono hm).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (gn0 n x)]
    exact min_le_right _ _
  have bound : ∀ n : ℕ, ∫ x, gn n x * F x ∂μ ≤ C * ∫ x, g x ∂μ := fun n => by
    have h1 : μ[gn n * F | m] =ᵐ[μ] gn n * μ[F | m] :=
      condExp_mul_of_stronglyMeasurable_left (mgn n) (ipr n) iF
    have h2 : ∫ x, gn n x * F x ∂μ = ∫ x, gn n x * (μ[F | m]) x ∂μ := by
      rw [show (∫ x, gn n x * F x ∂μ) = ∫ x, (μ[gn n * F | m]) x ∂μ from (integral_condExp hm).symm]
      exact integral_congr_ae h1
    rw [h2, ← integral_const_mul]
    refine integral_mono_ae (integrable_condExp.congr h1) (ig.const_mul C) ?_
    filter_upwards [ce, condExp_nonneg (m := m) (μ := μ) (f := F) (.of_forall F0)] with x hx hx0
    rw [mul_comm C]
    exact mul_le_mul (min_le_left _ _) hx hx0 (g0 x)
  have mono : ∀ x, Monotone fun n : ℕ => ENNReal.ofReal (gn n x * F x) := fun x i j h =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_min le_rfl (Nat.cast_le.2 h)) (F0 x))
  have sup : ∀ x, ENNReal.ofReal (F x * g x) = ⨆ n : ℕ, ENNReal.ofReal (gn n x * F x) := fun x => by
    refine le_antisymm ?_ (iSup_le fun n => ?_)
    · obtain ⟨n, hn⟩ := exists_nat_ge (g x)
      refine le_trans (le_of_eq ?_) (le_iSup _ n)
      simp only [hgn]
      rw [min_eq_left hn, mul_comm]
    · rw [mul_comm (F x)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (F0 x))
  have me : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (gn n x * F x)) μ := fun n =>
    ((ipr n).aestronglyMeasurable.aemeasurable.ennreal_ofReal :)
  rw [lintegral_congr sup, lintegral_iSup' me (.of_forall mono)]
  refine iSup_le fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => gn n x * F x) (ipr n)
    (.of_forall fun x => mul_nonneg (gn0 n x) (F0 x))]
  exact ENNReal.ofReal_le_ofReal (bound n)

/-- **l. 17250–17270**: the target with a small input satisfies the hypotheses of the first stage -/
lemma stage_of_perturbed {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) :
    ∃ a C₁ κ₁ : ℝ, 0 < a ∧ 0 < κ₁ ∧ ∀ (t : ℝ) (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)))
      (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r → ∀ κ ≤ κ₁, ∀ m, IsProfile m κ →
      ∀ p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) →
        IsStageTarget B (1 - θ₀ * t ^ 30) a C₁ p' := by
  obtain ⟨-, Cp, κp, κp0, pert⟩ := perturbed_target (ι := ι) (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  obtain ⟨Cc, κc, κc0, curv⟩ := perturbed_curvature (ι := ι) (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  have gB : IsGaussian (lineGaussian B) := by
    rw [lineGaussian_eq_map]
    have : (fun s : ℝ => B * s) = ((B • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ → ℝ) := rfl
    rw [this]
    infer_instance
  obtain ⟨c, c0, ic⟩ := IsGaussian.exists_integrable_exp_sq (lineGaussian B)
  set a := min c (1 / 4) with ha
  have a0 : 0 < a := lt_min c0 (by norm_num)
  have ia : Integrable (fun x => Real.exp (a * x ^ 2)) (lineGaussian B) := by
    refine ic.mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, sq_abs]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg x))
  set I := ∫ x, Real.exp (a * x ^ 2) ∂lineGaussian B with hI
  set κ₁ := min κp (min κc (0.01 / (|Cc| + 1))) with hκ₁
  have κ10 : 0 < κ₁ := lt_min κp0 (lt_min κc0 (div_pos (by norm_num) (by positivity)))
  refine ⟨a, |Cp| * I, κ₁, a0, κ10, fun t p r hp κ hκ m hm p' dens => ?_⟩
  obtain ⟨pos, p'', dens'', m1, m2, cm, cc, cross, -, iex, ce⟩ :=
    pert t p r hp κ (hκ.trans (min_le_left _ _)) m hm
  have meq : p''.meas = p'.meas := by
    rw [dens'', dens]
  rw [meq] at m1 m2 cm cc cross iex ce
  have last : p'.meas.map lastPart = lineGaussian B := m2.trans hp.last_marginal
  have mlast : Measurable (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) := by
    unfold lastPart
    fun_prop
  have mm : MeasurableSpace.comap (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) inferInstance
      ≤ (inferInstance : MeasurableSpace (EuclideanSpace ℝ (ι ⊕ Unit))) := mlast.comap_le
  have toLine : ∀ f : ℝ → ℝ, Continuous f → ∫ z, f (lastPart z) ∂p'.meas = ∫ x, f x ∂lineGaussian B :=
    fun f cf => by
      rw [← last, integral_map mlast.aemeasurable cf.aestronglyMeasurable]
  have scale : ∀ f : ℝ → ℝ, Continuous f → ∫ x, f x ∂lineGaussian B = ∫ s, f (B * s) ∂gaussianReal 0 1 :=
    fun f cf => by
      rw [lineGaussian_eq_map, integral_map (by fun_prop) cf.aestronglyMeasurable]
  have id2 : MemLp (id : EuclideanSpace ℝ (ι ⊕ Unit) → EuclideanSpace ℝ (ι ⊕ Unit)) 2 p'.meas := p'.memLp_id
  have i1 : Integrable (id : EuclideanSpace ℝ (ι ⊕ Unit) → EuclideanSpace ℝ (ι ⊕ Unit)) p'.meas :=
    id2.integrable one_le_two
  have mfirst : Continuous (firstPart : EuclideanSpace ℝ (ι ⊕ Unit) → EuclideanSpace ℝ ι) := by
    unfold firstPart
    fun_prop
  have cl : Continuous (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) := by
    unfold lastPart
    fun_prop
  have nfirst : ∀ v : EuclideanSpace ℝ (ι ⊕ Unit), ‖firstPart v‖ ≤ ‖v‖ := fun v => by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_parts_sq v]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have nlast : ∀ v : EuclideanSpace ℝ (ι ⊕ Unit), ‖lastPart v‖ ≤ ‖v‖ := fun v => by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_parts_sq v, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have L2f : ∀ u : EuclideanSpace ℝ ι, MemLp (fun z => ⟪firstPart z, u⟫) 2 p'.meas := fun u => by
    have h : MemLp (firstPart : EuclideanSpace ℝ (ι ⊕ Unit) → EuclideanSpace ℝ ι) 2 p'.meas :=
      id2.of_le mfirst.aestronglyMeasurable (.of_forall nfirst)
    exact h.inner_const u
  have L2l : MemLp (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) 2 p'.meas :=
    id2.of_le cl.aestronglyMeasurable (.of_forall nlast)
  have meanf : ∀ u : EuclideanSpace ℝ ι, ∫ z, ⟪firstPart z, u⟫ ∂p'.meas = 0 := fun u => by
    have cmm : Continuous fun x : ℝ => ⟪m (x / B), u⟫ := by
      have : Continuous m := (continuousOn_univ.1 hm.analytic.continuousOn)
      exact (this.comp (continuous_id.div_const B)).inner continuous_const
    rw [← integral_condExp mm, integral_congr_ae (cm u), toLine _ cmm, scale _ cmm]
    have e : ∀ s : ℝ, ⟪m (B * s / B), u⟫ = ⟪u, m s⟫ := fun s => by
      rw [mul_div_cancel_left₀ _ hB.ne', real_inner_comm]
    simp only [e]
    have im : Integrable m (gaussianReal 0 1) := by
      have cm' : Continuous m := (continuousOn_univ.1 hm.analytic.continuousOn)
      refine (integrable_const κ).mono' cm'.aestronglyMeasurable (.of_forall fun x => ?_)
      have h := hm.bound 0 (Nat.zero_le _) x
      rwa [norm_iteratedFDeriv_zero] at h
    rw [integral_inner im, hm.centered, inner_zero_right]
  have meanl : ∫ z, lastPart z ∂p'.meas = 0 := by
    rw [toLine (fun x => x) continuous_id, scale (fun x => x) continuous_id, integral_const_mul,
      integral_id_gaussianReal, mul_zero]
  have sql : ∫ z, lastPart z ^ 2 ∂p'.meas = B ^ 2 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id' integral_id_gaussianReal, NNReal.coe_one] at h
    rw [toLine (fun x => x ^ 2) (continuous_pow 2), scale (fun x => x ^ 2) (continuous_pow 2)]
    simp only [mul_pow]
    rw [integral_const_mul, h, mul_one]
  have inr : ∀ z w : EuclideanSpace ℝ (ι ⊕ Unit), ⟪z, w⟫ = ⟪firstPart z, firstPart w⟫ + lastPart z * lastPart w :=
    fun z w => inner_parts z w
  have cen : ∫ y, y ∂p'.meas = 0 := by
    refine ext_inner_left ℝ fun v => ?_
    have iv : Integrable (fun y : EuclideanSpace ℝ (ι ⊕ Unit) => y) p'.meas := i1
    rw [inner_zero_right, ← integral_inner iv]
    have e : ∀ y : EuclideanSpace ℝ (ι ⊕ Unit), ⟪v, y⟫ = ⟪firstPart y, firstPart v⟫ + lastPart v * lastPart y :=
      fun y => by rw [inr, real_inner_comm (firstPart y)]
    simp only [e]
    rw [integral_add ((L2f _).integrable one_le_two) ((L2l.integrable one_le_two).const_mul _), meanf,
      integral_const_mul, meanl, mul_zero, add_zero]
  have cov : ∀ u w, covarianceBilin p'.meas u w
      = (1 - θ₀ * t ^ 30) * ⟪firstPart u, firstPart w⟫ + B ^ 2 * (lastPart u * lastPart w) := by
    intro u w
    rw [covarianceBilin_apply id2]
    simp only [id_eq]
    rw [cen]
    simp only [sub_zero]
    have e : ∀ y : EuclideanSpace ℝ (ι ⊕ Unit), ⟪u, y⟫ * ⟪w, y⟫
        = ⟪firstPart y, firstPart u⟫ * ⟪firstPart y, firstPart w⟫
          + lastPart u * (⟪firstPart y, firstPart w⟫ * lastPart y)
          + lastPart w * (⟪firstPart y, firstPart u⟫ * lastPart y)
          + (lastPart u * lastPart w) * lastPart y ^ 2 := fun y => by
      rw [inr u, inr w, real_inner_comm (firstPart u), real_inner_comm (firstPart w)]
      ring
    simp only [e]
    have j1 : Integrable (fun y => ⟪firstPart y, firstPart u⟫ * ⟪firstPart y, firstPart w⟫) p'.meas :=
      (L2f _).integrable_mul (L2f _)
    have j2 : Integrable (fun y => lastPart u * (⟪firstPart y, firstPart w⟫ * lastPart y)) p'.meas :=
      ((L2f _).integrable_mul L2l).const_mul _
    have j3 : Integrable (fun y => lastPart w * (⟪firstPart y, firstPart u⟫ * lastPart y)) p'.meas :=
      ((L2f _).integrable_mul L2l).const_mul _
    have j4 : Integrable (fun y => (lastPart u * lastPart w) * lastPart y ^ 2) p'.meas :=
      L2l.integrable_sq.const_mul _
    have j12 : Integrable (fun y => ⟪firstPart y, firstPart u⟫ * ⟪firstPart y, firstPart w⟫
        + lastPart u * (⟪firstPart y, firstPart w⟫ * lastPart y)) p'.meas := j1.add j2
    have j123 : Integrable (fun y => ⟪firstPart y, firstPart u⟫ * ⟪firstPart y, firstPart w⟫
        + lastPart u * (⟪firstPart y, firstPart w⟫ * lastPart y)
        + lastPart w * (⟪firstPart y, firstPart u⟫ * lastPart y)) p'.meas := j12.add j3
    have first : ∫ y, ⟪firstPart y, firstPart u⟫ * ⟪firstPart y, firstPart w⟫ ∂p'.meas
        = (1 - θ₀ * t ^ 30) * ⟪firstPart u, firstPart w⟫ := by
      rw [← integral_condExp mm, integral_congr_ae (cc _ _), integral_const, probReal_univ, one_smul]
    rw [integral_add j123 j4, integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_const_mul, first, cross, cross, sql, mul_zero, mul_zero, add_zero, add_zero, mul_comm (B ^ 2)]
  have curvature : IsStronglyLogConcave 0.91 p' := by
    obtain ⟨an, hess⟩ := curv t p r hp κ (hκ.trans ((min_le_right _ _).trans (min_le_left _ _))) m hm
    have κ0 : 0 ≤ κ := (norm_nonneg _).trans (hm.bound 0 (Nat.zero_le _) 0)
    set f := fun z => pertRatio B r m z * splitDensity B z with hf
    have sdp : ∀ z : EuclideanSpace ℝ (ι ⊕ Unit), 0 < splitDensity B z := fun z =>
      mul_pos (gaussDensity_pos _) (gaussianPDFReal_pos 0 _ _ (var_ne' hB))
    have fp : ∀ z, 0 < f z := fun z => mul_pos (pos z) (sdp z)
    have cf : ContDiff ℝ 2 f := by
      have cr : ContDiff ℝ 2 (pertRatio B r m) := by
        rw [contDiff_iff_contDiffAt]
        exact fun x => (an x (mem_univ _)).contDiffAt
      exact cr.mul (contDiff_splitDensity B)
    refine ⟨fun z => -Real.log (f z), (cf.log fun z => (fp z).ne').neg, fun z v => ?_, ?_⟩
    · have h := hess z v
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h
      have k1 : κ ≤ 0.01 / (|Cc| + 1) := hκ.trans ((min_le_right _ _).trans (min_le_right _ _))
      have k2 : Cc * κ ≤ 0.01 := by
        refine (mul_le_mul_of_nonneg_right (show Cc ≤ |Cc| + 1 from (le_abs_self _).trans (by linarith)) κ0).trans ?_
        rw [le_div_iff₀ (by positivity)] at k1
        rwa [mul_comm]
      norm_num at k2 ⊢ <;> linarith
    · have e : (fun z => Real.exp (- -Real.log (f z))) = f := funext fun z => by
        rw [neg_neg, Real.exp_log (fp z)]
      have d : p'.meas = volume.withDensity fun z => ENNReal.ofReal (f z) := dens
      have total : ∫ z, f z = 1 := by
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => (fp z).le) cf.continuous.aestronglyMeasurable]
        have h : (volume.withDensity fun z => ENNReal.ofReal (f z)) univ = 1 := by
          rw [← d]
          exact measure_univ
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
        rw [h, ENNReal.toReal_one]
      change p'.meas = volume.tilted fun z => - -Real.log (f z)
      rw [d, Measure.tilted]
      refine congrArg _ (funext fun z => ?_)
      have e1 : ∀ x, Real.exp (- -Real.log (f x)) = f x := fun x => congrFun e x
      simp only [e1, total, div_one]
  have moment : GaussianMomentLE a (|Cp| * I) p'.meas := by
    unfold GaussianMomentLE
    set F := fun z : EuclideanSpace ℝ (ι ⊕ Unit) => Real.exp (‖firstPart z‖ ^ 2 / 4) with hF
    set g := fun z : EuclideanSpace ℝ (ι ⊕ Unit) => Real.exp (a * lastPart z ^ 2) with hg
    have mg : StronglyMeasurable[MeasurableSpace.comap (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) inferInstance] g := by
      have h : Measurable fun x : ℝ => Real.exp (a * x ^ 2) := by fun_prop
      exact (h.comp (comap_measurable lastPart)).stronglyMeasurable
    have ig : Integrable g p'.meas := by
      have h := ia
      rw [← last] at h
      exact (integrable_map_measure h.aestronglyMeasurable mlast.aemeasurable).1 h
    have eg : ∫ z, g z ∂p'.meas = I := toLine (fun x => Real.exp (a * x ^ 2)) (by fun_prop)
    have h := lintegral_mul_le_of_condExp mm (μ := p'.meas) (F := F) (g := g) (C := |Cp|)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) iex mg ig (abs_nonneg _)
      (ce.mono fun x hx => hx.trans (le_abs_self _))
    rw [eg] at h
    refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_) h
    simp only [hF, hg]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [norm_parts_sq y, mul_add]
    refine add_le_add ?_ le_rfl
    have : a ≤ 1 / 4 := min_le_right _ _
    have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖firstPart y‖)
    linear_combination this
  exact ⟨moment, cen, cov, curvature⟩

end SGF.StartText
