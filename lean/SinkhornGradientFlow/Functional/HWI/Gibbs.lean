module
public import SinkhornGradientFlow.Functional.HWI.LogSobolev
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# The HWI inequality relative to a strongly convex potential

The inequality used at l. 9643 of the manuscript. The first law has a positive `C¹` density `h`
relative to the Gibbs law `γ`, a finite second moment and a finite relative Fisher information; the
second law has a finite second moment and a finite relative entropy. The proof approximates `√h`
in the Sobolev space of `γ` by compactly supported functions and passes to the limit in the
inequality for bounded log densities.
-/

public section

open MeasureTheory InformationTheory Set TauCeti Filter Topology SGF.Port
open scoped ENNReal Gradient BoundedContinuousFunction

namespace SGF

section Convergence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {γ : Measure E} [IsProbabilityMeasure γ]
  {φ : ℕ → E → ℝ} {h : E → ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E] [BorelSpace E] in
/-- Integrals under the tilted laws converge, for tests integrable against `h + 1`. -/
theorem tendsto_integral_tilted (hφ : ∀ n, Measurable (φ n)) (hh : Measurable h)
    (hpos : ∀ x, 0 ≤ h x) (hint : ∫ x, h x ∂γ = 1)
    (hle : ∀ n x, Real.exp (φ n x) ≤ h x + 1)
    (hlim : ∀ x, Tendsto (fun n => Real.exp (φ n x)) atTop (𝓝 (h x))) {F : E → ℝ}
    (hF : Measurable F) (hFi : Integrable (fun x => F x * (h x + 1)) γ) :
    Tendsto (fun n => ∫ x, F x ∂γ.tilted (φ n)) atTop
      (𝓝 (∫ x, F x ∂γ.withDensity fun x => ENNReal.ofReal (h x))) := by
  have hhi : Integrable h γ := .of_integral_ne_zero (by simp [hint])
  have key {G : E → ℝ} (hG : Measurable G) (hGi : Integrable (fun x => G x * (h x + 1)) γ) :
      Tendsto (fun n => ∫ x, Real.exp (φ n x) * G x ∂γ) atTop (𝓝 (∫ x, h x * G x ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖G x * (h x + 1)‖)
      (fun n => ((hφ n).exp.mul hG).aestronglyMeasurable) hGi.norm
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => (hlim x).mul_const _)
    rw [norm_mul, norm_mul, mul_comm, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (add_nonneg (hpos x) zero_le_one)]
    exact mul_le_mul_of_nonneg_left (hle n x) (norm_nonneg _)
  have hZ := key (G := fun _ => 1) measurable_const
    (by simpa using hhi.add (integrable_const 1))
  simp only [mul_one, hint] at hZ
  have := (key hF hFi).div hZ one_ne_zero
  rw [div_one] at this
  rw [integral_withDensity_eq_integral_toReal_smul hh.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hpos _), smul_eq_mul]
  refine this.congr fun n => ?_
  rw [Pi.div_apply, integral_tilted, ← integral_div]
  exact integral_congr_ae (.of_forall fun x => by simp only [smul_eq_mul]; ring)

/-- Convergence in `W₂` of the tilted laws. -/
theorem tendsto_wassersteinEDist_tilted (hφ : ∀ n, Measurable (φ n)) (hh : Measurable h)
    (hpos : ∀ x, 0 ≤ h x) (hint : ∫ x, h x ∂γ = 1)
    (hle : ∀ n x, Real.exp (φ n x) ≤ h x + 1)
    (hlim : ∀ x, Tendsto (fun n => Real.exp (φ n x)) atTop (𝓝 (h x)))
    (h₂ : Integrable (fun x => ‖x‖ ^ 2 * (h x + 1)) γ) :
    Tendsto (fun n => wassersteinEDist 2 (γ.tilted (φ n))
      (γ.withDensity fun x => ENNReal.ofReal (h x))) atTop (𝓝 0) := by
  have hhi : Integrable h γ := .of_integral_ne_zero (by simp [hint])
  have hexp (n) : Integrable (fun x => Real.exp (φ n x)) γ :=
    (hhi.add (integrable_const 1)).mono' (hφ n).exp.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle n x)
  have hp (n) : IsProbabilityMeasure (γ.tilted (φ n)) := isProbabilityMeasure_tilted (hexp n)
  have hp' : IsProbabilityMeasure (γ.withDensity fun x => ENNReal.ofReal (h x)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hhi (.of_forall hpos), hint, ENNReal.ofReal_one]
  have hmom (n) : Integrable (fun x : E => ‖x‖ ^ 2) (γ.tilted (φ n)) := by
    refine (integrable_tilted_iff (hexp n) _).2 (h₂.mono'
      ((hφ n).exp.smul (by fun_prop)).aestronglyMeasurable (.of_forall fun x => ?_))
    rw [smul_eq_mul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (hle n x) (by positivity)
  have hmom' : Integrable (fun x : E => ‖x‖ ^ 2)
      (γ.withDensity fun x => ENNReal.ofReal (h x)) := by
    rw [integrable_withDensity_iff_integrable_smul' hh.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine h₂.mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [ENNReal.toReal_ofReal (hpos x), smul_eq_mul, Real.norm_of_nonneg
      (mul_nonneg (hpos x) (by positivity)), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hed (ρ : Measure E) (hρ : Integrable (fun x : E => ‖x‖ ^ 2) ρ) :
      ∫⁻ y, edist (0 : E) y ^ (2 : ℝ≥0∞).toReal ∂ρ = ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂ρ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hρ (.of_forall fun _ => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, edist_zero_left, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
    rfl
  refine tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral
    (μs := fun n => (⟨γ.tilted (φ n), hp n⟩ : ProbabilityMeasure E))
    (μ := (⟨γ.withDensity fun x => ENNReal.ofReal (h x), hp'⟩ : ProbabilityMeasure E)) two_ne_zero ENNReal.ofNat_ne_top
    ?_ 0 ?_ ?_
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
    refine tendsto_integral_tilted hφ hh hpos hint hle hlim F.continuous.measurable ?_
    exact (hhi.add (integrable_const 1)).bdd_mul F.continuous.aestronglyMeasurable
      (.of_forall F.norm_coe_le_norm)
  · simp only [ProbabilityMeasure.coe_mk]
    rw [hed _ hmom']; exact ENNReal.ofReal_ne_top
  · simp only [ProbabilityMeasure.coe_mk]
    rw [hed _ hmom']
    simp_rw [hed _ (hmom _)]
    exact ENNReal.tendsto_ofReal
      (tendsto_integral_tilted hφ hh hpos hint hle hlim (by fun_prop) h₂)

end Convergence

/-- `|x log x|` is dominated along the approximation. -/
theorem abs_mul_log_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y + 1) (hy : 0 < y) :
    |x * Real.log x| ≤ 2 * y + 1 + |y * Real.log y| := by
  rcases le_total x 1 with h1 | h1
  · have h2 : |x * Real.log x| ≤ 1 := by
      rw [abs_mul, abs_of_pos hx, abs_of_nonpos (Real.log_nonpos hx.le h1)]
      have := Real.one_sub_inv_le_log_of_pos hx
      have h3 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
      nlinarith
    linarith [abs_nonneg (y * Real.log y)]
  · have hl := Real.log_nonneg h1
    rw [abs_of_nonneg (mul_nonneg hx.le hl)]
    have h2 : x * Real.log x ≤ (y + 1) * Real.log (y + 1) :=
      mul_le_mul hxy (Real.log_le_log hx hxy) hl (by linarith)
    -- `(y + 1) log (y + 1) ≤ y log y + 1 + log (y + 1) ≤ y log y + 1 + y`
    have h3 : Real.log (y + 1) ≤ Real.log y + y⁻¹ := by
      have : Real.log ((y + 1) / y) ≤ (y + 1) / y - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hy.ne'] at this
      have h4 : (y + 1) / y - 1 = y⁻¹ := by field_simp; ring
      linarith
    have h4 : Real.log (y + 1) ≤ y := by
      have := Real.log_le_sub_one_of_pos (show 0 < y + 1 by positivity); linarith
    have h5 := mul_le_mul_of_nonneg_left h3 hy.le
    rw [mul_add, mul_inv_cancel₀ hy.ne'] at h5
    linarith [le_abs_self (y * Real.log y)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {V : E → ℝ} {κ : ℝ}

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The relative Fisher information in terms of the square root of the density. -/
theorem norm_sq_gradient_log_mul {h : E → ℝ} (hh : ContDiff ℝ 1 h) (hpos : ∀ x, 0 < h x) (x : E) :
    ‖∇ (fun y => Real.log (h y)) x‖ ^ 2 * h x = 4 * ‖fderiv ℝ (fun y => √(h y)) x‖ ^ 2 := by
  have h1 := (hh.differentiable one_ne_zero x).hasFDerivAt
  rw [norm_gradient_eq_norm_fderiv, (h1.log (hpos x).ne').fderiv, (h1.sqrt (hpos x).ne').fderiv,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    div_pow, mul_pow, Real.sq_sqrt (hpos x).le]
  have := (hpos x).ne'
  field_simp
  ring

/-- **The HWI inequality** relative to the Gibbs law `γ` of a `κ`-strongly convex potential,
`κ > 0`. The first law has a positive `C¹` density `h` relative to `γ`. Its relative entropy is
finite because its Fisher information is. -/
theorem hwi_gibbsMeasure (hV : StrongConvexOn univ κ V) (hκ : 0 < κ) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) (hpos : ∀ x, 0 < h x) (hint : ∫ x, h x ∂gibbsMeasure V = 1)
    (h₂ : HasFiniteMoment 2 ((gibbsMeasure V).withDensity fun x => ENNReal.ofReal (h x)))
    (hJ : Integrable (fun x => ‖∇ (fun y => Real.log (h y)) x‖ ^ 2)
      ((gibbsMeasure V).withDensity fun x => ENNReal.ofReal (h x)))
    {ν : Measure E} [IsProbabilityMeasure ν] (hν : HasFiniteMoment 2 ν)
    (hl : klDiv ν (gibbsMeasure V) ≠ ∞) :
    klDiv ((gibbsMeasure V).withDensity fun x => ENNReal.ofReal (h x)) (gibbsMeasure V) ≠ ∞ ∧
    (klDiv ((gibbsMeasure V).withDensity fun x => ENNReal.ofReal (h x)) (gibbsMeasure V)).toReal -
        (klDiv ν (gibbsMeasure V)).toReal ≤
      (wassersteinEDist 2 ((gibbsMeasure V).withDensity fun x => ENNReal.ofReal (h x)) ν).toReal *
          √(∫ x, ‖∇ (fun y => Real.log (h y)) x‖ ^ 2
            ∂(gibbsMeasure V).withDensity fun x => ENNReal.ofReal (h x)) -
        κ / 2 * (wassersteinEDist 2
          ((gibbsMeasure V).withDensity fun x => ENNReal.ofReal (h x)) ν).toReal ^ 2 := by
  have := StrongConvexOn.isProbabilityMeasure_gibbsMeasure hV hκ
  have hγ₂ := hasFiniteMoment_two_gibbsMeasure hV hκ
  have hlsi := klDiv_withDensity_gibbsMeasure_le hV hκ hh hpos hint
  set γ := gibbsMeasure V with hγ
  set μ := γ.withDensity fun x => ENNReal.ofReal (h x) with hμdef
  have hk : klDiv μ γ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hlsi
    rw [← ofReal_integral_eq_lintegral_ofReal hJ (.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_ne_top
  refine ⟨hk, ?_⟩
  have hhm : Measurable h := hh.continuous.measurable
  have hhi : Integrable h γ := .of_integral_ne_zero (by simp [hint])
  have hsmul (F : E → ℝ) : Integrable F μ ↔ Integrable (fun x => h x * F x) γ := by
    rw [hμdef, integrable_withDensity_iff_integrable_smul' hhm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hpos _).le, smul_eq_mul]
  have hsint (F : E → ℝ) : ∫ x, F x ∂μ = ∫ x, h x * F x ∂γ := by
    rw [hμdef, integral_withDensity_eq_integral_toReal_smul hhm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hpos _).le, smul_eq_mul]
  -- `μ` is the tilt of `γ` by `log h`
  have hexpl (x : E) : Real.exp (Real.log (h x)) = h x := Real.exp_log (hpos x)
  have hμt : μ = γ.tilted fun x => Real.log (h x) := by
    simp only [Measure.tilted, hexpl, hint, div_one, hμdef]
  have hel : Integrable (fun x => Real.exp (Real.log (h x))) γ := by simpa only [hexpl] using hhi
  have hac := (klDiv_ne_top_iff.1 hk).1
  have : IsProbabilityMeasure μ := hμt ▸ isProbabilityMeasure_tilted hel
  have hlogi : Integrable (fun x => Real.log (h x)) μ := by
    have h1 := (klDiv_ne_top_iff.1 hk).2
    refine h1.congr ?_
    have h2 : llr (γ.tilted fun x => Real.log (h x)) γ =ᵐ[γ] _ := log_rnDeriv_tilted_left_self hel
    rw [← hμt] at h2
    simp only [hexpl, hint, Real.log_one, sub_zero] at h2
    exact hac.ae_eq h2
  have hent : (klDiv μ γ).toReal = ∫ x, h x * Real.log (h x) ∂γ := by
    rw [← hsint, hμt, toReal_klDiv_tilted_self hel (hμt ▸ hlogi)]
    simp only [hexpl, hint, Real.log_one, sub_zero]
  -- approximation of `√h`
  set s : E → ℝ := fun x => √(h x) with hs
  have hsC : ContDiff ℝ 1 s := hh.sqrt fun x => (hpos x).ne'
  have hsq (x : E) : s x ^ 2 = h x := Real.sq_sqrt (hpos x).le
  have hsL : MemLp s 2 γ := (memLp_two_iff_integrable_sq hsC.continuous.aestronglyMeasurable).2
    (by simpa only [hsq] using hhi)
  have hDi : Integrable (fun x => ‖fderiv ℝ s x‖ ^ 2) γ := by
    refine (((hsmul _).1 hJ).const_mul 4⁻¹).congr (.of_forall fun x => ?_)
    have := norm_sq_gradient_log_mul hh hpos x
    simp only [hs]
    linarith
  have hDs : MemLp (fderiv ℝ s) 2 γ := (memLp_two_iff_integrable_sq_norm
    (hsC.continuous_fderiv one_ne_zero).aestronglyMeasurable).2 hDi
  have hJs : ∫ x, ‖∇ (fun y => Real.log (h y)) x‖ ^ 2 ∂μ = 4 * ∫ x, ‖fderiv ℝ s x‖ ^ 2 ∂γ := by
    rw [hsint, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by
      simp only; rw [mul_comm]; exact norm_sq_gradient_log_mul hh hpos x)
  have hmem := memLp_iteratedFDeriv_le_one (𝕜 := ℝ) hsL hDs
  obtain ⟨g, hg, hgle, hgL, hglim, hgpt⟩ :=
    exists_contDiff_hasCompactSupport_approximation_norm_le (μ := γ)
      ENNReal.ofNat_ne_top hsC 1 le_rfl hmem
  have hnum := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem 1 le_rfl)
    (fun n => hgL n 1 le_rfl) (hglim 1 le_rfl)
  simp only [norm_iteratedFDeriv_one] at hnum
  -- the bounded log densities
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδdef
  have hδ (n) : 0 < δ n := Nat.one_div_pos_of_nat
  have hδ1 (n) : δ n ≤ 1 := by
    rw [hδdef]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set φ : ℕ → E → ℝ := fun n x => Real.log (g n x ^ 2 + δ n) with hφdef
  have hexp (n) (x : E) : Real.exp (φ n x) = g n x ^ 2 + δ n :=
    Real.exp_log (add_pos_of_nonneg_of_pos (sq_nonneg _) (hδ n))
  have hφC (n) : ContDiff ℝ 1 (φ n) := contDiff_log_sq_add (hg n).1 (hδ n)
  have hφm (n) : Measurable (φ n) := (hφC n).continuous.measurable
  have hle (n) (x : E) : Real.exp (φ n x) ≤ h x + 1 := by
    rw [hexp, ← hsq x]
    have := sq_le_sq.2 (by simpa using hgle n x : |g n x| ≤ |s x|)
    linarith [hδ1 n]
  have hptl (x : E) : Tendsto (fun n => Real.exp (φ n x)) atTop (𝓝 (h x)) := by
    simp_rw [hexp, ← hsq x]
    simpa using ((hgpt x).pow 2).add hδlim
  have hei (n) : Integrable (fun x => Real.exp (φ n x)) γ :=
    (hhi.add (integrable_const 1)).mono' (hφm n).exp.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle n x)
  have hZpos (n) : 0 < ∫ x, Real.exp (φ n x) ∂γ := integral_exp_pos (hei n)
  have hZ : Tendsto (fun n => ∫ x, Real.exp (φ n x) ∂γ) atTop (𝓝 1) := by
    rw [← hint]
    exact tendsto_integral_of_dominated_convergence (fun x => h x + 1)
      (fun n => (hφm n).exp.aestronglyMeasurable) (hhi.add (integrable_const 1))
      (fun n => .of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle n x) (.of_forall hptl)
  have hpr (n) := isProbabilityMeasure_tilted (hei n)
  -- convergence of the entropies
  have hE1 : Tendsto (fun n => ∫ x, Real.exp (φ n x) * φ n x ∂γ) atTop
      (𝓝 (∫ x, h x * Real.log (h x) ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => 2 * h x + 1 + |h x * Real.log (h x)|)
      (fun n => ((hφm n).exp.mul (hφm n)).aestronglyMeasurable)
      (((hhi.const_mul 2).add (integrable_const 1)).add ((hsmul _).1 hlogi).abs)
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · have := abs_mul_log_le (Real.exp_pos (φ n x)) (hle n x) (hpos x)
      rwa [Real.log_exp] at this
    · have := ((Real.continuous_mul_log.tendsto (h x)).comp (hptl x))
      simpa only [Function.comp_def, Real.log_exp] using this
  have hent_n (n) : (klDiv (γ.tilted (φ n)) γ).toReal =
      (∫ x, Real.exp (φ n x) * φ n x ∂γ) / (∫ x, Real.exp (φ n x) ∂γ) -
        Real.log (∫ x, Real.exp (φ n x) ∂γ) := by
    obtain ⟨B, C, hB, -⟩ := exists_bounds_log_sq_add (hg n).1 (hg n).2 (hδ n)
    rw [toReal_klDiv_tilted_self (hei n)
      (.of_bound (hφm n).aestronglyMeasurable B (.of_forall hB)), integral_tilted, ← integral_div]
    congr 1
    exact integral_congr_ae (.of_forall fun x => by simp only [smul_eq_mul]; ring)
  have hKL : Tendsto (fun n => (klDiv (γ.tilted (φ n)) γ).toReal) atTop
      (𝓝 (klDiv μ γ).toReal) := by
    simp_rw [hent_n, hent]
    simpa using (hE1.div hZ one_ne_zero).sub (hZ.log one_ne_zero)
  -- convergence of the distances
  have hγsq : Integrable (fun x : E => ‖x‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 (hasFiniteMoment_iff_memLp_id.1 hγ₂)
  have hμsq : Integrable (fun x : E => ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 (hasFiniteMoment_iff_memLp_id.1 h₂)
  have hw : Integrable (fun x => ‖x‖ ^ 2 * (h x + 1)) γ := by
    refine (((hsmul _).1 hμsq).add hγsq).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have hW0 := tendsto_wassersteinEDist_tilted hφm hhm (fun x => (hpos x).le) hint hle hptl hw
  have hW : Tendsto (fun n => (wassersteinEDist 2 (γ.tilted (φ n)) ν).toReal) atTop
      (𝓝 (wassersteinEDist 2 μ ν).toReal) := by
    have hP (n) : HasFiniteMoment 2 (γ.tilted (φ n)) := by
      refine hasFiniteMoment_iff_memLp_id.2 ((memLp_two_iff_integrable_sq_norm
        aestronglyMeasurable_id).2 ((integrable_tilted_iff (hei n) _).2 (hw.mono'
        ((hφm n).exp.smul (by fun_prop)).aestronglyMeasurable (.of_forall fun x => ?_))))
      rw [smul_eq_mul, Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left (hle n x) (by positivity)
    let M : ℕ → WassersteinSpace 2 E := fun n => .mk ⟨γ.tilted (φ n), hpr n⟩ (hP n)
    let M' : WassersteinSpace 2 E := .mk ⟨μ, inferInstance⟩ h₂
    let N : WassersteinSpace 2 E := .mk ⟨ν, inferInstance⟩ hν
    have cM (n) : ((M n : ProbabilityMeasure E) : Measure E) = γ.tilted (φ n) :=
      congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
    have cM' : ((M' : ProbabilityMeasure E) : Measure E) = μ :=
      congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
    have cN : ((N : ProbabilityMeasure E) : Measure E) = ν :=
      congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
    have hM : Tendsto M atTop (𝓝 M') := by
      rw [tendsto_iff_edist_tendsto_0]
      exact hW0.congr fun n => by rw [WassersteinSpace.edist_def, cM, cM']
    have := hM.dist (tendsto_const_nhds (x := N))
    rw [WassersteinSpace.dist_def, cM', cN] at this
    exact this.congr fun n => by rw [WassersteinSpace.dist_def, cM, cN]
  -- convergence of the Fisher informations
  have hJn (n) : ∫ x, ‖∇ (φ n) x‖ ^ 2 ∂γ.tilted (φ n) ≤
      4 * (∫ x, ‖fderiv ℝ (g n) x‖ ^ 2 ∂γ) / ∫ x, Real.exp (φ n x) ∂γ := by
    rw [integral_tilted, ← integral_const_mul, ← integral_div]
    have hi : Integrable (fun x => 4 * ‖fderiv ℝ (g n) x‖ ^ 2) γ :=
      ((((hg n).1.continuous_fderiv one_ne_zero).norm.memLp_of_hasCompactSupport
        ((hg n).2.fderiv ℝ).norm).integrable_sq).const_mul 4
    refine integral_mono_of_nonneg
      (.of_forall fun x => smul_nonneg (div_nonneg (Real.exp_pos _).le (hZpos n).le) (by positivity))
      (hi.div_const _) (.of_forall fun x => ?_)
    have := norm_sq_gradient_log_sq_add_mul_le (hg n).1 (hδ n) x
    rw [norm_gradient_eq_norm_fderiv (g n), ← hexp] at this
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, mul_comm (Real.exp _)]
    exact div_le_div_of_nonneg_right this (hZpos n).le
  have hR : Tendsto (fun n => 4 * (∫ x, ‖fderiv ℝ (g n) x‖ ^ 2 ∂γ) / ∫ x, Real.exp (φ n x) ∂γ) atTop
      (𝓝 (∫ x, ‖∇ (fun y => Real.log (h y)) x‖ ^ 2 ∂μ)) := by
    have := (hnum.const_mul 4).div hZ one_ne_zero
    rw [div_one] at this
    rw [hJs]; exact this
  refine le_of_tendsto_of_tendsto (hKL.sub_const _)
    ((hW.mul hR.sqrt).sub ((hW.pow 2).const_mul (κ / 2))) (.of_forall fun n => ?_)
  obtain ⟨B, C, hB, hC⟩ := exists_bounds_log_sq_add (hg n).1 (hg n).2 (hδ n)
  have := hwi_tilted_of_bounded hV hγ₂ (hφC n) hB hC hν hl
  refine this.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hJn n)) ENNReal.toReal_nonneg) _)

end SGF
