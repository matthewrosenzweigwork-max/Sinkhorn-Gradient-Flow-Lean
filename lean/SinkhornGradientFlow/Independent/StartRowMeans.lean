module

public import SinkhornGradientFlow.Independent.StartTextDefs
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-! # Proof of Lemma C.10: comparison of row means by the entropy (lines 17097 to 17109) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

/-- **l. 17097–17109**: rows of a plan against rows of a reference measure with Gaussian centred exponential moments -/
theorem row_means {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {π ρ : Measure (ℝ × V)} [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] {C : ℝ} (hC : 0 < C)
    (hπ : π ≪ ρ) (hfin : InformationTheory.klDiv π ρ ≠ ⊤) (hrow : ∀ᵐ u ∂ρ.fst, ∀ e : V, ‖e‖ = 1 → ∀ a : ℝ,
      Integrable (fun z => Real.exp (a * ⟪e, z - ∫ z', z' ∂ρ.condKernel u⟫)) (ρ.condKernel u) ∧
      ∫ z, Real.exp (a * ⟪e, z - ∫ z', z' ∂ρ.condKernel u⟫) ∂ρ.condKernel u ≤ Real.exp (C * a ^ 2)) :
    ∫⁻ u, ENNReal.ofReal (‖∫ z, z ∂π.condKernel u - ∫ z, z ∂ρ.condKernel u‖ ^ 2) ∂π.fst +
        ENNReal.ofReal (4 * C) * InformationTheory.klDiv π.fst ρ.fst ≤
      ENNReal.ofReal (4 * C) * InformationTheory.klDiv π ρ := by
  have hf : π.fst ≪ ρ.fst := hπ.map measurable_fst
  have h4 : ENNReal.ofReal (4 * C) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have row : ∀ᵐ u ∂π.fst, ENNReal.ofReal (‖∫ z, z ∂π.condKernel u - ∫ z, z ∂ρ.condKernel u‖ ^ 2)
      ≤ ENNReal.ofReal (4 * C) * klDiv (π.condKernel u) (ρ.condKernel u) := by
    filter_upwards [hf.ae_le hrow] with u hu
    by_cases top : klDiv (π.condKernel u) (ρ.condKernel u) = ⊤
    · rw [top, ENNReal.mul_top h4]
      exact le_top
    set μ := π.condKernel u with hμ
    set ν := ρ.condKernel u with hν
    set c : V := ∫ z, z ∂ν with hc
    set b := stdOrthonormalBasis ℝ V
    have coord : ∀ i, Integrable (fun z => |⟪b i, z - c⟫|) μ := by
      intro i
      refine integrable_of_integrable_exp_of_klDiv_ne_top (μ := ν) (ν := μ) (.of_forall fun _ => abs_nonneg _) ?_ top
      have p := (hu (b i) (b.norm_eq_one i) 1).1
      have n := (hu (b i) (b.norm_eq_one i) (-1)).1
      have m : Measurable fun z : V => Real.exp |⟪b i, z - c⟫| :=
        (show Continuous fun z : V => Real.exp |⟪b i, z - c⟫| from by fun_prop).measurable
      refine (p.add n).mono' m.aestronglyMeasurable (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      change Real.exp |⟪b i, z - c⟫| ≤ Real.exp (1 * ⟪b i, z - c⟫) + Real.exp (-1 * ⟪b i, z - c⟫)
      rw [one_mul, neg_one_mul]
      exact Real.exp_abs_le _
    have id_int : Integrable (fun z : V => z) μ := by
      have s : Integrable (fun z => ‖c‖ + ∑ i, |⟪b i, z - c⟫|) μ :=
        (integrable_const _).add (integrable_finsetSum _ fun i _ => coord i)
      refine s.mono' measurable_id.aestronglyMeasurable (.of_forall fun z => ?_)
      have t : ‖z - c‖ ≤ ∑ i, |⟪b i, z - c⟫| := by
        conv_lhs => rw [← b.sum_repr' (z - c)]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs]
      have a := norm_le_norm_add_norm_sub' z c
      linarith
    set Δ : V := ∫ z, z ∂μ - c with hΔ
    by_cases h0 : Δ = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact zero_le
    have n0 : ‖Δ‖ ≠ 0 := norm_ne_zero_iff.2 h0
    set e : V := ‖Δ‖⁻¹ • Δ with he
    have e1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    set a : ℝ := ‖Δ‖ / (2 * C) with ha
    obtain ⟨ie, le⟩ := hu e e1 a
    have idc : Integrable (fun z : V => z - c) μ := id_int.sub (integrable_const c)
    have iF : Integrable (fun z => a * ⟪e, z - c⟫) μ := (idc.const_inner e).const_mul a
    have dv := ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ) (ν := ν) (f := fun z => a * ⟪e, z - c⟫) iF ie
    have m1 : ∫ z, a * ⟪e, z - c⟫ ∂μ = a * ‖Δ‖ := by
      rw [integral_const_mul, integral_inner idc, integral_sub id_int (integrable_const c), integral_const,
        probReal_univ, one_smul, ← hΔ, he, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ n0]
    have l1 : Real.log (∫ z, Real.exp (a * ⟪e, z - c⟫) ∂ν) ≤ C * a ^ 2 := by
      have p : 0 < ∫ z, Real.exp (a * ⟪e, z - c⟫) ∂ν := integral_exp_pos ie
      exact (Real.log_le_iff_le_exp p).2 le
    rw [m1] at dv
    have k : ‖Δ‖ ^ 2 / (4 * C) ≤ a * ‖Δ‖ - Real.log (∫ z, Real.exp (a * ⟪e, z - c⟫) ∂ν) := by
      have q : ‖Δ‖ ^ 2 / (4 * C) = a * ‖Δ‖ - C * a ^ 2 := by
        rw [ha]
        field_simp
        ring
      linarith
    have r := (ENNReal.ofReal_le_ofReal k).trans dv
    have s : ENNReal.ofReal (‖Δ‖ ^ 2) = ENNReal.ofReal (4 * C) * ENNReal.ofReal (‖Δ‖ ^ 2 / (4 * C)) := by
      rw [← ENNReal.ofReal_mul (by linarith), mul_div_cancel₀ _ (by positivity)]
    rw [s]
    exact mul_le_mul_right r _
  rw [klDiv_eq_klDiv_fst_add_lintegral_condKernel (ρ := π) (σ := ρ), mul_add, add_comm (ENNReal.ofReal (4 * C) * _)]
  refine add_le_add ?_ le_rfl
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae row

end SGF.StartText
