module
public import SinkhornGradientFlow.Interval.IntervalDilate
import Mathlib.Tactic

/-! # The weights of the sites, and Lemma A.3 for `|x| ≤ A R`

Manuscript lines 11915 and 11940, with the right-hand side in `[0, ∞]` as in Lemma A.3. -/

public section
open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal
noncomputable section
namespace SGF

theorem ofReal_le_outer {μ : Measure ℝ} {S : Set ℝ} {C R a : ℝ} (h : IntegrableOn (outerWeight C R) S μ → a ≤ ∫ y in S, outerWeight C R y ∂μ) :
    ENNReal.ofReal a ≤ ∫⁻ y in S, ENNReal.ofReal (Real.exp (C * (R + |y|) * √(Real.log (2 + R + |y|)))) ∂μ := by
  have hm : Measurable (outerWeight C R) := by unfold outerWeight; fun_prop
  have h0 : 0 ≤ᵐ[μ.restrict S] outerWeight C R := .of_forall fun y => (Real.exp_pos _).le
  by_cases hfin : ∫⁻ y in S, ENNReal.ofReal (outerWeight C R y) ∂μ = (⊤ : ℝ≥0∞)
  · exact le_top.trans_eq hfin.symm
  · have hi : IntegrableOn (outerWeight C R) S μ := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable h0).1 hfin
    exact (ENNReal.ofReal_le_ofReal (h hi)).trans_eq (ofReal_integral_eq_lintegral_ofReal hi h0)

variable {U : ℝ → ℝ} {s p : PTwo ℝ}

/-- `0 ≤ √(d_i) z_1'(x_i) ≤ T_R`, where `x₁ < ⋯ < x_N` are the occupied sites in `[-R, R]` and `T_R` is the right-hand side
of (sc:eq:det-local) -/
theorem site_weight_le (h : IsLineStationary U s p) : ∃ C : ℝ, ∀ f g fs : ℝ → ℝ, IsDualPair unitCoeff s p f g → IsDualPair unitCoeff s s fs fs →
    ∀ R ≥ (2 : ℝ), (∀ x ∈ s.meas.support ∩ Icc (-R) R, deriv (velocity unitCoeff s p) x ≤ 0) →
      ∀ F : Finset ℝ, (F : Set ℝ) = s.meas.support ∩ Icc (-R) R → ∀ (m : ℕ) (t : Fin (m + 1) → ℝ × ℕ), IsSiteTuple F t →
        ∀ k, (t k).2 = 1 → 0 ≤ √((tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k k) * deriv (heatZ U s f fs) (t k).1 ∧
          ENNReal.ofReal (√((tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k k) * deriv (heatZ U s f fs) (t k).1) ≤
            ∫⁻ y in (Icc (-R) R)ᶜ, ENNReal.ofReal (Real.exp (C * (R + |y|) * √(Real.log (2 + R + |y|)))) ∂(selfA s fs) := by
  obtain ⟨C, hC⟩ := interval_bounds_real h le_rfl
  refine ⟨C, fun f g fs hd hs R hR hV F hF m t ht k hk => ⟨?_, ofReal_le_outer fun hi => (hC f g fs hd hs R hR hV hi).1 F hF m t ht k hk⟩⟩
  have hmem : (t k).1 ∈ s.meas.support ∩ Icc (-R) R := by rw [← hF]; exact ((ht.2.2.1 (t k)).1 ⟨k, rfl⟩).1
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  rw [(hasDerivAt_heatZ_of_mem_support h hd hs hmem.1).deriv, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (heatOne_pos hs _).le (hV _ hmem)

/-- the bound of Lemma A.3 for `|x| ≤ A R`, with a constant depending on `A` -/
theorem interval_estimate_dilate (h : IsLineStationary U s p) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, ∀ f g fs : ℝ → ℝ, IsDualPair unitCoeff s p f g → IsDualPair unitCoeff s s fs fs →
      ∀ R ≥ (2 : ℝ), (∀ x ∈ s.meas.support ∩ Icc (-R) R, deriv (velocity unitCoeff s p) x ≤ 0) →
        ∀ x, |x| ≤ A * R → ENNReal.ofReal |heatZ U s f fs x| ≤
          ∫⁻ y in (Icc (-R) R)ᶜ, ENNReal.ofReal (Real.exp (C * (R + |y|) * √(Real.log (2 + R + |y|)))) ∂(selfA s fs) := by
  obtain ⟨C, hC⟩ := interval_bounds_real h hA
  exact ⟨C, fun f g fs hd hs R hR hV x hx => ofReal_le_outer fun hi => (hC f g fs hd hs R hR hV hi).2 x hx⟩

end SGF
