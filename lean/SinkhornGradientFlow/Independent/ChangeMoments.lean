module
public import SinkhornGradientFlow.Independent.ExpansionCoeff
public import SinkhornGradientFlow.Independent.MomentExpansion

/-!
# Lemma C.3: the low formal coefficients use only the low moments
-/

public section
open MeasureTheory
noncomputable section
namespace SGF.Change

open SGF.Fml SGF.Ident SGF.Mom

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the coefficient of `b^n` uses the target moments of order at most `n` -/
lemma coeff_Wf_congr (q p p' : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q]
    [IsProbabilityMeasure p] [IsProbabilityMeasure p'] (n : ℕ)
    (h : ∀ α : ι →₀ ℕ, α.degree ≤ n → rawMoment p α = rawMoment p' α) :
    PowerSeries.coeff n (Wf (rawMoment q) (rawMoment p))
      = PowerSeries.coeff n (Wf (rawMoment q) (rawMoment p')) := by
  have e : ∀ (r : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure r],
      PowerSeries.coeff n (Wf (rawMoment q) (rawMoment r))
        = MvPolynomial.map (phi q r) (PowerSeries.coeff n (Wf (mU ι) (mU' ι))) := by
    intro r _
    have h2 := map_Wf (ι := ι) (phi q r) mU_zero mU'_zero
    rw [phi_mU q r, phi_mU' q r] at h2
    rw [← h2, mapS, PowerSeries.coeff_map]
  rw [e p, e p']
  have g := gr_Wf (ι := ι) Rg_mono mU_mem mU'_mem mU_zero mU'_zero n
  refine MvPolynomial.ext _ _ fun γ => ?_
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  have c := mem_Rg.1 (g.mem γ)
  unfold phi
  refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
  obtain ⟨-, h2⟩ := c v hv
  rcases v with α | α
  · rfl
  · exact h α h2

end SGF.Change
