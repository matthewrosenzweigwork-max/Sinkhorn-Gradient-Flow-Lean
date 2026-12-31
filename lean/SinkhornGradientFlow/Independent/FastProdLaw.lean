module

public import SinkhornGradientFlow.Independent.FastDual

/-! # The conditional mean at product laws (lines 16883 to 16889, used again in line 18380) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.FastText

/-- **l. 16883–16889**, used again in l. 18380 for `p_t⁰`: the conditional mean at product laws -/
theorem condMean_prodLaw {ι κ : Type} [Fintype ι] [Fintype κ] (ε : Coeff) (q₁ ν₁ : PTwo (EuclideanSpace ℝ ι))
    (q₂ ν₂ : PTwo (EuclideanSpace ℝ κ)) (q ν : PTwo (EuclideanSpace ℝ (ι ⊕ κ))) (hq : q.meas = prodLaw q₁.meas q₂.meas)
    (hν : ν.meas = prodLaw ν₁.meas ν₂.meas) (h₁ : HasGaussianMoment ν₁.meas) (h₂ : HasGaussianMoment ν₂.meas)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    condMean ε q ν (joinE x y) = joinE (condMean ε q₁ ν₁ x) (condMean ε q₂ ν₂ y) :=
  SGF.Fast.condMean_prod ε hq hν (Or.inl h₁) (Or.inl h₂) x y

end SGF.FastText
