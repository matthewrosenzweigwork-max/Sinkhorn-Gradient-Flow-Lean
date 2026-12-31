module
public import Mathlib
public import SinkhornGradientFlow.Independent.MomentExpansion

/-!
# Lemma `ng:lem:expansion` (line 15502): the two algebraic clauses
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
namespace SGF.Mom

/-- the universal polynomials -/
def EnU (ι : Type) [Fintype ι] (n : ℕ) : MvPolynomial (MomentVar ι) ℝ := by
  classical exact En ι n

def RlU (ι : Type) [Fintype ι] (n : ℕ) : MvPolynomial (MomentVar ι ⊕ ι) ℝ := by
  classical exact Rl ι n

lemma clause_one (ι : Type) [Fintype ι] : ∀ n ∈ Finset.Icc 1 49,
    (∀ v ∈ (EnU ι n).vars, 1 ≤ v.order ∧ v.order ≤ n) ∧
    (∀ v, Sum.inl v ∈ (RlU ι n).vars → v.order < n) ∧
    (∀ q p : PTwo (EuclideanSpace ℝ ι), HasAllMoments q.meas → HasAllMoments p.meas → ∀ x,
      momentJ (EnU ι n) n q.meas p.meas x =
        ∑ α ∈ ofOrder ι n, (rawMoment q.meas α - rawMoment p.meas α) *
          (genCoeff q.meas α x - genCoeff q.meas α 0) +
        MvPolynomial.eval (Sum.elim (momentPoint q.meas p.meas) x) (RlU ι n)) ∧
    (∀ α ∈ ofOrder ι n,
      MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl α) (EnU ι n)) =
        MvPolynomial.C (α.prod fun _ k => (k ! : ℝ))⁻¹ ∧
      ∀ β ∈ ofOrder ι n, α ≠ β →
        MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl β) (EnU ι n)) = 0) := by
  classical
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hdeg : ∀ α ∈ ofOrder ι n, α.degree = n := fun α hα => by
    have : α.degree = n := Fml.mem_ordI.1 hα
    exact this
  refine ⟨?_, ?_, ?_, fun α hα => ⟨?_, fun β hβ ne => ?_⟩⟩
  · exact En_vars n
  · exact fun v h => Rl_vars hn.1 v h
  · intro q p _ _ x
    exact momentJ_top q.meas p.meas n x
  · have := second (ι := ι) hn.1 (hdeg α hα) (hdeg α hα)
    rw [ite_eq_left rfl] at this
    exact this
  · have := second (ι := ι) hn.1 (hdeg α hα) (hdeg β hβ)
    rw [ite_eq_right ne] at this
    exact this

lemma clause_two (ι κ : Type) [Fintype ι] [Fintype κ] : ∀ n ∈ Finset.Icc 1 49,
    ∀ (q p : PTwo (EuclideanSpace ℝ ι)) (γ : PTwo (EuclideanSpace ℝ κ)),
    HasAllMoments q.meas → HasAllMoments p.meas → IsGaussian γ.meas → ∀ x H,
      momentJ (EnU (ι ⊕ κ) n) n (prodLaw q.meas γ.meas) (prodLaw p.meas γ.meas) (joinE x H) =
        momentJ (EnU ι n) n q.meas p.meas x := by
  classical
  intro n _ q p γ _ _ _ x H
  have h := momentJ_prod q.meas p.meas γ.meas n x H
  unfold EnU
  convert h

end SGF.Mom
