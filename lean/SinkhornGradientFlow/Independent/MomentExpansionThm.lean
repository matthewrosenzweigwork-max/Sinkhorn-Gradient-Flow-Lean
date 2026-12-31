module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Independent.ExpansionEnergy
public import SinkhornGradientFlow.Independent.ExpansionMain

/-! # Lemma C.2, `moment` (line 8210) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem moment_expansion :
    ∃ (En : (ι : Type) → [Fintype ι] → ℕ → MvPolynomial (MomentVar ι) ℝ)
      (Rl : (ι : Type) → [Fintype ι] → ℕ → MvPolynomial (MomentVar ι ⊕ ι) ℝ),
    (∀ (ι : Type) [Fintype ι], ∀ n ∈ Finset.Icc 1 49,
      (∀ v ∈ (En ι n).vars, 1 ≤ v.order ∧ v.order ≤ n) ∧ (∀ v, Sum.inl v ∈ (Rl ι n).vars → v.order < n) ∧
      (∀ q p : PTwo (EuclideanSpace ℝ ι), HasAllMoments q.meas → HasAllMoments p.meas → ∀ x,
        momentJ (En ι n) n q.meas p.meas x =
          ∑ α ∈ ofOrder ι n, (rawMoment q.meas α - rawMoment p.meas α) *
            (genCoeff q.meas α x - genCoeff q.meas α 0) +
          MvPolynomial.eval (Sum.elim (momentPoint q.meas p.meas) x) (Rl ι n)) ∧
      (∀ α ∈ ofOrder ι n,
        MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl α) (En ι n)) =
          MvPolynomial.C (α.prod fun _ k => (k ! : ℝ))⁻¹ ∧
        ∀ β ∈ ofOrder ι n, α ≠ β →
          MvPolynomial.pderiv (Sum.inl α) (MvPolynomial.pderiv (Sum.inl β) (En ι n)) = 0)) ∧
    (∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∀ n ∈ Finset.Icc 1 49, ∀ (q p : PTwo (EuclideanSpace ℝ ι))
      (γ : PTwo (EuclideanSpace ℝ κ)), HasAllMoments q.meas → HasAllMoments p.meas → IsGaussian γ.meas → ∀ x H,
        momentJ (En (ι ⊕ κ) n) n (prodLaw q.meas γ.meas) (prodLaw p.meas γ.meas) (joinE x H) =
          momentJ (En ι n) n q.meas p.meas x) ∧
    ∀ (ι : Type) [Fintype ι] (C₀ a C₁ : ℝ), 0 < a → ∃ t₀ > 0,
      (∀ t, 0 < t → t < t₀ → 1 ≤ C₀ * √(Real.log (1 / t)) → ∀ ε : Coeff, ε.1 = t⁻¹ →
        ∀ q p : PTwo (EuclideanSpace ℝ ι), GaussianMomentLE a C₁ p.meas →
          (∀ x ∈ q.meas.support, ‖x‖ ≤ C₀ * √(Real.log (1 / t))) →
          ContDiff ℝ ∞ (energyJ ε q p) ∧ ∀ x, velocity ε q p x = -gradient (energyJ ε q p) x) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ t L : ℝ, 0 < t → t < t₀ → L = C₀ * √(Real.log (1 / t)) → 1 ≤ L →
        ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ p : PTwo (EuclideanSpace ℝ ι), GaussianMomentLE a C₁ p.meas →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X X' : Lp (EuclideanSpace ℝ ι) ⊤ P), ‖X‖ ≤ L → ‖X'‖ ≤ L →
        ∀ (v : Fin j → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι), ‖x‖ ≤ L →
          let G : Lp (EuclideanSpace ℝ ι) ⊤ P → ℝ := fun Y =>
            iteratedFDeriv ℝ j (remainderJ (En ι) ε (lawOfBdd Y) p) x v
          ContDiffAt ℝ 2 G X ∧
          (∀ k ≤ 2, ∀ h : Fin k → Lp (EuclideanSpace ℝ ι) ⊤ P,
            |iteratedFDeriv ℝ k G X h| ≤ C * t ^ 49 * (1 + L) ^ C * (∏ i, ‖h i‖) * ∏ i, ‖v i‖) ∧
          |G X - G X'| ≤ C * t ^ 49 * (1 + L) ^ C * dist (lawOfBdd X) (lawOfBdd X') * ∏ i, ‖v i‖ := by
  have moment : ∀ {ι : Type} [Fintype ι] {a C₁ : ℝ} (p : PTwo (EuclideanSpace ℝ ι)),
      0 < a → GaussianMomentLE a C₁ p.meas →
      Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas ∧
        ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas ≤ C₁ := by
    intro ι _ a C₁ p ha hp
    have : IsProbabilityMeasure p.meas := (p : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
    have m : AEStronglyMeasurable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas := by fun_prop
    have pos : 0 ≤ᵐ[p.meas] fun y => Real.exp (a * ‖y‖ ^ 2) :=
      Eventually.of_forall fun _ => (Real.exp_pos _).le
    have i : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas :=
      (lintegral_ofReal_ne_top_iff_integrable m pos).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp)
    refine ⟨i, ?_⟩
    have h1 : (1 : ℝ) ≤ ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas := by
      have h := integral_mono (μ := p.meas) (integrable_const (1 : ℝ)) i
        fun y => Real.one_le_exp (mul_nonneg ha.le (sq_nonneg _))
      simpa using h
    unfold GaussianMomentLE at hp
    rw [← ofReal_integral_eq_lintegral_ofReal i pos] at hp
    have C0 : 0 ≤ C₁ := by
      by_contra c
      rw [ENNReal.ofReal_of_nonpos (not_le.1 c).le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hp
      linarith
    exact (ENNReal.ofReal_le_ofReal_iff C0).1 hp
  refine ⟨fun ι _ n => Mom.EnU ι n, fun ι _ n => Mom.RlU ι n, fun ι _ => Mom.clause_one ι,
    fun ι κ _ _ => Mom.clause_two ι κ, ?_⟩
  intro ι _ C₀ a C₁ ha
  obtain ⟨t₀, t0, ht₀⟩ := Ident.exists_t0 C₀ (Ident.N0 a C₁)
  refine ⟨t₀, t0, ?_, fun j => ?_⟩
  · intro t _ _ _ ε _ q p hp _
    exact energyJ_smooth_velocity ε q p ⟨a, ha, (moment p ha hp).1⟩
  · refine ⟨Ident.Cj a C₁ j, fun t L ht htt hL hL1 ε hε p hp Ω _ P _ X X' hX hX' v x hx => ?_⟩
    have hs : Ident.Small a C₁ L t := ht₀ t ht htt L hL hL1
    set T : Ident.Target ι a C₁ := ⟨p, ha, (moment p ha hp).1, (moment p ha hp).2⟩ with hT
    exact ⟨Ident.Gj_contDiffAt T ε v ht hε hL1 hs hX hx,
      fun k hk h => Ident.Gj_bound T ε v ht hε hL1 hs hX hx hk h,
      Ident.Gj_lip T ε v ht hε hL1 hs hX hX' hx⟩

end SGF
