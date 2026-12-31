module
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Flow.StepDefs
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest3
import SinkhornGradientFlow.Violation.SampleAdmissible
import SinkhornGradientFlow.Violation.Population
import SinkhornGradientFlow.Flow.SamplingEvent
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Independent.EndErrorsB
import SinkhornGradientFlow.Independent.EndRanks
import SinkhornGradientFlow.Quantizer.RankShift
import SinkhornGradientFlow.Admissible.Rescale

/-! # The rank estimate (manuscript, l. 1890–1894, 8443–8458 and 15203–15284)

For `τ = √ε` small the number of cells is `n = ⌊1 / (K₀ τ)⌋` with `K₀` large, and the error is `O(τ)` on the event that the laws are admissible.
For `τ` not small only the second moments enter. The threshold for the sample sizes depends on `ε` and `δ`, not on the target -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
open SGF.RankData SGF.StepText

/-- the number of cells and the data of Appendix B for a small regularization -/
theorem exists_data {K₀ : ℝ} (hK : 3 ≤ K₀) {U : ℝ → ℝ} {p : PTwo ℝ} (hU : IsRankTarget U p) {τ : ℝ} (hτ : 0 < τ)
    (h1 : τ ^ 2 ≤ min 1 (totalVar p)) (h : τ ≤ (2 * K₀ ^ 2)⁻¹) :
    ∃ S : RankData, S.Valid ∧ S.p = p ∧ S.τ = τ ∧ K₀ ≤ S.n ∧ K₀ ≤ S.K ∧ S.K ≤ 2 * K₀ := by
  obtain ⟨n1, n2, n3⟩ := cell_choice (by linarith) hτ h
  have hn : 3 ≤ ⌊1 / (K₀ * τ)⌋₊ := by exact_mod_cast hK.trans n1
  obtain ⟨z, g, hz⟩ := hU.potential.exists_isRankCoordinate hU.strictConvexOn hn
  obtain ⟨P, hP⟩ := Dil.exists_scaled τ⁻¹ p
  exact ⟨⟨U, p, P, _, τ, z, g⟩, ⟨hU, hn, hτ, h1, hP.trans (by congr 1; funext x; rw [smul_eq_mul, div_eq_inv_mul]), hz⟩, rfl, rfl, n1, n2, n3⟩

/-- **l. 15203–15284**: the population, and the samples with a threshold that is common to all targets -/
theorem rank_estimate_both : ∃ C₀ : ℝ, 0 < C₀ ∧
    (∀ γ p : PTwo ℝ, γ.meas = gaussianReal 0 1 → p ∈ targetClass 2 (1 / 2) 2 → ∫ x, x ∂p.meas = 0 → ∀ ε : Coeff, ε.1 ≤ min 1 (totalVar p) →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k : ℕ, rankError ε p (iterate ε p (fun _ => h) γ k) p ≤ ENNReal.ofReal (C₀ * √ε.1)) ∧
    ∀ (ε : Coeff) (δ : ℝ), 0 < δ → ∃ n₀ : ℕ, ∀ γ p : PTwo ℝ, γ.meas = gaussianReal 0 1 →
      p ∈ targetClass 2 (1 / 2) 2 → ∫ x, x ∂p.meas = 0 → ε.1 ≤ min 1 (totalVar p) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → ℝ), IsSampling P γ p ξ ζ →
        ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
        P {w | ¬ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k : ℕ, rankError ε p (particleLaw ε (fun _ => h) ξ ζ N M k w) (empirical fun j : Fin M => ζ j w) ≤
          ENNReal.ofReal (C₀ * √ε.1)} ≤ ENNReal.ofReal δ := by
  obtain ⟨C₁, c1, Herr⟩ := admissible_error
  obtain ⟨κ₁, k1, h1⟩ := population_admissible 43201 43302 (by norm_num) (by norm_num)
  obtain ⟨κ₂, k2, h2⟩ := sample_admissible 43201 43302 (by norm_num) (by norm_num)
  obtain ⟨ρ₁, r1, h1⟩ := h1 (min κ₁ κ₂) (lt_min k1 k2) (min_le_left _ _)
  obtain ⟨ρ₂, r2, h2⟩ := h2 (min κ₁ κ₂) (lt_min k1 k2) (min_le_right _ _)
  set κ₀ := min κ₁ κ₂
  set ρ := min ρ₁ ρ₂
  have r0 : 0 < ρ := lt_min r1 r2
  obtain ⟨c, C, c', C', hc, hc', Hev⟩ := IterationText.sampling_event_text
  set a₀ := min c c'
  set Cm := max C C'
  have ha₀ : 0 < a₀ := lt_min hc hc'
  obtain ⟨K₁, h1⟩ := eventually_big.1 ((h1 ρ r0 (min_le_left _ _)).and (Herr ρ κ₀ 43201 43302 r0 (by norm_num) a₀ Cm ha₀))
  obtain ⟨K₂, h2⟩ := h2 ρ r0 (min_le_right _ _)
  set K₀ := max 3 (max K₁ K₂)
  have q0 : 3 ≤ K₀ := le_max_left _ _
  have q1 : K₁ ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have q2 : K₂ ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨D, D₄, d0, d4, Hm⟩ := second_moment_event
  set C₀ := max (C₁ * (2 * K₀)) (2 * (1 + √2) * √D * K₀ ^ 2) with hC₀
  have b1 : ∀ τ : ℝ, 0 < τ → ∀ K, 0 ≤ K → K ≤ 2 * K₀ → ENNReal.ofReal τ * ENNReal.ofReal (C₁ * K) ≤ ENNReal.ofReal (C₀ * τ) := by
    intro τ hτ K hK0 hK
    rw [← ENNReal.ofReal_mul hτ.le]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm]
    gcongr
    exact (by gcongr : C₁ * K ≤ C₁ * (2 * K₀)).trans (le_max_left _ _)
  have b2 : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal (2 * (1 + √2) * √D * K₀ ^ 2 * τ) ≤ ENNReal.ofReal (C₀ * τ) := by
    intro τ hτ
    apply ENNReal.ofReal_le_ofReal
    gcongr
    exact le_max_right _ _
  have target (p : PTwo ℝ) (hp : p ∈ targetClass 2 (1 / 2) 2) (h0 : ∫ x, x ∂p.meas = 0) :
      ∃ U, IsRankTarget U p ∧ HasGaussianMoment p.meas := by
    obtain ⟨U, a1, a2, a3, a4⟩ := hp
    exact ⟨U, ⟨a1, a2, a3, a4, h0⟩, IsStronglyLogConcave.hasGaussianMoment (m := 1 / 2) (by norm_num) ⟨U, a1, a2, a4⟩⟩
  refine ⟨C₀, lt_max_of_lt_left (by positivity), ?_, ?_⟩
  · intro γ p hγ hp h0 ε hε h hh hh1 k
    have hτ : 0 < √ε.1 := Real.sqrt_pos.2 ε.2
    have hsq : ε.1 = √ε.1 ^ 2 := (Real.sq_sqrt ε.2.le).symm
    obtain ⟨U, hU, hpm⟩ := target p hp h0
    rcases le_or_gt (√ε.1) (2 * K₀ ^ 2)⁻¹ with hs | hs
    · obtain ⟨S, hS, rfl, hSτ, n1, n2, n3⟩ := exists_data q0 hU hτ (by rw [← hsq]; exact hε) hs
      obtain ⟨g1, g2⟩ := h1 S hS (q1.trans n1) (q1.trans n2)
      obtain ⟨Γ, hΓ⟩ := Dil.exists_scaled (√ε.1)⁻¹ γ
      replace hΓ : Γ.meas = γ.meas.map (fun x => x / S.τ) := hΓ.trans (by congr 1; funext x; rw [smul_eq_mul, div_eq_inv_mul, hSτ])
      have g3 := g1 Γ (by rw [hΓ, hγ]) h ⟨hh, hh1⟩ k
      have g4 := (g2 h).1 _ g3
      have e := (rescaled_iterates hS ε (by rw [hSτ]; exact hsq) (fun _ => h) k).1 γ Γ hΓ
      have hr : S.P.meas = S.p.meas.map fun x => x / √ε.1 := by rw [← hSτ]; exact hS.rescaled
      rw [error_scale ε hτ hsq (P := S.P) (q' := orbit S.P Γ h k) (ν' := S.P) hpm hr (by rw [← hSτ]; exact e.symm) hr]
      exact (mul_le_mul_right g4 _).trans (b1 _ hτ _ hS.K_pos.le n3)
    · obtain ⟨m1, -, -⟩ := Hm p hp h0
      have := (error_large ε p (iterate ε p (fun _ => h) γ k) p).2 D K₀ d0 (by linarith) m1 (by linarith) hs
      exact this.1.trans ((ENNReal.ofReal_le_ofReal this.2).trans (b2 _ hτ))
  · intro ε δ hδ
    have hτ : 0 < √ε.1 := Real.sqrt_pos.2 ε.2
    have hsq : ε.1 = √ε.1 ^ 2 := (Real.sq_sqrt ε.2.le).symm
    rcases le_or_gt (√ε.1) (2 * K₀ ^ 2)⁻¹ with hs | hs
    · have t1 : √ε.1 ≤ 1 := hs.trans (inv_le_one_of_one_le₀ (by nlinarith))
      obtain ⟨n₁, Hev⟩ := Hev _ hτ t1 (δ / 2) (by positivity)
      obtain ⟨n₂, h2⟩ := h2 _ hτ (δ / 2) (by positivity)
      refine ⟨max n₁ n₂, fun γ p hγ hp h0 hε Ω _ Pr _ ξ ζ hsa N M _ _ hN hM => ?_⟩
      obtain ⟨U, hU, hpm⟩ := target p hp h0
      obtain ⟨S, hS, rfl, hSτ, n1, n2, n3⟩ := exists_data q0 hU hτ (by rw [← hsq]; exact hε) hs
      obtain ⟨Γ, hΓ⟩ := Dil.exists_scaled (√ε.1)⁻¹ γ
      replace hΓ : IsRescaled (√ε.1) γ Γ := hΓ.trans (by congr 1; funext x; rw [smul_eq_mul, div_eq_inv_mul])
      have hr : S.P.meas = S.p.meas.map fun x => x / √ε.1 := by rw [← hSτ]; exact hS.rescaled
      have a1 := Hev S.U S.p S.P γ Γ hS.target (hSτ ▸ hS.rescaled) hγ hΓ Ω Pr ξ ζ hsa N M ((le_max_left _ _).trans hN) ((le_max_left _ _).trans hM)
      have a2 := h2 S hS hSτ (q2.trans n1) (q2.trans n2) γ hγ Ω Pr ξ ζ hsa N M ((le_max_right _ _).trans hN) ((le_max_right _ _).trans hM)
      have hsum : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      refine le_trans (le_trans (measure_mono ?_) (measure_union_le _ _)) ((add_le_add a1 a2).trans hsum.le)
      intro w hw
      by_contra hcon
      rw [mem_union, not_or] at hcon
      obtain ⟨g1, g2⟩ := hcon
      rw [notMem_ofPred_iff, not_not] at g1 g2
      apply hw
      obtain ⟨g3, g4, g5, -⟩ := g1
      intro h hh hh1 k
      set ν : PTwo ℝ := empirical fun i : Fin M => ζ i w / √ε.1 with hν
      set q₀ : PTwo ℝ := empirical fun i : Fin N => ξ i w / √ε.1
      have i1 : 0 ≤ ∫ x, Real.exp (c * √ε.1 ^ 2 * x ^ 2) ∂q₀.meas := integral_nonneg fun _ => (Real.exp_pos _).le
      have mν : GaussianMomentLE (c * √ε.1 ^ 2) C ν.meas := moment_of_integral (integrable_empirical _ (by fun_prop)) (by linarith)
      have mo := g4 (fun _ => h) (fun _ => ⟨hh.le, hh1⟩) k
      have gν : HasGaussianMoment ν.meas := mν.hasGaussianMoment (by positivity)
      have g7 := g2 h ⟨hh, hh1⟩ k
      obtain ⟨-, g8⟩ := h1 S hS (q1.trans n1) (q1.trans n2)
      have mq : GaussianMomentLE (a₀ * S.τ ^ 2) Cm (orbit ν q₀ h k).meas := by
        rw [hSτ]; exact mo.mono (by gcongr; exact min_le_right _ _) (le_max_right _ _)
      have cl : CloseCross S a₀ Cm (orbit ν q₀ h k) ν := by
        refine .inr ⟨gν, mq, ?_⟩
        rw [hSτ]
        exact fun x hx y hy => g5 _ mo x hx y hy
      have g9 := (g8 h).2 (orbit ν q₀ h k) ν g7 cl mq (by
        rw [hSτ]; exact mν.mono (by gcongr; exact min_le_left _ _) (le_max_left _ _))
      have e := (rescaled_iterates hS ε (by rw [hSτ]; exact hsq) (fun _ => h) k).2 Ω ξ ζ N M w
      have e' := (rescaled_iterates hS ε (by rw [hSτ]; exact hsq) (fun _ => h) 0).2 Ω ζ ξ M N w
      rw [hSτ] at e e'
      rw [error_scale ε hτ hsq (q := particleLaw ε (fun _ => h) ξ ζ N M k w) (ν := empirical fun j : Fin M => ζ j w) (P := S.P) (q' := orbit ν q₀ h k) (ν' := ν) ?_ hr e.symm e'.symm]
      · exact (mul_le_mul_right g9 _).trans (b1 _ hτ _ hS.K_pos.le n3)
      · have i2 : Integrable (fun x : ℝ => Real.exp (1 * x ^ 2)) (empirical fun j : Fin M => ζ j w).meas :=
          integrable_empirical _ (by fun_prop)
        exact ⟨1, one_pos, by simpa [Real.norm_eq_abs, sq_abs] using i2⟩
    · -- only the second moment of the target sample
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge (D₄ / (δ * D ^ 2))
      refine ⟨n₀, fun γ p hγ hp h0 hε Ω _ Pr _ ξ ζ hsa N M _ _ hN hM => ?_⟩
      obtain ⟨m1, m2, m3⟩ := Hm p hp h0
      have a1 := m3 Ω Pr ζ hsa.hasLaw_target hsa.iIndep_target M
      have a2 : (∫ y, y ^ 4 ∂p.meas) / (M * D ^ 2) ≤ δ := by
        have hM' : (n₀ : ℝ) ≤ M := by exact_mod_cast hM
        have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
        rw [div_le_iff₀ (by positivity)]
        have := hn₀.trans hM'
        rw [div_le_iff₀ (by positivity)] at this
        linarith
      refine le_trans (measure_mono ?_) ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le).2 (a1.trans a2))
      intro w hw
      by_contra hcon
      rw [notMem_ofPred_iff, not_lt] at hcon
      apply hw
      intro h hh hh1 k
      have := (error_large ε p (particleLaw ε (fun _ => h) ξ ζ N M k w) (empirical fun j : Fin M => ζ j w)).2 D K₀ d0 (by linarith) m1 hcon hs
      exact this.1.trans ((ENNReal.ofReal_le_ofReal this.2).trans (b2 _ hτ))

/-- **l. 15280–15284 with l. 8443–8458, uniform in the target**: one threshold `n₀` for all targets, steps and iteration indices at fixed `ε`, `δ`. It implies the assertion
for the samples in `StepText.rank_estimate` -/
theorem rank_estimate_uniform : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (ε : Coeff) (δ : ℝ), 0 < δ → ∃ n₀ : ℕ, ∀ γ p : PTwo ℝ, γ.meas = gaussianReal 0 1 →
    p ∈ targetClass 2 (1 / 2) 2 → ∫ x, x ∂p.meas = 0 → ε.1 ≤ min 1 (totalVar p) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → ℝ), IsSampling P γ p ξ ζ → ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
      P {w | ¬ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k : ℕ, rankError ε p (particleLaw ε (fun _ => h) ξ ζ N M k w) (empirical fun j : Fin M => ζ j w) ≤
        ENNReal.ofReal (C₀ * √ε.1)} ≤ ENNReal.ofReal δ := by
  obtain ⟨C₀, c0, -, h⟩ := rank_estimate_both
  exact ⟨C₀, c0, h⟩

end SGF.EndText

namespace SGF.StepText

/-- **l. 1890–1894 and 8443–8458, (s2:rank) and (sc:row-error)**: the rank estimate at every iterate, for the population and for the particles, with an absolute constant -/
theorem rank_estimate : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ γ p : PTwo ℝ, γ.meas = gaussianReal 0 1 → p ∈ targetClass 2 (1 / 2) 2 → ∫ x, x ∂p.meas = 0 →
    ∀ ε : Coeff, ε.1 ≤ min 1 (totalVar p) →
    (∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k : ℕ, rankError ε p (iterate ε p (fun _ => h) γ k) p ≤ ENNReal.ofReal (C₀ * √ε.1)) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → ℝ), IsSampling P γ p ξ ζ →
      ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
        P {w | ¬ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k : ℕ, rankError ε p (particleLaw ε (fun _ => h) ξ ζ N M k w) (empirical fun j : Fin M => ζ j w) ≤
          ENNReal.ofReal (C₀ * √ε.1)} ≤ ENNReal.ofReal δ := by
  obtain ⟨C₀, c0, h1, h2⟩ := SGF.EndText.rank_estimate_both
  refine ⟨C₀, c0, fun γ p hγ hp h0 ε hε => ⟨h1 γ p hγ hp h0 ε hε, fun Ω _ P _ ξ ζ hs δ hδ => ?_⟩⟩
  obtain ⟨n₀, h⟩ := h2 ε δ hδ
  exact ⟨n₀, fun N M _ _ hN hM => h γ p hγ hp h0 hε Ω P ξ ζ hs N M hN hM⟩

end SGF.StepText
