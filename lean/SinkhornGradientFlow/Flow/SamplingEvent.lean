module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Flow.IterMoments
import SinkhornGradientFlow.Flow.SampleMean
import SinkhornGradientFlow.Flow.SampleDistance
import SinkhornGradientFlow.Flow.UpdateLimit
import SinkhornGradientFlow.Flow.SamplingTools
import SinkhornGradientFlow.Flow.JointReference
import SinkhornGradientFlow.Stationary.GaussianAverage
import SinkhornGradientFlow.Flow.FlowDilation
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Empirical.SelfSystem

/-! # The sampling event

Manuscript, lines 12243–12259, (sc:approxC), (sc:sample-tolerance): the Gaussian moments of both samples and of all iterates, the closeness of the cross
means, and the distances of the samples, outside an event of small probability.
The constants `c` and `C` of the first clause are those of `sample_gaussian_moments`, from which the clause is taken. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

theorem sampling_event : ∃ c C c' C' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ R η κ : ℝ, 0 < η → 0 < κ → ∀ δ > 0,
    ∃ n₀ : ℕ, ∀ (U : ℝ → ℝ) (p P γ Γ : PTwo ℝ), IsRankTarget U p → IsRescaled τ p P → γ.meas = gaussianReal 0 1 →
      IsRescaled τ γ Γ → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
        IsSampling Pr γ p ξ ζ → ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          Pr {w | ¬ ((∫ x, Real.exp (c * τ ^ 2 * x ^ 2) ∂(empirical fun i : Fin N => ξ i w / τ).meas +
                ∫ y, Real.exp (c * τ ^ 2 * y ^ 2) ∂(empirical fun j : Fin M => ζ j w / τ).meas ≤ C) ∧
              (∀ h : ℕ → ℝ, (∀ k, h k ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ, GaussianMomentLE (c' * τ ^ 2) C'
                (iterate unitCoeff (empirical fun j : Fin M => ζ j w / τ) h (empirical fun i : Fin N => ξ i w / τ) k).meas) ∧
              (∀ q : PTwo ℝ, GaussianMomentLE (c' * τ ^ 2) C' q.meas → ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
                |condMean unitCoeff q (empirical fun j : Fin M => ζ j w / τ) x - condMean unitCoeff q P x| +
                  |deriv (condMean unitCoeff q (empirical fun j : Fin M => ζ j w / τ)) y - deriv (condMean unitCoeff q P) y| ≤ η) ∧
              wassersteinEDist 4 (empirical fun i : Fin N => ξ i w / τ).meas Γ.meas +
                wassersteinEDist 4 (empirical fun j : Fin M => ζ j w / τ).meas P.meas +
                ⨆ s ∈ Icc κ (1 - κ), ENNReal.ofReal |(empirical fun i : Fin N => ξ i w / τ).meas.quantile s - Γ.meas.quantile s| ≤
                  ENNReal.ofReal η)} ≤ ENNReal.ofReal δ := by
  obtain ⟨cp, Cp, hcp, Hp⟩ := target_gaussian
  obtain ⟨a, ha, Cg, Hg⟩ : ∃ a > 0, ∃ C : ℝ, GaussianMomentLE a C (gaussianReal 0 1) := by
    have hi : Integrable (fun x : ℝ => Real.exp (1 / 4 * x ^ 2)) (gaussianReal 0 1) :=
      (integrable_exp_sq_gaussianReal (κ := 1 / 2) (by norm_num)).congr (ae_of_all _ fun x => by ring_nf)
    refine ⟨1 / 4, by norm_num, ∫ x, Real.exp (1 / 4 * x ^ 2) ∂gaussianReal 0 1, ?_⟩
    rw [GaussianMomentLE]; simp only [Real.norm_eq_abs, sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  set c₀ := min cp a
  set C₀ := max (max Cp Cg) 1
  have c0 : 0 < c₀ := lt_min hcp ha
  have C1 : 1 ≤ C₀ := le_max_right _ _
  obtain ⟨c, Cs, c1, Hs⟩ := sample_gaussian_moments
  obtain ⟨C₁, hC₁, Hi⟩ := gaussian_moment_iterate c Cs 1 c1
  set c' := 1 / (4 * C₁ ^ 2 * Real.exp 1)
  have hc' : 0 < c' := by have := Real.exp_pos 1; positivity
  have hc'' : 2 * c' * C₁ ^ 2 * Real.exp 1 < 1 := by
    have := Real.exp_pos 1
    rw [show 2 * c' * C₁ ^ 2 * Real.exp 1 = 1 / 2 by simp only [c']; field_simp; norm_num]; norm_num
  set C' : ℝ := 1 + ∑' l : ℕ, (2 * c' * C₁ ^ 2 * (l + 1 : ℕ)) ^ (l + 1) / (Nat.factorial (l + 1) : ℝ)
  refine ⟨c, Cs, c', C', c1, hc', fun τ hτ t1 R η κ hη hκ δ hδ => ?_⟩
  -- the tolerances
  set cm := min c' (min c c₀) * τ ^ 2 with hcm
  have cm0 : 0 < cm := by positivity
  obtain ⟨d₁, d10, Hc⟩ := cross_mean_uniform cm0 (max C' (max C₀ Cs)) R η hη
  obtain ⟨e, e0, e1, He⟩ := gauss_uniform hτ hκ (show 0 < η / 4 by positivity)
  set E := e ^ (-(1 / 4) : ℝ) with hE
  have E0 : 0 < E := by positivity
  set t := min d₁ (min (η / 4) (η / 4 / E)) with ht
  have t0 : 0 < t := by positivity
  obtain ⟨l₁, H1⟩ := sample_dist (c := c₀ * τ ^ 2) (by positivity) C₀ t0 (show 0 < δ / 4 by positivity)
  obtain ⟨l₂, Hs⟩ := Hs (δ / 2) (by positivity)
  refine ⟨max l₁ l₂, fun U p P γ Γ hU hP hγ hΓ Ω _ Pr _ ξ ζ hs N M _ _ hN hM => ?_⟩
  have eτ : (fun x : ℝ => x / τ) = fun x => τ⁻¹ • x := by funext x; rw [smul_eq_mul, div_eq_inv_mul]
  have hP' : P.meas = p.meas.map fun y => τ⁻¹ • y := by rw [← eτ]; exact hP
  have hΓ' : Γ.meas = γ.meas.map fun y => τ⁻¹ • y := by rw [← eτ]; exact hΓ
  have mp : GaussianMomentLE c₀ C₀ p.meas := (Hp U p hU).2.mono (min_le_left _ _) ((le_max_left _ _).trans (le_max_left _ _))
  have mγ : GaussianMomentLE c₀ C₀ γ.meas := by rw [hγ]; exact Hg.mono (min_le_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
  have mP := moment_dilate hτ hP' mp
  have mΓ := moment_dilate hτ hΓ' mγ
  have law {r r' : PTwo ℝ} {Z : ℕ → Ω → ℝ} (hr : IsRescaled τ r r') (hZ : ∀ i, HasLaw (Z i) r.meas Pr) (i : ℕ) : HasLaw (fun w => Z i w / τ) r'.meas Pr := by
    have : HasLaw (fun x : ℝ => x / τ) r'.meas r.meas := ⟨by fun_prop, hr.symm⟩
    exact this.comp (hZ i)
  have ind {Z : ℕ → Ω → ℝ} (hi : iIndepFun Z Pr) : iIndepFun (fun i w => Z i w / τ) Pr := hi.comp (fun _ x => x / τ) fun _ => by fun_prop
  have a1 := Hs τ hτ U p γ hU hγ Ω Pr ξ ζ hs N M ((le_max_right _ _).trans hN) ((le_max_right _ _).trans hM)
  have a3 := H1 Γ mΓ Ω Pr (fun i w => ξ i w / τ) (law hΓ hs.hasLaw_init) (ind hs.iIndep_init) N ((le_max_left _ _).trans hN)
  have a4 := H1 P mP Ω Pr (fun i w => ζ i w / τ) (law hP hs.hasLaw_target) (ind hs.iIndep_target) M ((le_max_left _ _).trans hM)
  have hsum : ENNReal.ofReal (δ / 2) + (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4)) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine le_trans (le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))) ((add_le_add a1 (add_le_add a3 a4)).trans hsum.le)
  intro w hw
  by_contra hcon
  simp only [mem_union, not_or, notMem_ofPred_iff, not_lt, not_le] at hcon
  obtain ⟨g1, g3, g4⟩ := hcon
  apply hw
  have pos (μ : Measure ℝ) : 0 ≤ ∫ y, Real.exp (c * y ^ 2) ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
  have g2 := g1
  rw [integral_exp_sq_rescaled (fun i : Fin N => ξ i w) c hτ, integral_exp_sq_rescaled (fun j : Fin M => ζ j w) c hτ] at g2
  have mq : GaussianMomentLE c Cs (empirical fun i : Fin N => ξ i w).meas := moment_of_integral' _ (by linarith [pos (empirical fun j : Fin M => ζ j w).meas])
  have mν : GaussianMomentLE c Cs (empirical fun i : Fin M => ζ i w).meas := moment_of_integral' _ (by linarith [pos (empirical fun i : Fin N => ξ i w).meas])
  set ν : PTwo ℝ := empirical fun j : Fin M => ζ j w / τ
  set q₀ : PTwo ℝ := empirical fun i : Fin N => ξ i w / τ
  have mν' : GaussianMomentLE (c * τ ^ 2) Cs ν.meas := moment_dilate hτ (empirical_div _) mν
  refine ⟨g1, ?_, ?_, ?_⟩
  · intro h hh k
    set ε : Coeff := ⟨τ ^ 2, by positivity⟩
    have k1 := ((Hi ε (empirical fun i : Fin N => ξ i w) (empirical fun i : Fin M => ζ i w) (show τ ^ 2 ≤ 1 by nlinarith) mq mν h hh k).2 c' hc' hc'').2
    have k2 := iterate_dilate (inv_pos.2 hτ) (empirical_div (τ := τ) fun j : Fin M => ζ j w) (ε := ε) (ε' := unitCoeff) (by
      change (1 : ℝ) = τ⁻¹ ^ 2 * τ ^ 2; rw [← mul_pow, inv_mul_cancel₀ hτ.ne', one_pow]) (empirical_div (τ := τ) fun i : Fin N => ξ i w) h k
    exact moment_dilate hτ k2 k1
  · intro q hq x hx y hy
    refine Hc q ν P (hq.mono (by rw [hcm]; gcongr; exact min_le_left _ _) (le_max_left _ _)) (mν'.mono (by rw [hcm]; gcongr; exact (min_le_right _ _).trans (min_le_left _ _)) ((le_max_right _ _).trans (le_max_right _ _)))
      (mP.mono (by rw [hcm]; gcongr; exact (min_le_right _ _).trans (min_le_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))) (g4.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) x hx y hy
  · have b1 : wassersteinEDist 4 q₀.meas Γ.meas ≤ ENNReal.ofReal (η / 4) := g3.le.trans (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_left _ _)))
    have b2 : wassersteinEDist 4 ν.meas P.meas ≤ ENNReal.ofReal (η / 4) := g4.le.trans (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_left _ _)))
    have b3 : ⨆ s ∈ Icc κ (1 - κ), ENNReal.ofReal |q₀.meas.quantile s - Γ.meas.quantile s| ≤ ENNReal.ofReal (η / 2) := by
      refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
      have hW : wassersteinEDist 4 q₀.meas Γ.meas ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top b1
      obtain ⟨u1, u2⟩ := quantile_bracket q₀.meas Γ.meas (s := s) hW e0 (by linarith [hs.1]) (by linarith [hs.2])
      obtain ⟨u3, u4⟩ := He Γ (by rw [← hγ]; exact hΓ) s hs
      have u5 : (wassersteinEDist 4 q₀.meas Γ.meas).toReal ≤ η / 4 / E := ENNReal.toReal_le_of_le_ofReal (by positivity)
        (g3.le.trans (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_right _ _))))
      have u6 : E * (wassersteinEDist 4 q₀.meas Γ.meas).toReal ≤ η / 4 := by
        calc _ ≤ E * (η / 4 / E) := by gcongr
          _ = _ := by field_simp
      rw [← hE] at u1 u2
      have u7 := abs_le.1 u3
      have u8 := abs_le.1 u4
      rw [abs_le]; constructor <;> linarith
    refine (add_le_add (add_le_add b1 b2) b3).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal; linarith

theorem sampling_event_text : ∃ c C c' C' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ δ > 0,
    ∃ n₀ : ℕ, ∀ (U : ℝ → ℝ) (p P γ Γ : PTwo ℝ), IsRankTarget U p → IsRescaled τ p P → γ.meas = gaussianReal 0 1 →
      IsRescaled τ γ Γ → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ),
        IsSampling Pr γ p ξ ζ → ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          Pr {w | ¬ ((∫ x, Real.exp (c * τ ^ 2 * x ^ 2) ∂(empirical fun i : Fin N => ξ i w / τ).meas +
                ∫ y, Real.exp (c * τ ^ 2 * y ^ 2) ∂(empirical fun j : Fin M => ζ j w / τ).meas ≤ C) ∧
              (∀ h : ℕ → ℝ, (∀ k, h k ∈ Icc (0 : ℝ) 1) → ∀ k : ℕ, GaussianMomentLE (c' * τ ^ 2) C'
                (iterate unitCoeff (empirical fun j : Fin M => ζ j w / τ) h (empirical fun i : Fin N => ξ i w / τ) k).meas) ∧
              (∀ q : PTwo ℝ, GaussianMomentLE (c' * τ ^ 2) C' q.meas → ∀ x ∈ Icc (-(1 / τ ^ 10)) (1 / τ ^ 10),
                ∀ y ∈ Icc (-(1 / τ ^ 10)) (1 / τ ^ 10),
                |condMean unitCoeff q (empirical fun j : Fin M => ζ j w / τ) x - condMean unitCoeff q P x| +
                  |deriv (condMean unitCoeff q (empirical fun j : Fin M => ζ j w / τ)) y - deriv (condMean unitCoeff q P) y| ≤
                    Real.exp (-(1 / τ ^ 40))) ∧
              wassersteinEDist 4 (empirical fun i : Fin N => ξ i w / τ).meas Γ.meas +
                wassersteinEDist 4 (empirical fun j : Fin M => ζ j w / τ).meas P.meas +
                ⨆ s ∈ Icc (τ ^ 10) (1 - τ ^ 10), ENNReal.ofReal |(empirical fun i : Fin N => ξ i w / τ).meas.quantile s - Γ.meas.quantile s| ≤
                  ENNReal.ofReal (Real.exp (-(1 / τ ^ 40))))} ≤ ENNReal.ofReal δ := by
  obtain ⟨c, C, c', C', h1, h2, h⟩ := sampling_event
  exact ⟨c, C, c', C', h1, h2, fun τ h0 h3 => h τ h0 h3 _ _ _ (Real.exp_pos _) (by positivity)⟩

end SGF.IterationText
