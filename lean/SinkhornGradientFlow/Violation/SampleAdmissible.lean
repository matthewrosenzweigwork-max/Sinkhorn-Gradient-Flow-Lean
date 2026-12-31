module
public import SinkhornGradientFlow.Violation.Sample
public import SinkhornGradientFlow.Violation.BarrierEvent
public import SinkhornGradientFlow.Flow.SamplingEvent
public import SinkhornGradientFlow.Independent.InitialSteps
public import SinkhornGradientFlow.Independent.Dilation
public import SinkhornGradientFlow.Empirical.SelfSystem
public import SinkhornGradientFlow.Flow.JointReference

/-! # The particles are admissible

Manuscript, Appendix B, lines 15187–15201. The threshold for the sample sizes depends on `τ` and the probability, not on the target. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the bound of an integral as a bound of the Gaussian moment -/
theorem moment_of_integral {q : PTwo ℝ} {a C : ℝ} (hi : Integrable (fun x : ℝ => Real.exp (a * x ^ 2)) q.meas) (h : ∫ x, Real.exp (a * x ^ 2) ∂q.meas ≤ C) :
    GaussianMomentLE a C q.meas := by
  rw [GaussianMomentLE]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal h

/-- every measurable function is integrable for an empirical law -/
theorem integrable_empirical {N : ℕ} [NeZero N] (x : Fin N → ℝ) {f : ℝ → ℝ} (hf : Measurable f) : Integrable f (empirical x).meas := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_empirical x (by fun_prop)]
  exact ENNReal.mul_lt_top (by simp [NeZero.ne N, pos_iff_ne_zero]) (ENNReal.sum_lt_top.2 fun i _ => by simp)

/-- **l. 15187–15201, uniform in the target**: the particles are admissible at all times and for all steps with probability close to one. The threshold for the sample sizes
depends on `τ` and `δ`, not on the target or on `n`; the laws are in the rescaled positions -/
theorem sample_admissible (H₁ P₁ : ℕ) (hH : 43200 < H₁) (hP : H₁ + 100 < P₁) : ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ₀ : ℝ, 0 < κ₀ → κ₀ ≤ κ₁ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ K₀ : ℝ, ∀ τ : ℝ, 0 < τ → ∀ δ > 0, ∃ n₀ : ℕ, ∀ S : RankData, S.Valid → S.τ = τ → K₀ ≤ S.n → K₀ ≤ S.K → ∀ γ : PTwo ℝ, γ.meas = gaussianReal 0 1 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ξ ζ : ℕ → Ω → ℝ), IsSampling Pr γ S.p ξ ζ →
        ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
          Pr {w | ¬ ∀ h ∈ Ioc (0 : ℝ) 1, ∀ k : ℕ, S.AdmissibleEmp ρ κ₀ H₁ P₁ h
            (orbit (empirical fun i : Fin M => ζ i w / τ) (empirical fun i : Fin N => ξ i w / τ) h k).meas} ≤ ENNReal.ofReal δ := by
  obtain ⟨κ₁, k1, h1⟩ := population_admissible H₁ P₁ hH hP
  obtain ⟨κ₂, k2, h2⟩ := sample_step H₁ P₁ hH hP
  obtain ⟨c, C, a₀, C₀, hc, ha₀, hev⟩ := IterationText.sampling_event
  obtain ⟨N₀, hinit⟩ := SampleText.initial_steps
  obtain ⟨τ₀, ht₀, hbar⟩ := barrier_event one_pos (2 * H₁ + 100)
  refine ⟨min κ₁ κ₂, lt_min k1 k2, fun κ₀ k0 hk => ?_⟩
  obtain ⟨ρ₁, r1, h1⟩ := h1 κ₀ k0 (hk.trans (min_le_left _ _))
  obtain ⟨ρ₂, r2, h2⟩ := h2 κ₀ k0 (hk.trans (min_le_right _ _))
  refine ⟨min (min ρ₁ ρ₂) 1, by positivity, fun ρ r0 hr => ?_⟩
  have hr1 : ρ ≤ ρ₁ := hr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : ρ ≤ ρ₂ := hr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : ρ ≤ 1 := hr.trans (min_le_right _ _)
  obtain ⟨K₁, h1⟩ := eventually_big.1 (h1 ρ r0 hr1)
  obtain ⟨K₂, h2⟩ := eventually_big.1 ((h2 ρ r0 hr2 a₀ C₀ ha₀).and ((step_low' a₀ C₀ ha₀).and (QuantileText.data_of_tolerance a₀ C₀)))
  set K₀ : ℝ := max (max K₁ K₂) (max N₀ (max 1 (1 / τ₀))) with hK₀
  have q1 : K₁ ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  have q2 : K₂ ≤ K₀ := (le_max_right _ _).trans (le_max_left _ _)
  have q3 : N₀ ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have q4 : 1 ≤ K₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have q5 : 1 / τ₀ ≤ K₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have K0 : 0 < K₀ := by linarith
  refine ⟨K₀, fun τ hτ δ hδ => ?_⟩
  -- for large `τ` there are no data
  by_cases hsmall : τ ≤ 1 / K₀
  swap
  · refine ⟨0, fun S hS hSτ hn hK => ?_⟩
    exfalso; apply hsmall
    have hn' : (0 : ℝ) < S.n := lt_of_lt_of_le K0 hn
    rw [K, hSτ, le_div_iff₀ (by positivity)] at hK
    rw [le_div_iff₀ K0]
    nlinarith
  have t1 : τ ≤ 1 := hsmall.trans (by rw [div_le_one K0]; exact q4)
  have t2 : τ ≤ τ₀ := hsmall.trans (by rw [div_le_iff₀ K0]; rw [div_le_iff₀ ht₀] at q5; linarith)
  -- one tolerance for the finitely many `n`
  set Nm : ℕ := ⌈1 / (K₀ * τ)⌉₊
  have hη : ∃ η : ℝ, 0 < η ∧ ∀ n ≤ Nm, K₀ ≤ n → K₀ ≤ 1 / (n * τ) → ∀ S : RankData, S.Valid → S.τ = τ → S.n = n → ∀ Γ q₀ ν : PTwo ℝ,
      Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) → GaussianMomentLE (min c a₀ * τ ^ 2) (max C C₀) q₀.meas → GaussianMomentLE (min c a₀ * τ ^ 2) (max C C₀) ν.meas →
        wassersteinEDist 4 q₀.meas Γ.meas + wassersteinEDist 4 ν.meas S.P.meas ≤ ENNReal.ofReal η →
        ∀ h ∈ Ioc (0 : ℝ) 1, ∀ j ≤ firstTime τ, S.AdmissibleEmp ρ κ₀ H₁ P₁ h (orbit ν q₀ h j).meas := by
    have hone : ∀ n : ℕ, ∃ η : ℝ, 0 < η ∧ (K₀ ≤ n → K₀ ≤ 1 / (n * τ) → ∀ S : RankData, S.Valid → S.τ = τ → S.n = n → ∀ Γ q₀ ν : PTwo ℝ,
      Γ.meas = (gaussianReal 0 1).map (fun x => x / τ) → GaussianMomentLE (min c a₀ * τ ^ 2) (max C C₀) q₀.meas → GaussianMomentLE (min c a₀ * τ ^ 2) (max C C₀) ν.meas →
        wassersteinEDist 4 q₀.meas Γ.meas + wassersteinEDist 4 ν.meas S.P.meas ≤ ENNReal.ofReal η →
        ∀ h ∈ Ioc (0 : ℝ) 1, ∀ j ≤ firstTime τ, S.AdmissibleEmp ρ κ₀ H₁ P₁ h (orbit ν q₀ h j).meas) := by
      intro n
      by_cases hn : K₀ ≤ n ∧ K₀ ≤ 1 / (n * τ)
      swap
      · exact ⟨1, one_pos, fun a b => absurd ⟨a, b⟩ hn⟩
      obtain ⟨η, e0, e1⟩ := hinit τ n ρ κ₀ H₁ P₁ hτ (q3.trans hn.1) (q3.trans hn.2) r0 hr3 k0 (by omega) (by omega)
        (fun S hS hSτ hSn Γ hΓ h hh j _ => h1 S hS (by rw [hSn]; exact q1.trans hn.1) (by rw [K, hSn, hSτ]; exact q1.trans hn.2) Γ (by rw [hSτ]; exact hΓ) h hh j)
        (min c a₀ * τ ^ 2) (max C C₀) (by positivity)
      exact ⟨η, e0, fun _ _ => e1⟩
    choose η e0 e1 using hone
    refine ⟨(Finset.range (Nm + 1)).inf' ⟨0, by simp⟩ η, (Finset.lt_inf'_iff _).2 fun n _ => e0 n, fun n hn a b S hS hSτ hSn Γ q₀ ν hΓ m1 m2 hw => ?_⟩
    exact e1 n a b S hS hSτ hSn Γ q₀ ν hΓ m1 m2 (hw.trans (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ (by simp; omega))))
  obtain ⟨η, e0, hη⟩ := hη
  obtain ⟨n₁, hev⟩ := hev τ hτ t1 (1 / τ ^ 10) (min η (Real.exp (-(1 / τ ^ 40)))) (τ ^ 10) (by positivity) (by positivity) (δ / 2) (by positivity)
  obtain ⟨n₂, hbar⟩ := hbar τ hτ t2 (δ / 2) (by positivity)
  refine ⟨max n₁ n₂, fun S hS hSτ hn hK γ hγ Ω _ Pr _ ξ ζ hs N M _ _ hN hM => ?_⟩
  obtain ⟨Γ, hΓ⟩ := Dil.exists_scaled τ⁻¹ γ
  replace hΓ : IsRescaled τ γ Γ := hΓ.trans (by congr 1; funext x; rw [smul_eq_mul, div_eq_inv_mul])
  have hP' : IsRescaled τ S.p S.P := hSτ ▸ hS.rescaled
  have a1 := hev S.U S.p S.P γ Γ hS.target hP' hγ hΓ Ω Pr ξ ζ hs N M ((le_max_left _ _).trans hN) ((le_max_left _ _).trans hM)
  have a2 := hbar S.U S.p γ hS.target hγ Ω Pr ξ ζ hs N M ((le_max_right _ _).trans hN) ((le_max_right _ _).trans hM)
  have hsum : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine le_trans (le_trans (measure_mono ?_) (measure_union_le _ _)) ((add_le_add a1 a2).trans hsum.le)
  intro w hw
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨g1, g2⟩ := hcon
  rw [notMem_ofPred_iff, not_not] at g1 g2
  apply hw
  obtain ⟨g3, g4, g5, g6⟩ := g1
  set ν : PTwo ℝ := empirical fun i : Fin M => ζ i w / τ
  set q₀ : PTwo ℝ := empirical fun i : Fin N => ξ i w / τ
  obtain ⟨p1, p2, p3⟩ := h2 S hS (q2.trans hn) (q2.trans hK)
  have hΓ' : Γ.meas = (gaussianReal 0 1).map fun x => x / S.τ := by rw [hSτ, ← hγ]; exact hΓ
  have hn' : (0 : ℝ) < S.n := lt_of_lt_of_le K0 hn
  have i1 : 0 ≤ ∫ x, Real.exp (c * τ ^ 2 * x ^ 2) ∂q₀.meas := integral_nonneg fun _ => (Real.exp_pos _).le
  have i2 : 0 ≤ ∫ x, Real.exp (c * τ ^ 2 * x ^ 2) ∂ν.meas := integral_nonneg fun _ => (Real.exp_pos _).le
  have mq : GaussianMomentLE (c * τ ^ 2) C q₀.meas := moment_of_integral (integrable_empirical _ (by fun_prop)) (by linarith)
  have mν : GaussianMomentLE (c * τ ^ 2) C ν.meas := moment_of_integral (integrable_empirical _ (by fun_prop)) (by linarith)
  have gν : HasGaussianMoment ν.meas := mν.hasGaussianMoment (by positivity)
  have cl : ∀ h ∈ Icc (0 : ℝ) 1, ∀ j, CloseCross S a₀ C₀ (orbit ν q₀ h j) ν := fun h hh j => by
    refine .inr ⟨gν, by rw [hSτ]; exact g4 (fun _ => h) (fun _ => hh) j, ?_⟩
    rw [hSτ]
    exact fun x hx y hy => (g5 _ (g4 (fun _ => h) (fun _ => hh) j) x hx y hy).trans (min_le_right _ _)
  have hin : ∀ h ∈ Ioc (0 : ℝ) 1, ∀ j ≤ firstTime τ, S.AdmissibleEmp ρ κ₀ H₁ P₁ h (orbit ν q₀ h j).meas := by
    refine hη S.n ?_ hn (by rw [← hSτ]; exact hK) S hS hSτ rfl Γ q₀ ν (by rw [← hSτ]; exact hΓ') (mq.mono (by gcongr; exact min_le_left _ _) (le_max_left _ _))
      (mν.mono (by gcongr; exact min_le_left _ _) (le_max_left _ _)) ((le_self_add).trans (g6.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
    have : (S.n : ℝ) ≤ 1 / (K₀ * τ) := by
      rw [K, hSτ, le_div_iff₀ (by positivity)] at hK
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  intro h hh k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases le_or_gt k (firstTime τ) with hk | hk
  · exact hin h hh k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases le_or_gt h (1 / 2) with h4 | h4
  · have h5 := shortIntervals_low_iff.1 ((ih k (by omega)).1 h4)
    have h6 := p2 (orbit ν q₀ h k) ν (1 / 2) le_rfl (by norm_num) h5 (cl h ⟨hh.1.le, hh.2⟩ k) h ⟨hh.1.le, h4⟩
    exact ⟨fun _ => shortIntervals_low_iff.2 h6, fun h7 => absurd h4 (not_le.2 h7)⟩
  · have hd : Data S a₀ C₀ Γ q₀ ν h := p3 Γ q₀ ν h hΓ' ⟨h4.le, hh.2⟩ gν (cl h ⟨hh.1.le, hh.2⟩) (by
      rw [hSτ]; exact g6.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    refine p1 Γ q₀ ν h k hd (by rw [hSτ]; omega) (fun j hj => ih j (by omega)) ?_
    rw [hSτ]
    exact g2 h ⟨h4.le, hh.2⟩ k (by omega)

end RankData
end SGF
