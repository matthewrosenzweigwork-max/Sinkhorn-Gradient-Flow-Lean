module
public import SinkhornGradientFlow.Strict.TargetBounds
public import SinkhornGradientFlow.Flow.StationaryDensity
public import SinkhornGradientFlow.Flow.Limits
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-! # Entropy and total variation along trapped flows (Corollary 5.3, l. 6000–6030)

If most of the mass of `q_t` lies in `n` balls of radius `C e^{-ct}`, then `KL(q_t | p)` grows linearly. If the flow stays away from the
target, its distance to the target in total variation tends to one. The entropy bound uses the variational formula in place of Jensen's
inequality on `A_t` and its complement. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {p : PTwo V} {ε : Coeff}

/-- `p(A_t) ≤ n (L/2π)^{d/2} |B(0,1)| ρ^d` -/
theorem exists_mass_balls_le (hm : 0 < m) (hL : 0 < L) (n : ℕ) : ∃ D ≥ 0, ∀ p ∈ targetClass (V := V) ⊤ m L, ∀ (x : Fin n → V) (ρ : ℝ),
    0 ≤ ρ → p.meas.real (⋃ i, Metric.closedBall (x i) ρ) ≤ D * ρ ^ Module.finrank ℝ V := by
  set D₀ := (∫ z : V, Real.exp (-(L / 2) * ‖z‖ ^ 2))⁻¹ with hD
  have hD0 : 0 ≤ D₀ := inv_nonneg.2 (integral_nonneg fun _ => (Real.exp_pos _).le)
  set v₁ := volume.real (Metric.ball (0 : V) 1) with hv₁
  refine ⟨n * (D₀ * v₁), by positivity, fun p hp x ρ hρ => ?_⟩
  have h1 : ∀ i, p.meas.real (Metric.closedBall (x i) ρ) ≤ D₀ * v₁ * ρ ^ Module.finrank ℝ V := fun i => by
    have h2 := meas_le_volume_of_mem hm hL hp (Metric.closedBall (x i) ρ)
    rw [Measure.addHaar_closedBall volume _ hρ] at h2
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top Metric.isBounded_ball.measure_lt_top.ne)) h2).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD0, ENNReal.toReal_ofReal (by positivity)]
    change D₀ * (_ * v₁) = _
    ring
  calc _ ≤ ∑ i, p.meas.real (Metric.closedBall (x i) ρ) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin n, D₀ * v₁ * ρ ^ Module.finrank ℝ V := Finset.sum_le_sum fun i _ => h1 i
    _ = _ := by simp; ring

/-- linear growth of the entropy -/
theorem exists_entropy_growth [Nontrivial V] (hm : 0 < m) (hL : 0 < L) (n : ℕ) {η c C : ℝ} (hη : η < 1) (hc : 0 < c) (hC : 0 < C) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ p ∈ targetClass (V := V) ⊤ m L, ∀ (q : PTwo V) (t : ℝ), 0 ≤ t → ∀ x : Fin n → V,
      1 - η ≤ q.meas.real (⋃ i, Metric.closedBall (x i) (C * Real.exp (-c * t))) →
        ENNReal.ofReal (c' * t - C') ≤ InformationTheory.klDiv q.meas p.meas := by
  obtain ⟨D, hD, h1⟩ := exists_mass_balls_le (V := V) hm hL n
  have hd : (0 : ℝ) < Module.finrank ℝ V := Nat.cast_pos.2 Module.finrank_pos
  set d := Module.finrank ℝ V with hdd
  refine ⟨(1 - η) * (c * d), D * C ^ d + 1, mul_pos (by linarith) (by positivity), by positivity, fun p hp q t ht x hx => ?_⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_mul_measureReal_sub_le_klDiv
    (s := ⋃ i, Metric.closedBall (x i) (C * Real.exp (-c * t))) (c * d * t))
  have h2 := h1 p hp x (C * Real.exp (-c * t)) (by positivity)
  have h3 : (C * Real.exp (-c * t)) ^ d = C ^ d * Real.exp (-(c * d * t)) := by
    rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  have h4 : (Real.exp (c * d * t) - 1) * p.meas.real (⋃ i, Metric.closedBall (x i) (C * Real.exp (-c * t))) ≤ D * C ^ d := by
    have h5 : 0 ≤ p.meas.real (⋃ i, Metric.closedBall (x i) (C * Real.exp (-c * t))) := measureReal_nonneg
    calc _ ≤ Real.exp (c * d * t) * (D * (C ^ d * Real.exp (-(c * d * t)))) := by
          rw [h3] at h2
          nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (c * d * t)).le]
      _ = D * C ^ d * (Real.exp (c * d * t) * Real.exp (-(c * d * t))) := by ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h6 := mul_le_mul_of_nonneg_left hx (show 0 ≤ c * d * t by positivity)
  nlinarith

/-- the distance in total variation is at most one -/
theorem totalVariation_le_one (q p : PTwo V) (A : {A : Set V // MeasurableSet A}) : |q.meas.real A.1 - p.meas.real A.1| ≤ 1 := by
  have h1 : q.meas.real A.1 ≤ 1 := measureReal_le_one
  have h2 : p.meas.real A.1 ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ q.meas.real A.1 := measureReal_nonneg
  have h4 : 0 ≤ p.meas.real A.1 := measureReal_nonneg
  rw [abs_le]; constructor <;> linarith

/-- **the distance in total variation tends to one** if the flow is separated from the target by a cutoff function -/
theorem IsFlow.tendsto_totalVariation (hm : 0 < m) (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q)
    {φ : V → ℝ} (hφ : IsCutoff φ) {a₀ : ℝ} (ha₀ : 0 < a₀) (hgap : ∀ t ≥ 0, a₀ ≤ gap φ (q t) p) :
    Tendsto (fun t => ⨆ A : {A : Set V // MeasurableSet A}, |(q t).meas.real A.1 - p.meas.real A.1|) atTop (𝓝 1) := by
  have hp' := hp.hasGaussianMoment hm
  have : Nonempty {A : Set V // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  have hbd : ∀ t, BddAbove (range fun A : {A : Set V // MeasurableSet A} => |(q t).meas.real A.1 - p.meas.real A.1|) := fun t =>
    ⟨1, by rintro _ ⟨A, rfl⟩; exact totalVariation_le_one _ _ A⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun t => (ciSup_le (totalVariation_le_one _ _)).trans_lt ha⟩
  by_contra hcon
  obtain ⟨τ, hτ, h1⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually (eventually_ge_atTop 0))
  obtain ⟨s, -, σ, hσ, hs⟩ := (hq.isCompact_closure hp').tendsto_subseq (x := fun j => q (τ j))
    fun j => subset_closure (mem_image_of_mem q (h1 j).2)
  have hστ := hτ.comp hσ.tendsto_atTop
  have hst := hq.isStationary_of_mapClusterPt hm hp hp' (MapClusterPt.of_comp hστ hs.mapClusterPt)
  have hw : Tendsto (fun j => ((q (τ (σ j)) : PTwo V) : ProbabilityMeasure V)) atTop (𝓝 s) :=
    ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).tendsto s).comp hs
  -- the limit differs from the target
  have hne : s ≠ p := by
    rintro rfl
    obtain ⟨-, ⟨K, hK⟩, hφ1⟩ := hφ
    let F : BoundedContinuousFunction V ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ hK.continuous 1 fun x => by
      rw [Real.norm_of_nonneg (hφ1 x).1]; exact (hφ1 x).2
    have h2 := ((ProbabilityMeasure.continuous_integral F).tendsto _).comp hw
    have h3 : a₀ + ∫ x, φ x ∂s.meas ≤ ∫ x, φ x ∂s.meas := ge_of_tendsto' h2 fun j => by
      have := hgap _ (h1 (σ j)).2
      rw [gap] at this
      change _ ≤ ∫ x, φ x ∂(q (τ (σ j))).meas
      linarith
    linarith
  obtain ⟨S, hS, hS1, hS2⟩ := hst.mutuallySingular hm hp hne
  have hS3 : p.meas Sᶜ = 0 := by
    obtain ⟨U, -, -, hU⟩ := hp
    rw [hU] at *
    exact tilted_absolutelyContinuous _ _ hS2
  -- a compact set carrying most of `s`, and a neighborhood with little mass of `p`
  set θ := (1 - a) / 3 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hsS : s.meas Sᶜ = 1 := (prob_compl_eq_one_iff hS).2 hS1
  obtain ⟨K, hKS, hK, hKs⟩ := hS.compl.exists_lt_isCompact (μ := s.meas) (r := ENNReal.ofReal (1 - θ))
    (by rw [hsS]; exact ENNReal.ofReal_lt_one.2 (by linarith))
  obtain ⟨O, hKO, hO, hOp⟩ := K.exists_isOpen_lt_of_lt (μ := p.meas) (ENNReal.ofReal θ)
    (by rw [measure_mono_null hKS hS3]; exact ENNReal.ofReal_pos.2 hθ0)
  have h4 : ENNReal.ofReal (1 - θ) < liminf (fun j => (((q (τ (σ j)) : PTwo V) : ProbabilityMeasure V) : Measure V) O) atTop :=
    (hKs.trans_le (measure_mono hKO)).trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hO)
  obtain ⟨j, hj⟩ := (eventually_lt_of_lt_liminf h4).exists
  refine (h1 (σ j)).1 (lt_of_lt_of_le ?_ (le_ciSup (hbd (τ (σ j))) ⟨O, hO.measurableSet⟩))
  have h5 : 1 - θ ≤ (q (τ (σ j))).meas.real O := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hj.le
  have h6 : p.meas.real O ≤ θ := ENNReal.toReal_le_of_le_ofReal hθ0.le hOp.le
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end SGF
