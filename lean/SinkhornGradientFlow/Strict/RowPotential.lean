module
public import SinkhornGradientFlow.Strict.Labels
public import SinkhornGradientFlow.Plans.SelfFactor
public import SinkhornGradientFlow.Plans.BasePoint

/-! # The potential of the velocity field of a fixed law

For a dual pair `(f,g)` of `(q,ν)` the function `F(x) = ε log ∫ e^{(x·y - g(y))/ε} dν(y)` has gradient `B_{q,ν}`, and the
sums of these functions bound the costs of other laws from one side. This gives the comparison of `D𝒱(z)` with the
derivatives of `V_{s,p}`; manuscript l. 5584–5600. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q ν : PTwo V} {f g : V → ℝ}

/-- `F(x) = ε log ∫ e^{(x·y - g(y))/ε} dν(y)` -/
def rowPotential (ε : Coeff) (ν : PTwo V) (g : V → ℝ) (x : V) : ℝ :=
  ε.1 * Real.log (∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas)

theorem measurable_rowPotential (ε : Coeff) (ν : PTwo V) (hg : Measurable g) : Measurable (rowPotential ε ν g) :=
  (measurable_rowMass ε ν hg).log.const_mul _

theorem rowMass_pos (x : V) (h : Integrable (fun y => Real.exp ((⟪x, y⟫ - g y) / ε.1)) ν.meas) :
    0 < ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas := integral_exp_pos h

theorem exp_rowPotential {x : V} (h : Integrable (fun y => Real.exp ((⟪x, y⟫ - g y) / ε.1)) ν.meas) :
    Real.exp (rowPotential ε ν g x / ε.1) = ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas := by
  rw [rowPotential, mul_div_cancel_left₀ _ ε.2.ne', Real.exp_log (rowMass_pos x h)]

/-- the extension agrees with the potential almost everywhere -/
theorem IsDualPair.rowPotential_ae_eq (h : IsDualPair ε q ν f g) : rowPotential ε ν g =ᵐ[q.meas] f := by
  filter_upwards [h.ae_exp_eq] with x hx
  rw [rowPotential, hx.2, Real.log_exp, mul_div_cancel₀ _ ε.2.ne']

/-- `B(x)` is a supporting slope of `F` -/
theorem IsDualPair.inner_condMean_le (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (X Z : V) :
    ⟪Z - X, condMean ε q ν X⟫ ≤ rowPotential ε ν g Z - rowPotential ε ν g X := by
  have hε := ε.2
  have hX := h.rowFinite hν X
  have hZ := h.rowFinite hν Z
  have hP : IsProbabilityMeasure (rowLaw ε ν g X) := isProbabilityMeasure_tilted hX.1
  have i1 : Integrable (fun y : V => y) (rowLaw ε ν g X) := by
    refine (integrable_norm_iff aestronglyMeasurable_id).1 ((integrable_tilted_iff hX.1 _).2 ?_)
    refine hX.2.congr (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul, id, mul_comm]
  set m := ⟪Z - X, condMean ε q ν X⟫ / ε.1 with hm
  have e1 : ∀ y, Real.exp ((⟪Z, y⟫ - g y) / ε.1) = Real.exp ((⟪X, y⟫ - g y) / ε.1) * Real.exp (⟪Z - X, y⟫ / ε.1) := fun y => by
    rw [← Real.exp_add, inner_sub_left]; congr 1; ring
  have i2 : Integrable (fun y => Real.exp (⟪Z - X, y⟫ / ε.1)) (rowLaw ε ν g X) := by
    refine (integrable_tilted_iff hX.1 _).2 (hZ.1.congr (ae_of_all _ fun y => ?_))
    simp only [e1, smul_eq_mul]
  have e2 : ∫ y, Real.exp (⟪Z - X, y⟫ / ε.1) ∂(rowLaw ε ν g X) =
      (∫ y, Real.exp ((⟪Z, y⟫ - g y) / ε.1) ∂ν.meas) / ∫ y, Real.exp ((⟪X, y⟫ - g y) / ε.1) ∂ν.meas := by
    rw [rowLaw, integral_tilted, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [e1, smul_eq_mul]; ring
  have i3 : Integrable (fun y => ⟪Z - X, y⟫ / ε.1) (rowLaw ε ν g X) := (i1.const_inner _).div_const _
  have e3 : ∫ y, ⟪Z - X, y⟫ / ε.1 ∂(rowLaw ε ν g X) = m := by
    rw [integral_div, integral_inner i1, ← h.condMean_eq]
  have h1 : Real.exp m ≤ ∫ y, Real.exp (⟪Z - X, y⟫ / ε.1) ∂(rowLaw ε ν g X) := by
    rw [← e3]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _) i3 i2
  rw [e2] at h1
  have h4 := Real.log_le_log (Real.exp_pos m) h1
  rw [Real.log_exp, Real.log_div (rowMass_pos Z hZ.1).ne' (rowMass_pos X hX.1).ne', hm, div_le_iff₀ hε] at h4
  rw [rowPotential, rowPotential]
  linarith

theorem IsDualPair.hasFDerivAt_rowPotential (h : IsDualPair ε q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : V) :
    HasFDerivAt (rowPotential ε ν g) (innerSL ℝ (condMean ε q ν x)) x :=
  hasFDerivAt_of_supporting (h.inner_condMean_le hν) (SGF.analyticOnNhd_condMean ε hν x (mem_univ x)).continuousAt

/-- the dual bound without the marginal equations -/
theorem payoff_le_of_integrable {φ ψ : V → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) (iφ : Integrable φ q.meas)
    (iψ : Integrable ψ ν.meas)
    (iw : Integrable (fun z : V × V => Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε.1)) (q.meas.prod ν.meas)) :
    payoff ε q ν ≤ ∫ x, φ x ∂q.meas + ∫ y, ψ y ∂ν.meas +
      ε.1 * (∫ z, Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε.1) ∂(q.meas.prod ν.meas) - 1) := by
  have hε := ε.2
  have mφ := hφ
  have mψ := hψ
  obtain ⟨f', g', h⟩ := exists_isDualPair ε q ν
  have mf' := h.measurable_left
  have mg' := h.measurable_right
  set P := q.meas.prod ν.meas
  set u : V × V → ℝ := fun z => (⟪z.1, z.2⟫ - f' z.1 - g' z.2) / ε.1 with hu
  set w : V × V → ℝ := fun z => (⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε.1 with hw
  have hum : Measurable fun z => Real.exp (u z) := by fun_prop
  have hu0 : ∀ z, 0 ≤ Real.exp (u z) := fun z => (Real.exp_pos _).le
  have hp := h.isCoupling.isProbabilityMeasure
  have iu : Integrable (fun z => Real.exp (u z)) P := by
    simpa using (integrable_withDensity_ofReal_iff (P := P) hum hu0 (f := fun _ => 1)).1 (integrable_const _)
  have eu : ∫ z, Real.exp (u z) ∂P = 1 := by
    have := integral_withDensity_ofReal (P := P) hum hu0 (f := fun _ => 1)
    simpa using this.symm
  have hπ := h.isCoupling
  have i1 := hπ.integrable_comp_fst (iφ.sub h.integrable.1)
  have i2 := hπ.integrable_comp_snd (iψ.sub h.integrable.2)
  have i3 := (integrable_withDensity_ofReal_iff (P := P) hum hu0).1 ((i1.add i2).div_const ε.1)
  have e3 := integral_withDensity_ofReal (P := P) hum hu0
    (f := fun z => ((φ - f') z.1 + (ψ - g') z.2) / ε.1)
  rw [integral_div, integral_add i1 i2, hπ.integral_comp_fst (iφ.sub h.integrable.1).1,
    hπ.integral_comp_snd (iψ.sub h.integrable.2).1, integral_sub' iφ h.integrable.1,
    integral_sub' iψ h.integrable.2] at e3
  have key : ∫ z, (Real.exp (u z) - Real.exp (w z)) ∂P ≤
      ∫ z, Real.exp (u z) * (((φ - f') z.1 + (ψ - g') z.2) / ε.1) ∂P := by
    refine integral_mono (iu.sub iw) i3 fun z => ?_
    have h1 : ((φ - f') z.1 + (ψ - g') z.2) / ε.1 = u z - w z := by
      simp only [hu, hw, Pi.sub_apply]; ring
    simp only [h1]
    have h2 : Real.exp (w z) = Real.exp (u z) * Real.exp (w z - u z) := by rw [← Real.exp_add]; ring_nf
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w z - u z)) (hu0 z)
    rw [← h2] at h3
    linarith
  rw [integral_sub iu iw, eu, ← e3, le_div_iff₀ hε] at key
  rw [(payoff_spec ε q ν).1 f' g' h]
  linarith

/-- the double integral of `K` against two self factors is at most one -/
theorem IsDualPair.integrable_and_integral_exp_le_one (hf : IsDualPair ε q q f f) (hg : IsDualPair ε ν ν g g) :
    Integrable (fun z : V × V => Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1)) (q.meas.prod ν.meas) ∧
      ∫ z, Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1) ∂(q.meas.prod ν.meas) ≤ 1 := by
  have mf := hf.measurable_left
  have mg := hg.measurable_left
  have hI := lintegral_dualDensity_mul ε q ν mf mg (F := fun _ => 1) measurable_const
  simp only [mul_one] at hI
  have hI1 : ∫⁻ x, ∫⁻ y, gaussK ε x y ∂(selfFactor ε ν g) ∂(selfFactor ε q f) ≤ 1 := by
    rw [← lintegral_gaussConv_mul_self]
    have h1 := lintegral_mul_sq_le (P := (volume : Measure V)) (F := gaussConv ε (selfFactor ε q f))
      (G := gaussConv ε (selfFactor ε ν g)) (by fun_prop) (by fun_prop)
    rw [hf.lintegral_gaussConv_sq, hg.lintegral_gaussConv_sq, mul_one] at h1
    exact (pow_le_one_iff two_ne_zero).1 h1
  have h2 : ∀ z : V × V, 0 ≤ Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1) := fun z => (Real.exp_pos _).le
  refine ⟨⟨by fun_prop, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h2), hI]
    exact hI1.trans_lt ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h2) (by fun_prop), hI]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hI1)

variable {n : ℕ} {a : Weights n} {p : PTwo V}

theorem integrable_discrete (a : Weights n) (u : Fin n → V) (F : V → ℝ) : Integrable F (discrete a u).meas := by
  rw [discrete_meas, weightedPoints]
  exact integrable_finsetSum_measure.2 fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral_discrete (a : Weights n) (u : Fin n → V) (F : V → ℝ) :
    ∫ x, F x ∂(discrete a u).meas = ∑ i, a.1 i * F (u i) := by
  rw [discrete_meas, weightedPoints,
    integral_finsetSum_measure fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (a.2.1 i), smul_eq_mul]

/-- one potential of a fixed pair bounds the payoff of a finite law and `ν` -/
theorem payoff_discrete_le (hg : Measurable g) (ig : Integrable g ν.meas)
    (hR : ∀ x, Integrable (fun y => Real.exp ((⟪x, y⟫ - g y) / ε.1)) ν.meas) (a : Weights n) (u : Fin n → V) :
    payoff ε (discrete a u) ν ≤ ∑ i, a.1 i * rowPotential ε ν g (u i) + ∫ y, g y ∂ν.meas := by
  have hF := measurable_rowPotential ε ν hg
  have hr : ∀ x, Integrable (fun y => Real.exp ((⟪x, y⟫ - rowPotential ε ν g x - g y) / ε.1)) ν.meas ∧
      ∫ y, Real.exp ((⟪x, y⟫ - rowPotential ε ν g x - g y) / ε.1) ∂ν.meas = 1 := fun x => by
    have e : ∀ y, Real.exp ((⟪x, y⟫ - rowPotential ε ν g x - g y) / ε.1) =
        (Real.exp (rowPotential ε ν g x / ε.1))⁻¹ * Real.exp ((⟪x, y⟫ - g y) / ε.1) := fun y => by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    simp only [e]
    refine ⟨(hR x).const_mul _, ?_⟩
    rw [integral_const_mul, exp_rowPotential (hR x), inv_mul_cancel₀ (rowMass_pos x (hR x)).ne']
  have i1 : Integrable (fun z : V × V => Real.exp ((⟪z.1, z.2⟫ - rowPotential ε ν g z.1 - g z.2) / ε.1))
      ((discrete a u).meas.prod ν.meas) :=
    (integrable_prod_iff (by fun_prop)).2 ⟨ae_of_all _ fun x => (hr x).1, integrable_discrete a u _⟩
  have h1 := payoff_le_of_integrable hF hg (integrable_discrete a u _) ig i1
  rw [integral_prod _ i1] at h1
  simp only [(hr _).2, integral_discrete] at h1
  simpa [a.2.2] using h1

/-- the potential of the self plan of `ν` bounds the self payoff of a finite law from below -/
theorem IsDualPair.le_payoff_discrete_self (hg : IsDualPair ε ν ν g g) (a : Weights n) (u : Fin n → V) :
    ∑ i, a.1 i * rowPotential ε ν g (u i) ≤ payoff ε (discrete a u) (discrete a u) / 2 := by
  have hε := ε.2
  obtain ⟨f, hf⟩ := exists_isDualPair_self ε (discrete a u)
  obtain ⟨h1, h2⟩ := hf.integrable_and_integral_exp_le_one hg
  rw [integral_prod _ h1, integral_discrete] at h2
  have h3 : ∀ i, 1 + (rowPotential ε ν g (u i) - f (u i)) / ε.1 ≤
      ∫ y, Real.exp ((⟪u i, y⟫ - f (u i) - g y) / ε.1) ∂ν.meas := fun i => by
    have e : ∀ y, Real.exp ((⟪u i, y⟫ - f (u i) - g y) / ε.1) =
        Real.exp (-f (u i) / ε.1) * Real.exp ((⟪u i, y⟫ - g y) / ε.1) := fun y => by
      rw [← Real.exp_add]; congr 1; ring
    simp only [e]
    rw [integral_const_mul, ← exp_rowPotential (hg.rowFinite (.inr rfl) (u i)).1, ← Real.exp_add]
    have := Real.add_one_le_exp (-f (u i) / ε.1 + rowPotential ε ν g (u i) / ε.1)
    refine le_trans (le_of_eq ?_) this
    ring
  have h4 := (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h3 i) (a.2.1 i)).trans h2
  have h5 : ∑ i, a.1 i * (1 + (rowPotential ε ν g (u i) - f (u i)) / ε.1) =
      1 + (∑ i, a.1 i * rowPotential ε ν g (u i) - ∑ i, a.1 i * f (u i)) / ε.1 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    simp only [mul_add, mul_one, Finset.sum_add_distrib, a.2.2]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h5] at h4
  have h6 : (∑ i, a.1 i * rowPotential ε ν g (u i) - ∑ i, a.1 i * f (u i)) / ε.1 ≤ 0 := by linarith
  have h7 := (div_le_iff₀ hε).1 h6
  rw [(payoff_spec ε _ _).1 f f hf, integral_discrete]
  linarith

end SGF
