module
public import SinkhornGradientFlow.Defs.Basic

/-! # Couplings given by a density

General facts on couplings of the form `F · (μ ⊗ ν)` and `e^{φ(x) + ψ(y) - c(x,y)} (μ ⊗ ν)` on arbitrary
measurable spaces: the rows and columns of the density have integral one, limits of sums `φₙ(x) + ψₙ(y)` are again
sums, and the potentials of a coupling are integrable whenever `0 ≤ c ∈ L¹(μ ⊗ ν)`. These replace the citation
for (gibbs) in Section 3.1 of the manuscript (line 2430). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- the rows of the density of a coupling have mass one -/
theorem ae_lintegral_row_eq_one {F : X × Y → ℝ≥0∞} (hF : Measurable F)
    (h : IsCoupling ((μ.prod ν).withDensity F) μ ν) : ∀ᵐ x ∂μ, ∫⁻ y, F (x, y) ∂ν = 1 := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := μ) (g := fun _ => 1) hF.lintegral_prod_right'
    measurable_const fun s hs _ => ?_
  have := h.measure_prod_univ hs
  rw [withDensity_apply _ (hs.prod .univ), ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hF.aemeasurable] at this
  simpa using this

/-- the density of a coupling after exchanging the two factors -/
theorem isCoupling_withDensity_swap {F : X × Y → ℝ≥0∞} (hF : Measurable F)
    (h : IsCoupling ((μ.prod ν).withDensity F) μ ν) :
    IsCoupling ((ν.prod μ).withDensity fun z => F z.swap) ν μ := by
  have hs := h.swap
  have : ((μ.prod ν).withDensity F).map Prod.swap = (ν.prod μ).withDensity fun z => F z.swap := by
    ext s hs
    rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs), withDensity_apply _ hs,
      ← Measure.prod_swap (μ := ν) (ν := μ), setLIntegral_map (measurable_swap hs) hF measurable_swap]
    congr 1
  rwa [this] at hs

theorem ae_lintegral_col_eq_one {F : X × Y → ℝ≥0∞} (hF : Measurable F)
    (h : IsCoupling ((μ.prod ν).withDensity F) μ ν) : ∀ᵐ y ∂ν, ∫⁻ x, F (x, y) ∂μ = 1 :=
  ae_lintegral_row_eq_one (F := fun z => F z.swap) (hF.comp measurable_swap) (isCoupling_withDensity_swap hF h)

/-- an almost everywhere limit of sums of functions of one variable is such a sum -/
theorem exists_add_of_tendsto_add {φ : ℕ → X → ℝ} {ψ : ℕ → Y → ℝ} {h : X × Y → ℝ}
    (hφ : ∀ n, Measurable (φ n)) (hψ : ∀ n, Measurable (ψ n))
    (hlim : ∀ᵐ z ∂μ.prod ν, Tendsto (fun n => φ n z.1 + ψ n z.2) atTop (𝓝 (h z))) :
    ∃ (φ' : X → ℝ) (ψ' : Y → ℝ), Measurable φ' ∧ Measurable ψ' ∧ ∀ᵐ z ∂μ.prod ν, h z = φ' z.1 + ψ' z.2 := by
  have h' := Measure.ae_ae_of_ae_prod hlim
  obtain ⟨x₀, hx₀⟩ := h'.exists
  obtain ⟨ψ', hψ', hψl⟩ := measurable_limit_of_tendsto_metrizable_ae (μ := ν) (L := atTop)
    (f := fun n y => φ n x₀ + ψ n y) (fun n => ((hψ n).const_add _).aemeasurable) (hx₀.mono fun y hy => ⟨_, hy⟩)
  have hφe : ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n => φ n x - φ n x₀) atTop (𝓝 l) := by
    filter_upwards [h'] with x hx
    obtain ⟨y, hy, hy'⟩ := (hx.and hψl).exists
    exact ⟨_, (hy.sub hy').congr fun n => by ring⟩
  obtain ⟨φ', hφ', hφl⟩ := measurable_limit_of_tendsto_metrizable_ae (μ := μ) (L := atTop)
    (f := fun n x => φ n x - φ n x₀) (fun n => ((hφ n).sub_const _).aemeasurable) hφe
  refine ⟨φ', ψ', hφ', hψ', ?_⟩
  filter_upwards [hlim, Measure.quasiMeasurePreserving_fst.ae hφl, Measure.quasiMeasurePreserving_snd.ae hψl]
    with z h1 h2 h3
  exact tendsto_nhds_unique h1 ((h2.add h3).congr fun n => by ring)

section density
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D f : Ω → ℝ}

theorem integrable_withDensity_ofReal_iff (hD : Measurable D) (h0 : ∀ z, 0 ≤ D z) :
    Integrable f (P.withDensity fun z => ENNReal.ofReal (D z)) ↔ Integrable (fun z => D z * f z) P := by
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  simp [h0]

theorem integral_withDensity_ofReal (hD : Measurable D) (h0 : ∀ z, 0 ≤ D z) :
    ∫ z, f z ∂(P.withDensity fun z => ENNReal.ofReal (D z)) = ∫ z, D z * f z ∂P := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  simp [h0]

end density

section potentials
variable {φ : X → ℝ} {ψ : Y → ℝ} {c : X × Y → ℝ}

/-- upper bound for one potential of a coupling, in terms of the mean of the cost over the other variable -/
theorem exists_ae_potential_le (hφ : Measurable φ) (hψ : Measurable ψ) (hc : Measurable c) (hc0 : ∀ z, 0 ≤ c z)
    (hci : Integrable c (μ.prod ν))
    (h : IsCoupling ((μ.prod ν).withDensity fun z => ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 - c z))) μ ν) :
    ∃ K : ℝ, ∀ᵐ x ∂μ, φ x ≤ K + 2 * ∫ y, c (x, y) ∂ν := by
  -- a set of mass at least one half on which `ψ` is bounded below
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) < ν.real {y | -(k : ℝ) ≤ ψ y} := by
    have hU : (⋃ k : ℕ, {y | -(k : ℝ) ≤ ψ y}) = univ := by
      refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (-ψ y)
      exact ⟨k, show -(k : ℝ) ≤ ψ y by linarith⟩
    have hT := tendsto_measure_iUnion_atTop (μ := ν) (s := fun k : ℕ => {y | -(k : ℝ) ≤ ψ y})
      fun a b hab y (hy : -(a : ℝ) ≤ ψ y) => show -(b : ℝ) ≤ ψ y from le_trans (by simpa using hab) hy
    rw [hU, measure_univ] at hT
    have hT' : Tendsto (fun k : ℕ => ν.real {y | -(k : ℝ) ≤ ψ y}) atTop (𝓝 1) :=
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hT
    exact (hT'.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  set G := {y | -(k : ℝ) ≤ ψ y} with hG
  have hGm : MeasurableSet G := measurableSet_le measurable_const hψ
  refine ⟨k + 1, ?_⟩
  filter_upwards [ae_lintegral_row_eq_one (by fun_prop) h, hci.prod_right_ae] with x hx hcx
  by_contra! hlt
  have hci0 : 0 ≤ ∫ y, c (x, y) ∂ν := integral_nonneg fun y => hc0 _
  -- on `G` the exponent is at least `φ x - k - c`
  have hint : Integrable (fun y => Real.exp (φ x + ψ y - c (x, y))) ν := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact hx ▸ ENNReal.one_lt_top
  have h1 : ∫ y, Real.exp (φ x + ψ y - c (x, y)) ∂ν = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) (by fun_prop), hx]; rfl
  have h2 : ∫ y in G, (1 + (φ x - k - c (x, y))) ∂ν ≤ ∫ y in G, Real.exp (φ x + ψ y - c (x, y)) ∂ν := by
    refine setIntegral_mono_on ((integrable_const (1 : ℝ)).add ((integrable_const (φ x - k)).sub hcx)).integrableOn hint.integrableOn hGm
      fun y (hy : -(k : ℝ) ≤ ψ y) => ?_
    have := Real.add_one_le_exp (φ x + ψ y - c (x, y))
    linarith
  have h3 : ∫ y in G, Real.exp (φ x + ψ y - c (x, y)) ∂ν ≤ 1 :=
    h1 ▸ setIntegral_le_integral hint (ae_of_all _ fun y => (Real.exp_pos _).le)
  have h4 : ∫ y in G, (1 + (φ x - k - c (x, y))) ∂ν = ν.real G * (1 + (φ x - k)) - ∫ y in G, c (x, y) ∂ν := by
    rw [show (fun y => 1 + (φ x - k - c (x, y))) = fun y => (1 + (φ x - k)) - c (x, y) by ext; ring,
      integral_sub (integrable_const _) hcx.integrableOn]
    simp
  have h5 : ∫ y in G, c (x, y) ∂ν ≤ ∫ y, c (x, y) ∂ν :=
    setIntegral_le_integral hcx (ae_of_all _ fun y => hc0 _)
  nlinarith

/-- **Integrability of the potentials.** If `e^{φ(x) + ψ(y) - c(x,y)} (μ ⊗ ν)` is a coupling of `μ` and `ν` and
`0 ≤ c ∈ L¹(μ ⊗ ν)`, then `φ ∈ L¹(μ)` and `ψ ∈ L¹(ν)`. -/
theorem integrable_potentials (hφ : Measurable φ) (hψ : Measurable ψ) (hc : Measurable c) (hc0 : ∀ z, 0 ≤ c z)
    (hci : Integrable c (μ.prod ν))
    (h : IsCoupling ((μ.prod ν).withDensity fun z => ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 - c z))) μ ν) :
    Integrable φ μ ∧ Integrable ψ ν := by
  obtain ⟨K, hK⟩ := exists_ae_potential_le hφ hψ hc hc0 hci h
  have h' : IsCoupling ((ν.prod μ).withDensity fun z =>
      ENNReal.ofReal (Real.exp (ψ z.1 + φ z.2 - c z.swap))) ν μ := by
    convert isCoupling_withDensity_swap (by fun_prop) h using 6 with z
    simp [add_comm]
  obtain ⟨L, hL⟩ := exists_ae_potential_le hψ hφ (hc.comp measurable_swap) (fun z => hc0 _) hci.swap h'
  set F := fun z : X × Y => ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 - c z)) with hF
  have hFm : Measurable F := by fun_prop
  set π := (μ.prod ν).withDensity F
  -- the negative part of `φ + ψ` is integrable against the coupling
  have hN : Integrable (fun z : X × Y => max (-(φ z.1 + ψ z.2)) 0) π := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z : X × Y => le_max_right (-(φ z.1 + ψ z.2)) 0),
      lintegral_withDensity_eq_lintegral_mul _ hFm (by fun_prop)]
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun z => ?_) (by simp)
    simp only [hF, Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_one]
    rcases le_total (-(φ z.1 + ψ z.2)) 0 with h0 | h0
    · rw [max_eq_right h0]; simp
    · rw [max_eq_left h0]
      set t := -(φ z.1 + ψ z.2)
      have h1 : Real.exp (φ z.1 + ψ z.2 - c z) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith [hc0 z])
      have h2 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      calc _ ≤ Real.exp (-t) * Real.exp t := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
  have hU : Integrable (fun x => K + 2 * ∫ y, c (x, y) ∂ν) μ :=
    (integrable_const _).add (hci.integral_prod_left.const_mul 2)
  have hW : Integrable (fun y => L + 2 * ∫ x, c (x, y) ∂μ) ν :=
    (integrable_const _).add (hci.integral_prod_right.const_mul 2)
  have hB := (hN.add (h.integrable_comp_fst hU.abs)).add (h.integrable_comp_snd hW.abs)
  have hbd : ∀ᵐ z ∂π, ‖φ z.1‖ ≤ max (-(φ z.1 + ψ z.2)) 0 + |K + 2 * ∫ y, c (z.1, y) ∂ν| +
        |L + 2 * ∫ x, c (x, z.2) ∂μ| ∧ ‖ψ z.2‖ ≤ max (-(φ z.1 + ψ z.2)) 0 + |K + 2 * ∫ y, c (z.1, y) ∂ν| +
        |L + 2 * ∫ x, c (x, z.2) ∂μ| := by
    filter_upwards [h.measurePreserving_fst.quasiMeasurePreserving.ae hK,
      h.measurePreserving_snd.quasiMeasurePreserving.ae hL] with z h1 h2
    simp only [Function.comp_def, Prod.swap_prod_mk] at h2
    have h3 := le_max_left (-(φ z.1 + ψ z.2)) 0
    have h4 := le_max_right (-(φ z.1 + ψ z.2)) 0
    have h5 := le_abs_self (K + 2 * ∫ y, c (z.1, y) ∂ν)
    have h6 := le_abs_self (L + 2 * ∫ x, c (x, z.2) ∂μ)
    have h7 := abs_nonneg (K + 2 * ∫ y, c (z.1, y) ∂ν)
    have h8 := abs_nonneg (L + 2 * ∫ x, c (x, z.2) ∂μ)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  exact ⟨(h.measurePreserving_fst.integrable_comp hφ.aestronglyMeasurable).1
      (hB.mono' (hφ.comp measurable_fst).aestronglyMeasurable (hbd.mono fun z hz => hz.1)),
    (h.measurePreserving_snd.integrable_comp hψ.aestronglyMeasurable).1
      (hB.mono' (hψ.comp measurable_snd).aestronglyMeasurable (hbd.mono fun z hz => hz.2))⟩

end potentials
end SGF
