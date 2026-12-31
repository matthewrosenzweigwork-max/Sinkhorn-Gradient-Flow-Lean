module
public import SinkhornGradientFlow.Background.ComplexSites
public import SinkhornGradientFlow.Background.ComplexFactors
public import SinkhornGradientFlow.Background.SiteSums

/-! # The density of the target at complex points

Support for the convergence on complex boxes (manuscript, Section 5.7, lines 7852 to 7868): the extension of the density of
`p_a` in the coordinate `w`, holomorphic where the extension of `ρ` does not vanish, and its limit. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {d : ℕ}

/-- a diagonal matrix at complex points -/
def scaleC (s : Fin d → ℝ) (z : CE d) : CE d := WithLp.toLp 2 fun i => (s i : ℂ) * z i

theorem scaleC_toC (s : Fin d → ℝ) (x : E d) : scaleC s (toC x) = toC (diagMap s x) := by
  ext i; simp [scaleC]

theorem differentiable_scaleC (s : Fin d → ℝ) : Differentiable ℂ (scaleC s) :=
  (differentiable_piLp 2).2 fun i => by simp only [scaleC]; fun_prop

/-- the extension of `backDens` for a diagonal matrix -/
def backDensC (s : Fin d → ℝ) (𝒰 ℋ : CE d → ℂ) (w : CE d) : ℂ :=
  gaussC w * Complex.exp ((∑ i, scaleC s w i ^ 2) / 2) * (𝒰 w * ℋ (scaleC s w))

theorem cexp_sum_toC (x : E d) : Complex.exp ((∑ i, toC x i ^ 2) / 2) = (Real.exp (‖x‖ ^ 2 / 2) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, toC_apply]
  push_cast; rfl

variable {𝓛 : Submodule ℤ (E d)} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ}
namespace ArraySpec

/-- the extension of the density `pd` -/
def pdC (D : ArraySpec (E d) 𝓛 κ N) (s : Fin d → ℝ) (a : ℝ) (X : Fin N × 𝓛 → E d) (w : CE d) : ℂ :=
  gaussConst (E d) * gaussC w * Complex.exp ((∑ i, scaleC s w i ^ 2) / 2) *
    (D.cXC a X w * D.κXC a X (scaleC s w) * (D.ρtC a X (scaleC s w) / D.ρXC a X (scaleC s w)))

variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {D : ArraySpec (E d) 𝓛 κ N} {s : Fin d → ℝ} (hA : D.A = diagMap s)

include hA in
theorem pdC_toC (a : ℝ) (X : Fin N × 𝓛 → E d) (x : E d) : D.pdC s a X (toC x) = (D.pd a X x : ℝ) := by
  rw [pdC, pd, scaleC_toC, cexp_sum_toC, gaussC_toC, cXC_toC, κXC_toC, ρtC_toC, ρXC_toC, hA]; push_cast; ring

variable (hD : D.OK) {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] [L.NeBot] {a : ι → ℝ}
  (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → E d} (hX : ∀ᶠ i in L, D.IsMotion (a i) (X i))

omit [L.IsCountablyGenerated] [L.NeBot] in
include hD ha in
/-- the extension is holomorphic where `ρ` does not vanish -/
theorem differentiableOn_pdC : ∀ᶠ i in L, DifferentiableOn ℂ (D.pdC s (a i) (X i))
    {w | D.ρXC (a i) (X i) (scaleC s w) ≠ 0} := by
  filter_upwards [differentiable_factors hD ha (X := X)] with i hi w hw
  have hs := differentiable_scaleC s
  have h1 := differentiable_gaussC (d := d)
  have h2 : DifferentiableAt ℂ (fun w => D.κXC (a i) (X i) (scaleC s w)) w := (hi.2.comp hs) w
  have h3 : DifferentiableAt ℂ (fun w => D.ρtC (a i) (X i) (scaleC s w)) w :=
    ((D.differentiable_ρtC (a i) (X i)).comp hs) w
  have h4 : DifferentiableAt ℂ (fun w => D.ρXC (a i) (X i) (scaleC s w)) w :=
    ((D.differentiable_ρXC (a i) (X i)).comp hs) w
  have h5 : DifferentiableAt ℂ (fun w => Complex.exp ((∑ i, scaleC s w i ^ 2) / 2)) w := by fun_prop
  have h6 : DifferentiableAt ℂ (fun w => D.ρtC (a i) (X i) (scaleC s w) / D.ρXC (a i) (X i) (scaleC s w)) w := by
    fun_prop (disch := exact hw)
  have h7 := hi.1 w
  have h8 := h1 w
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold pdC
  fun_prop

variable {𝒰 ℋ : CE d → ℂ} (h𝒰 : Differentiable ℂ 𝒰) (hℋ : Differentiable ℂ ℋ) (h𝒰u : ∀ w, 𝒰 (toC w) = (D.u w : ℝ))
  (hℋu : ∀ w, ℋ (toC w) = (heat 1 D.u w : ℝ))

include hD ha hX h𝒰 hℋ h𝒰u hℋu in
omit [L.IsCountablyGenerated] [L.NeBot] in
/-- the band-limited factors converge along moving points -/
theorem tendsto_factorsC (z₀ : CE d) : Tendsto (fun q : ι × CE d => D.cXC (a q.1) (X q.1) q.2) (L ×ˢ 𝓝 z₀) (𝓝 (𝒰 z₀)) ∧
    Tendsto (fun q : ι × CE d => D.κXC (a q.1) (X q.1) q.2) (L ×ˢ 𝓝 z₀) (𝓝 (ℋ z₀)) := by
  have hb : ∀ᶠ z in 𝓝 z₀, ‖z‖ < ‖z₀‖ + 1 := continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have key : ∀ δ > 0, ∀ᶠ q in L ×ˢ 𝓝 z₀, ‖D.cXC (a q.1) (X q.1) q.2 - 𝒰 q.2‖ ≤ δ ∧
      ‖D.κXC (a q.1) (X q.1) q.2 - ℋ q.2‖ ≤ δ := fun δ hδ => by
    filter_upwards [tendsto_fst.eventually (factorsC_close hD ha hX h𝒰 hℋ h𝒰u hℋu (R := ‖z₀‖ + 1) (by positivity) hδ),
      tendsto_snd.eventually hb] with q h1 h2
    exact h1 q.2 h2.le
  constructor
  · have h1 : Tendsto (fun q : ι × CE d => D.cXC (a q.1) (X q.1) q.2 - 𝒰 q.2) (L ×ˢ 𝓝 z₀) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [key _ (half_pos hδ)] with q hq
      rw [dist_zero_right]; exact hq.1.trans_lt (half_lt_self hδ)
    have h2 := h1.add ((h𝒰.continuous.tendsto z₀).comp tendsto_snd)
    rw [zero_add] at h2
    exact h2.congr fun q => sub_add_cancel _ _
  · have h1 : Tendsto (fun q : ι × CE d => D.κXC (a q.1) (X q.1) q.2 - ℋ q.2) (L ×ˢ 𝓝 z₀) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [key _ (half_pos hδ)] with q hq
      rw [dist_zero_right]; exact hq.2.trans_lt (half_lt_self hδ)
    have h2 := h1.add ((hℋ.continuous.tendsto z₀).comp tendsto_snd)
    rw [zero_add] at h2
    exact h2.congr fun q => sub_add_cancel _ _

include hD ha hX h𝒰 hℋ h𝒰u hℋu in
/-- the extension of the density tends to the extension of the background density where `H u` does not vanish -/
theorem tendsto_pdC {z₀ : CE d} (h0 : ℋ (scaleC s z₀) ≠ 0) :
    Tendsto (fun q : ι × CE d => D.pdC s (a q.1) (X q.1) q.2) (L ×ˢ 𝓝 z₀)
      (𝓝 (gaussConst (E d) * backDensC s 𝒰 ℋ z₀)) := by
  have hs := (differentiable_scaleC s).continuous
  have hg := (differentiable_gaussC (d := d)).continuous
  have h1 := (tendsto_factorsC hD ha hX h𝒰 hℋ h𝒰u hℋu z₀).1
  have h2 := tendsto_prod_comp (F := fun i => D.κXC (a i) (X i)) (t := z₀) hs
    (tendsto_factorsC hD ha hX h𝒰 hℋ h𝒰u hℋu (scaleC s z₀)).2
  have h3 := tendsto_prod_comp (F := fun i => D.ρXC (a i) (X i)) (t := z₀) hs
    (tendsto_ρXC hD ha hX hℋ hℋu (scaleC s z₀))
  have h4 := tendsto_prod_comp (F := fun i z => D.ρtC (a i) (X i) z - D.ρXC (a i) (X i) z) (t := z₀) hs
    (tendsto_ρtC_sub hD ha hX (scaleC s z₀))
  have h5 : Tendsto (fun q : ι × CE d => D.ρtC (a q.1) (X q.1) (scaleC s q.2) / D.ρXC (a q.1) (X q.1) (scaleC s q.2))
      (L ×ˢ 𝓝 z₀) (𝓝 1) := by
    have h6 := (h4.add h3).div h3 h0
    rw [zero_add, div_self h0] at h6
    exact h6.congr fun q => by rw [Pi.div_apply, sub_add_cancel]
  have h6 : Tendsto (fun q : ι × CE d => (gaussConst (E d) : ℂ) * gaussC q.2 *
      Complex.exp ((∑ i, scaleC s q.2 i ^ 2) / 2)) (L ×ˢ 𝓝 z₀)
        (𝓝 (gaussConst (E d) * gaussC z₀ * Complex.exp ((∑ i, scaleC s z₀ i ^ 2) / 2))) := by
    have h7 : Continuous fun z : CE d => (gaussConst (E d) : ℂ) * gaussC z *
      Complex.exp ((∑ i, scaleC s z i ^ 2) / 2) := by fun_prop
    exact (h7.tendsto z₀).comp tendsto_snd
  have h7 := h6.mul ((h1.mul h2).mul h5)
  have e : (gaussConst (E d) : ℂ) * backDensC s 𝒰 ℋ z₀ = gaussConst (E d) * gaussC z₀ *
      Complex.exp ((∑ i, scaleC s z₀ i ^ 2) / 2) * (𝒰 z₀ * ℋ (scaleC s z₀) * 1) := by unfold backDensC; ring
  rw [e]; exact h7

include hD ha hX in
omit [L.NeBot] in
/-- the limit of the normalising constants -/
theorem tendsto_Zn {K : ℝ} (hK : 0 < K) {T : E d →L[ℝ] E d} {b : PTwo (E d)}
    (hb : b.meas = (volume.withDensity fun w => ENNReal.ofReal (K * backDens D.A D.u w)).map T) :
    Tendsto (fun i => D.Zn (a i) (X i)) L (𝓝 (gaussConst (E d) * K⁻¹)) := by
  have hα : 0 < (1 - D.α ^ 2) / 2 := by nlinarith [hD.α_nonneg, hD.α_lt_one]
  have h2 := tendsto_sum_wt hD ha hX (f := fun _ => 1) continuous_const (C := 1) (q := 0) hα (by simp)
  have hc := continuous_backDens hD
  have h0 : ∀ z, 0 ≤ K * backDens D.A D.u z := fun z => (mul_pos hK (backDens_pos hD z)).le
  have h3 : ENNReal.ofReal K * ∫⁻ z, ENNReal.ofReal (backDens D.A D.u z) = 1 := by
    have h4 := measure_univ (μ := b.meas)
    rw [hb, Measure.map_apply T.continuous.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h4
    rw [← lintegral_const_mul _ (by fun_prop), ← h4]
    exact lintegral_congr fun z => (ENNReal.ofReal_mul hK.le).symm
  have h5 : ∫ z, backDens D.A D.u z * 1 = K⁻¹ := by
    simp only [mul_one]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (backDens_pos hD z).le) hc.aestronglyMeasurable]
    have h6 := congrArg ENNReal.toReal h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le, ENNReal.toReal_one] at h6
    exact eq_inv_of_mul_eq_one_right h6
  rw [h5] at h2
  refine h2.congr fun i => ?_
  rw [Zn]; simp
end ArraySpec
end SGF
