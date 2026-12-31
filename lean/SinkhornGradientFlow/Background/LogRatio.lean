module
public import SinkhornGradientFlow.Background.LogFactor
public import SinkhornGradientFlow.Background.BackgroundDensity

/-! # The log ratio of the second law to the background

Support for Proposition 5.5 (manuscript, Section 5.4, line 6640): `p = e^v b` with `v` smooth, and `v` tends to zero with
all derivatives. The normalising constant is controlled by the total mass: `p` and `b` are probability measures. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛]

/-- two probability measures with a density close to a constant: the constant is close to one -/
theorem abs_log_const_le {p b : Measure V} [IsProbabilityMeasure p] [IsProbabilityMeasure b] {c η : ℝ} {f : V → ℝ}
    (h : p = b.withDensity fun x => ENNReal.ofReal (Real.exp (c + f x))) (hf : ∀ x, |f x| ≤ η) : |c| ≤ η := by
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (c + f x)) ∂b = 1 := by
    have := measure_univ (μ := p)
    rwa [h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  refine abs_le.2 ⟨?_, ?_⟩
  · by_contra hc
    have h2 : ∫⁻ x, ENNReal.ofReal (Real.exp (c + f x)) ∂b ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (c + η)) ∂b :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hf x)).2]))
    rw [h1, lintegral_const, measure_univ, mul_one, ENNReal.one_le_ofReal, Real.one_le_exp_iff] at h2
    linarith
  · by_contra hc
    have h2 : ∫⁻ _, ENNReal.ofReal (Real.exp (c - η)) ∂b ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (c + f x)) ∂b :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hf x)).1]))
    rw [h1, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_le_one, Real.exp_le_one_iff] at h2
    linarith

namespace ArraySpec
variable {D : ArraySpec V 𝓛 κ N}

/-- the log ratio -/
def logV (D : ArraySpec V 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → V) (K : ℝ) (T' : V →L[ℝ] V) (x : V) : ℝ :=
  Real.log (gaussConst V / (K * D.Zn a X)) + D.logL a X (T' x)

section one
variable {a : ℝ} {X : Fin N × 𝓛 → V} (hD : D.OK) (hg : D.Good a) (hX : D.IsMotion a X) {ε : Coeff} {T T' : V →L[ℝ] V}
  (hT : ∀ z w, ⟪T z, T w⟫ = ε.1 * ⟪D.A z, w⟫) (hTT' : ∀ x, T' (T x) = x) {K : ℝ} (hK : 0 < K)

include hD hg hX hT in
theorem ρt_pos (y : V) : 0 < D.ρt a X y :=
  Finset.sum_pos (fun j _ => mul_pos (mul_pos (mass_pos hD hg.pos _)
    (div_pos (u_pos hD _) (ratio_pos hD hg hX hT _))) (gauss_pos _)) (sites_nonempty hD hg hX)

include hD hg hX hT hTT' hK in
/-- the density of `p` in terms of the one of `b` -/
theorem pd_eq (w : V) : D.pd a X w / D.Zn a X = K * backDens D.A D.u w * Real.exp (D.logV a X K T' (T w)) := by
  have := hD.finite
  have hcu := hD.cu_pos
  have hu := analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier
  have h1 := u_pos hD w
  have h2 : 0 < heat 1 D.u (D.A w) := hcu.trans_le (heat_mem_Icc hu.1.continuous hD.cu_le hD.le_U _).1
  have h3 := (half_pos hcu).trans_le (hg.bounds X hX w).1.1
  have h4 := (half_pos hcu).trans_le (hg.bounds X hX (D.A w)).2.1
  have h5 := ρX_pos hD hg hX (D.A w)
  have h6 := ρt_pos hD hg hX hT (D.A w)
  have h7 := Zn_pos hD hg hX
  have h8 := gaussConst_pos (V := V)
  rw [logV, logL, hTT', Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
    Real.exp_log (by positivity), Real.exp_log (by positivity), Real.exp_log (by positivity), pd, backDens]
  field_simp

include hD hg hX hT hTT' hK in
/-- `p = e^v b` -/
theorem meas_eq_logV {p b : PTwo V}
    (hp : p.meas = (volume.withDensity fun w => ENNReal.ofReal (D.pd a X w / D.Zn a X)).map T)
    (hb : b.meas = (volume.withDensity fun w => ENNReal.ofReal (K * backDens D.A D.u w)).map T)
    (hL : ContDiff ℝ ∞ (D.logL a X)) :
    p.meas = b.meas.withDensity fun x => ENNReal.ofReal (Real.exp (D.logV a X K T' x)) := by
  have := hD.finite
  have hu := analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier
  have hLc := hL.continuous
  have hVc : Continuous (D.logV a X K T') := continuous_const.add (hLc.comp T'.continuous)
  have hB : Continuous (backDens D.A D.u) := by
    have h1 := hu.1.continuous
    have h2 := hu.2.continuous
    have := continuous_gauss (V := V)
    unfold backDens; fun_prop
  have h0 : ∀ w, 0 ≤ K * backDens D.A D.u w := fun w => by
    have h1 := u_pos hD w
    have h2 : 0 < heat 1 D.u (D.A w) := hD.cu_pos.trans_le (heat_mem_Icc hu.1.continuous hD.cu_le hD.le_U _).1
    have h3 := gauss_pos w
    unfold backDens; positivity
  rw [hp, hb, withDensity_map_eq T.continuous.measurable (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 2
  funext w
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (h0 w), pd_eq hD hg hX hT hTT' hK]
end one

section family
variable (hD : D.OK) {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → V}
  (hX : ∀ᶠ i in L, D.IsMotion (a i) (X i)) {ε : Coeff} {T T' : V →L[ℝ] V}
  (hT : ∀ z w, ⟪T z, T w⟫ = ε.1 * ⟪D.A z, w⟫) (hTT' : ∀ x, T' (T x) = x) {K : ℝ} (hK : 0 < K)

include hD ha hX hT hTT' hK in
/-- the log ratios are smooth and tend to zero with all derivatives -/
theorem logV_small {p : ι → PTwo V} {b : PTwo V}
    (hp : ∀ᶠ i in L, (p i).meas = (volume.withDensity fun w => ENNReal.ofReal (D.pd (a i) (X i) w / D.Zn (a i) (X i))).map T)
    (hb : b.meas = (volume.withDensity fun w => ENNReal.ofReal (K * backDens D.A D.u w)).map T) :
    (∀ᶠ i in L, HasLogRatio (p i) b (D.logV (a i) (X i) K T')) ∧ SmallJets L fun i => D.logV (a i) (X i) K T' := by
  obtain ⟨h1, h2⟩ := smallJets_logL hD ha hX
  have hgood := (ha.eventually (eventually_good hD)).and hX
  have h3 : ∀ᶠ i in L, HasLogRatio (p i) b (D.logV (a i) (X i) K T') := by
    filter_upwards [h1, hgood, hp] with i g1 g2 g3
    exact ⟨contDiff_const.add (g1.comp T'.contDiff), meas_eq_logV hD g2.1 g2.2 hT hTT' hK g3 hb g1⟩
  refine ⟨h3, ?_⟩
  have h4 : SmallJets L fun i (_ : V) => Real.log (gaussConst V / (K * D.Zn (a i) (X i))) := fun n δ hδ => by
    filter_upwards [h3, h2 0 δ hδ] with i g1 g2 y j _
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact abs_log_const_le (p := (p i).meas) (b := b.meas) g1.2 fun x => (g2 (T' x)).abs_le
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simpa using hδ.le
  exact h4.add (h2.comp_clm h1 T') (.of_forall fun _ => contDiff_const) (h1.mono fun i h => h.comp T'.contDiff)
end family
end ArraySpec
end SGF
