module
public import SinkhornGradientFlow.Linear.Average
public import SinkhornGradientFlow.Strict.MomentCompact

/-! # Explicit optimal plans near the self plan

`a(x) c(y) dπ_{p,p}` is the optimal plan of its marginals `a (P c) p` and `c (P a) p`, and its conditional mean is
`B + ε ∇(P c)/(P c)`. These exact plans take the place of the second-order expansion (planexpand) (l. 5280–5400). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {a c : V → ℝ} {l M : ℝ}

/-- continuous functions with values in `[l, M]`, `l > 0` -/
def IsWeight (l M : ℝ) (c : V → ℝ) : Prop := 0 < l ∧ Continuous c ∧ ∀ x, l ≤ c x ∧ c x ≤ M

namespace IsWeight

theorem pos (h : IsWeight l M c) (x : V) : 0 < c x := h.1.trans_le (h.2.2 x).1
theorem norm_le (h : IsWeight l M c) (x : V) : ‖c x‖ ≤ M := by rw [Real.norm_of_nonneg (h.pos x).le]; exact (h.2.2 x).2

theorem memLp (h : IsWeight l M c) : MemLp c 2 p.meas := MemLp.of_bound h.2.1.aestronglyMeasurable M (ae_of_all _ h.norm_le)

theorem avg_mem (h : IsWeight l M c) (hG : HasGaussianMoment p.meas) (x : V) : l ≤ avg ε p c x ∧ avg ε p c x ≤ M := by
  have i := integrable_kern_mul (ε := ε) hG (h.memLp (p := p)) x
  have e : ∀ r : ℝ, ∫ y, kern ε p x y * r ∂p.meas = r := fun r => by rw [integral_mul_const, integral_kern, one_mul]
  constructor
  · rw [← e l]
    exact integral_mono ((integrable_kern ε p x).mul_const _) i fun y => mul_le_mul_of_nonneg_left (h.2.2 y).1 (kern_pos ε p x y).le
  · rw [← e M]
    exact integral_mono i ((integrable_kern ε p x).mul_const _) fun y => mul_le_mul_of_nonneg_left (h.2.2 y).2 (kern_pos ε p x y).le

theorem avg (h : IsWeight l M c) (hG : HasGaussianMoment p.meas) : IsWeight l M (avg ε p c) :=
  ⟨h.1, (contDiff_avg hG h.memLp).continuous, h.avg_mem hG⟩

theorem mul (h : IsWeight l M c) {l' M' : ℝ} (h' : IsWeight l' M' a) : IsWeight (l * l') (M * M') fun x => c x * a x :=
  ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1, fun x => ⟨mul_le_mul (h.2.2 x).1 (h'.2.2 x).1 h'.1.le (h.pos x).le,
    mul_le_mul (h.2.2 x).2 (h'.2.2 x).2 (h'.pos x).le ((h.pos x).le.trans (h.2.2 x).2)⟩⟩

end IsWeight

/-- a bounded density with mass one defines a law -/
theorem exists_law (h : IsWeight l M c) (h1 : ∫ x, c x ∂p.meas = 1) : ∃ q : PTwo V, q.meas = p.meas.withDensity fun x => ENNReal.ofReal (c x) := by
  have hi : Integrable c p.meas := h.memLp.integrable (by norm_num)
  have hP : IsProbabilityMeasure (p.meas.withDensity fun x => ENNReal.ofReal (c x)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (h.pos x).le), h1,
      ENNReal.ofReal_one]
  have hle : (p.meas.withDensity fun x => ENNReal.ofReal (c x)) ≤ ENNReal.ofReal M • p.meas := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (h.2.2 x).2)
  have hM : HasFiniteMoment 2 (p.meas.withDensity fun x => ENNReal.ofReal (c x)) :=
    hasFiniteMoment_iff_memLp_id.2 (p.memLp_id.of_measure_le_smul ENNReal.ofReal_ne_top hle)
  exact ⟨WassersteinSpace.mk ⟨_, hP⟩ hM, PTwo.meas_mk _ _⟩

/-- integrals against a law with a density -/
theorem integral_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : PTwo V} (hc : IsWeight l M c)
    (hq : q.meas = p.meas.withDensity fun x => ENNReal.ofReal (c x)) (F : V → E) : ∫ x, F x ∂q.meas = ∫ x, c x • F x ∂p.meas := by
  rw [hq, integral_withDensity_eq_integral_toReal_smul hc.2.1.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [(hc.pos _).le]

theorem lintegral_kern_mul (hc : IsWeight l M c) (hG : HasGaussianMoment p.meas) (x : V) :
    ∫⁻ y, ENNReal.ofReal (kern ε p x y * c y) ∂p.meas = ENNReal.ofReal (avg ε p c x) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_kern_mul hG hc.memLp x) (ae_of_all _ fun y => (mul_pos (kern_pos ε p x y) (hc.pos y)).le)).symm

variable {q ν : PTwo V}

/-- **the explicit pair of potentials** -/
theorem isDualPair_weighted (hG : HasGaussianMoment p.meas) (ha : IsWeight l M a) (hc : IsWeight l M c)
    (hq : q.meas = p.meas.withDensity fun x => ENNReal.ofReal (a x * avg ε p c x))
    (hν : ν.meas = p.meas.withDensity fun y => ENNReal.ofReal (c y * avg ε p a y)) :
    IsDualPair ε q ν (fun x => selfPot ε p x + ε.1 * Real.log (avg ε p c x)) (fun y => selfPot ε p y + ε.1 * Real.log (avg ε p a y)) := by
  have hε := ε.2
  have hPc := hc.avg (ε := ε) hG
  have hPa := ha.avg (ε := ε) hG
  have cPc := hPc.2.1.measurable
  have cPa := hPa.2.1.measurable
  have mg := (continuous_selfPot ε p).measurable
  have ma := ha.2.1.measurable
  have mc := hc.2.1.measurable
  refine ⟨by fun_prop, by fun_prop, ?_⟩
  -- the plan as a density with respect to `p ⊗ p`
  have e : (q.meas.prod ν.meas).withDensity (fun z : V × V => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ -
      (selfPot ε p z.1 + ε.1 * Real.log (avg ε p c z.1)) - (selfPot ε p z.2 + ε.1 * Real.log (avg ε p a z.2))) / ε.1))) =
      (p.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (a z.1 * (kern ε p z.1 z.2 * c z.2)) := by
    have hs1 : SFinite (p.meas.withDensity fun x => ENNReal.ofReal (a x * avg ε p c x)) := inferInstance
    rw [hq, hν, prod_withDensity (by fun_prop) (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    congr with z
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_pos (ha.pos _) (hPc.pos _)).le,
      ← ENNReal.ofReal_mul (mul_pos (mul_pos (ha.pos _) (hPc.pos _)) (mul_pos (hc.pos _) (hPa.pos _))).le]
    congr 1
    have h1 : Real.exp ((⟪z.1, z.2⟫ - (selfPot ε p z.1 + ε.1 * Real.log (avg ε p c z.1)) -
        (selfPot ε p z.2 + ε.1 * Real.log (avg ε p a z.2))) / ε.1) = kern ε p z.1 z.2 * ((avg ε p c z.1)⁻¹ * (avg ε p a z.2)⁻¹) := by
      rw [← Real.exp_log (hPc.pos z.1), ← Real.exp_log (hPa.pos z.2), ← Real.exp_neg, ← Real.exp_neg, kern, ← Real.exp_add, ← Real.exp_add,
        Real.log_exp, Real.log_exp]
      congr 1; field_simp; ring
    rw [h1]
    have h2 := (hPc.pos z.1).ne'
    have h3 := (hPa.pos z.2).ne'
    field_simp
  rw [e]
  have hkm : Measurable fun z : V × V => kern ε p z.1 z.2 := (continuous_kern ε p).measurable
  have hm : Measurable fun z : V × V => ENNReal.ofReal (a z.1 * (kern ε p z.1 z.2 * c z.2)) := by fun_prop
  have hk1 : ∀ x, Measurable (kern ε p x) := fun x => (continuous_kern_right ε p x).measurable
  constructor
  · ext s hs
    rw [Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs), hq, withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs),
      lintegral_prod _ (hm.indicator (measurable_fst hs)).aemeasurable, ← lintegral_indicator hs]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ s
    · simp only [indicator, mem_preimage, hx, if_true, ENNReal.ofReal_mul (ha.pos x).le]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_kern_mul hc hG]
    · simp [indicator, hx]
  · ext s hs
    rw [Measure.snd_apply hs, withDensity_apply _ (measurable_snd hs), hν, withDensity_apply _ hs, ← lintegral_indicator (measurable_snd hs),
      lintegral_prod_symm _ (hm.indicator (measurable_snd hs)).aemeasurable, ← lintegral_indicator hs]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ s
    · simp only [indicator, mem_preimage, hy, if_true]
      have h1 : ∀ x, ENNReal.ofReal (a x * (kern ε p x y * c y)) = ENNReal.ofReal (c y) * ENNReal.ofReal (kern ε p y x * a x) := fun x => by
        rw [← ENNReal.ofReal_mul (hc.pos y).le, kern_comm]; congr 1; ring
      simp only [h1]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_kern_mul ha hG, ENNReal.ofReal_mul (hc.pos y).le]
    · simp [indicator, hy]

/-- **the conditional mean of the explicit plan** -/
theorem condMean_weighted (hG : HasGaussianMoment p.meas) (ha : IsWeight l M a) (hc : IsWeight l M c)
    (hq : q.meas = p.meas.withDensity fun x => ENNReal.ofReal (a x * avg ε p c x))
    (hν : ν.meas = p.meas.withDensity fun y => ENNReal.ofReal (c y * avg ε p a y)) (x : V) :
    condMean ε q ν x = condMean ε p p x + (ε.1 / avg ε p c x) • gradient (avg ε p c) x := by
  have hε := ε.2
  have hPc := hc.avg (ε := ε) hG
  have hPa := ha.avg (ε := ε) hG
  have hw := hc.mul hPa
  have hx := hPc.pos x
  rw [(isDualPair_weighted hG ha hc hq hν).condMean_eq, rowLaw]
  set f : V → ℝ := fun y => (⟪x, y⟫ - (selfPot ε p y + ε.1 * Real.log (avg ε p a y))) / ε.1 with hf
  have e1 : ∀ y, (c y * avg ε p a y) * Real.exp (f y) = Real.exp (selfPot ε p x / ε.1) * (kern ε p x y * c y) := fun y => by
    have h1 : Real.exp (f y) = Real.exp ((⟪x, y⟫ - selfPot ε p y) / ε.1) * (avg ε p a y)⁻¹ := by
      have h0 : (avg ε p a y)⁻¹ = Real.exp (-Real.log (avg ε p a y)) := by rw [Real.exp_neg, Real.exp_log (hPa.pos y)]
      rw [h0, ← Real.exp_add]
      simp only [hf]
      congr 1; field_simp; ring
    have h2 := (hPa.pos y).ne'
    have h3 := (Real.exp_pos (selfPot ε p x / ε.1)).ne'
    rw [h1, kern_eq]; field_simp
  have e2 : ∫ y, Real.exp (f y) ∂ν.meas = Real.exp (selfPot ε p x / ε.1) * avg ε p c x := by
    rw [integral_law hw hν]
    simp only [smul_eq_mul, e1, integral_const_mul]; rfl
  have e3 : ∫ y, y ∂(ν.meas.tilted f) = (avg ε p c x)⁻¹ • ∫ y, (kern ε p x y * c y) • y ∂p.meas := by
    rw [integral_tilted, integral_law hw hν, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_smul, e2]
    congr 1
    rw [← mul_div_assoc, e1]
    have h3 := (Real.exp_pos (selfPot ε p x / ε.1)).ne'
    field_simp
  rw [e3]
  refine ext_inner_right ℝ fun v => ?_
  obtain ⟨i1, -⟩ := fderiv_avg (ε := ε) hG (hc.memLp (p := p)) x v
  have i2 : Integrable (fun y => (kern ε p x y * c y) • y) p.meas := by
    refine ((integrable_kern_smul_id ε p x).norm.const_mul M).mono' ?_ (ae_of_all _ fun y => ?_)
    · have := hc.2.1; fun_prop
    · rw [norm_smul, norm_mul, norm_smul, mul_right_comm, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hc.norm_le y) (by positivity)
  have e4 : ⟪∫ y, (kern ε p x y * c y) • y ∂p.meas, v⟫ = ∫ y, kern ε p x y * (c y * ⟪y, v⟫) ∂p.meas := by
    rw [real_inner_comm, ← integral_inner i2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [real_inner_smul_right, real_inner_comm v y, mul_assoc]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, gradient_avg_inner hG hc.memLp, e4]
  field_simp
  ring

end SGF.Lin
