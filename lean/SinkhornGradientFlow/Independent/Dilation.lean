module
public import Mathlib
public import SinkhornGradientFlow.Plans.SelfFactor
public import SinkhornGradientFlow.Plans.Payoff
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Plans.DualPair
public import SinkhornGradientFlow.Flow.Realize
public import SinkhornGradientFlow.Flow.LabelPlan

/-!
# The dilation rule (F11)

Under `x ↦ l x` with `ε' = l² ε`, distances scale by `l`, the divergence by `l²`, and the optimal
plan, conditional means, velocity and stationarity are transported.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Dil

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma withDensity_map' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {T : α → β} (hT : Measurable T) {d : β → ℝ≥0∞} (hd : Measurable d) :
    (μ.map T).withDensity d = (μ.withDensity (d ∘ T)).map T := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hT hs, withDensity_apply _ (hT hs),
    setLIntegral_map hs hd hT]
  rfl

lemma tilted_map' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {T : α → β} (hT : Measurable T) {f : β → ℝ} (hf : Measurable f) :
    (μ.map T).tilted f = (μ.tilted (f ∘ T)).map T := by
  have e : ∫ x, Real.exp (f x) ∂(μ.map T) = ∫ x, Real.exp ((f ∘ T) x) ∂μ :=
    integral_map hT.aemeasurable hf.exp.aestronglyMeasurable
  rw [Measure.tilted, Measure.tilted, e, withDensity_map' _ hT (hf.exp.div_const _).ennreal_ofReal]
  rfl

lemma measurable_smul_l (l : ℝ) : Measurable fun x : V => l • x := (continuous_const_smul l).measurable

lemma exists_scaled (l : ℝ) (q : PTwo V) : ∃ q' : PTwo V, q'.meas = q.meas.map fun x => l • x := by
  have h : MemLp (fun x : V => l • x) 2 q.meas := q.memLp_id.const_smul l
  refine ⟨lawOf (h.toLp _), ?_⟩
  rw [lawOf_meas, Measure.map_congr h.coeFn_toLp]

lemma dist_le_scaled {l : ℝ} (hl : 0 ≤ l) {q ν q' ν' : PTwo V}
    (hq : q'.meas = q.meas.map fun x => l • x) (hν : ν'.meas = ν.meas.map fun x => l • x) :
    dist q' ν' ≤ l * dist q ν := by
  obtain ⟨π, hπ, X, Y, -, -, -, hX, hY, hd⟩ := exists_isCoupling_norm_eq_dist q ν
  have key : ∀ (Z : Lp V 2 π) (r r' : PTwo V), lawOf Z = r →
      (r'.meas = r.meas.map fun x => l • x) → lawOf (l • Z) = r' := by
    intro Z r r' hZ hr
    refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
    change (lawOf (l • Z)).meas = r'.meas
    rw [lawOf_meas, hr, ← hZ, lawOf_meas, Measure.map_map (measurable_smul_l l)
      (Lp.stronglyMeasurable Z).measurable]
    exact Measure.map_congr (Lp.coeFn_smul l Z)
  have h := dist_lawOf_le (l • X) (l • Y)
  rwa [key X q q' hX hq, key Y ν ν' hY hν, ← smul_sub, norm_smul, Real.norm_of_nonneg hl, hd] at h

lemma scaled_back {l : ℝ} (hl : l ≠ 0) {q q' : PTwo V} (hq : q'.meas = q.meas.map fun x => l • x) :
    q.meas = q'.meas.map fun x => l⁻¹ • x := by
  rw [hq, Measure.map_map (measurable_smul_l _) (measurable_smul_l _)]
  have : ((fun x : V => l⁻¹ • x) ∘ fun x => l • x) = id := by
    funext x; simp [inv_smul_smul₀ hl]
  rw [this, Measure.map_id]

lemma dist_scaled {l : ℝ} (hl : 0 < l) {q ν q' ν' : PTwo V}
    (hq : q'.meas = q.meas.map fun x => l • x) (hν : ν'.meas = ν.meas.map fun x => l • x) :
    dist q' ν' = l * dist q ν := by
  refine le_antisymm (dist_le_scaled hl.le hq hν) ?_
  have h := dist_le_scaled (inv_nonneg.2 hl.le) (scaled_back hl.ne' hq) (scaled_back hl.ne' hν)
  have := mul_le_mul_of_nonneg_left h hl.le
  rwa [mul_inv_cancel_left₀ hl.ne'] at this

section
variable {l : ℝ} {ε ε' : Coeff} {q ν q' ν' : PTwo V} {f g : V → ℝ}

/-- the potentials of the dilated problem -/
def pot (l : ℝ) (f : V → ℝ) (x : V) : ℝ := l ^ 2 * f (l⁻¹ • x)

lemma measurable_pot (hf : Measurable f) : Measurable (pot l f) :=
  (hf.comp (measurable_smul_l _)).const_mul _

lemma exponent_scaled (hl : l ≠ 0) (hε : ε'.1 = l ^ 2 * ε.1) (x y : V) :
    (⟪l • x, l • y⟫ - pot l f (l • x) - pot l g (l • y)) / ε'.1 = (⟪x, y⟫ - f x - g y) / ε.1 := by
  have h := ε.2.ne'
  simp only [pot, inv_smul_smul₀ hl, real_inner_smul_left, real_inner_smul_right, hε]
  field_simp

lemma coupling_scaled (hl : l ≠ 0) (hε : ε'.1 = l ^ 2 * ε.1)
    (hq : q'.meas = q.meas.map fun x => l • x) (hν : ν'.meas = ν.meas.map fun x => l • x)
    (h : IsDualPair ε q ν f g) :
    ((q'.meas.prod ν'.meas).withDensity fun z =>
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - pot l f z.1 - pot l g z.2) / ε'.1)))
      = ((q.meas.prod ν.meas).withDensity fun z =>
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1))).map
          (Prod.map (fun x => l • x) fun x => l • x) := by
  have hd : Measurable fun z : V × V =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - pot l f z.1 - pot l g z.2) / ε'.1)) := by
    have := measurable_pot (l := l) h.measurable_left
    have := measurable_pot (l := l) h.measurable_right
    fun_prop
  rw [hq, hν, Measure.map_prod_map _ _ (measurable_smul_l l) (measurable_smul_l l),
    withDensity_map' _ ((measurable_smul_l l).prodMap (measurable_smul_l l)) hd]
  congr 2
  funext z
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, exponent_scaled hl hε]

lemma dualPair_scaled (hl : l ≠ 0) (hε : ε'.1 = l ^ 2 * ε.1)
    (hq : q'.meas = q.meas.map fun x => l • x) (hν : ν'.meas = ν.meas.map fun x => l • x)
    (h : IsDualPair ε q ν f g) : IsDualPair ε' q' ν' (pot l f) (pot l g) := by
  refine ⟨measurable_pot h.measurable_left, measurable_pot h.measurable_right, ?_⟩
  rw [coupling_scaled hl hε hq hν h]
  have T := (measurable_smul_l (V := V) l).prodMap (measurable_smul_l (V := V) l)
  have m : ∀ (π : Measure (V × V)) (pr : V × V → V) (hpr : Measurable pr),
      (∀ z, pr (Prod.map (fun x => l • x) (fun x => l • x) z) = l • pr z) →
      (π.map (Prod.map (fun x => l • x) fun x => l • x)).map pr
        = (π.map pr).map fun x => l • x := by
    intro π pr hpr e
    rw [Measure.map_map hpr T, Measure.map_map (measurable_smul_l l) hpr]
    exact congrArg (fun F => π.map F) (funext e)
  exact ⟨(m _ Prod.fst measurable_fst fun _ => rfl).trans
      ((congrArg (Measure.map fun x => l • x) h.isCoupling.fst_eq).trans hq.symm),
    (m _ Prod.snd measurable_snd fun _ => rfl).trans
      ((congrArg (Measure.map fun x => l • x) h.isCoupling.snd_eq).trans hν.symm)⟩

lemma optimalPlan_scaled (hl : l ≠ 0) (hε : ε'.1 = l ^ 2 * ε.1)
    (hq : q'.meas = q.meas.map fun x => l • x) (hν : ν'.meas = ν.meas.map fun x => l • x) :
    optimalPlan ε' q' ν' = (optimalPlan ε q ν).map fun z => (l • z.1, l • z.2) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  rw [(dualPair_scaled hl hε hq hν h).optimalPlan_eq, h.optimalPlan_eq,
    coupling_scaled hl hε hq hν h]
  rfl

lemma integral_pot (hl : l ≠ 0) (hq : q'.meas = q.meas.map fun x => l • x) (hf : Measurable f) :
    ∫ x, pot l f x ∂q'.meas = l ^ 2 * ∫ x, f x ∂q.meas := by
  rw [hq, integral_map (measurable_smul_l l).aemeasurable
    (measurable_pot hf).aestronglyMeasurable]
  simp only [pot, inv_smul_smul₀ hl, integral_const_mul]

lemma payoff_scaled (hl : l ≠ 0) (hε : ε'.1 = l ^ 2 * ε.1)
    (hq : q'.meas = q.meas.map fun x => l • x) (hν : ν'.meas = ν.meas.map fun x => l • x) :
    payoff ε' q' ν' = l ^ 2 * payoff ε q ν := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  rw [(payoff_spec ε' q' ν').1 _ _ (dualPair_scaled hl hε hq hν h), (payoff_spec ε q ν).1 f g h,
    integral_pot hl hq h.measurable_left, integral_pot hl hν h.measurable_right, mul_add]

lemma condMean_scaled (hl : l ≠ 0) (hε : ε'.1 = l ^ 2 * ε.1)
    (hq : q'.meas = q.meas.map fun x => l • x) (hν : ν'.meas = ν.meas.map fun x => l • x) (x : V) :
    condMean ε' q' ν' (l • x) = l • condMean ε q ν x := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  rw [(dualPair_scaled hl hε hq hν h).condMean_eq, h.condMean_eq]
  have hm : Measurable fun y : V => (⟪l • x, y⟫ - pot l g y) / ε'.1 := by
    have := measurable_pot (l := l) h.measurable_right
    fun_prop
  have e : ((fun y : V => (⟪l • x, y⟫ - pot l g y) / ε'.1) ∘ fun y => l • y)
      = fun y => (⟪x, y⟫ - g y) / ε.1 := by
    funext y
    have h0 := ε.2.ne'
    simp only [Function.comp_apply, pot, inv_smul_smul₀ hl, real_inner_smul_left,
      real_inner_smul_right, hε]
    field_simp
  rw [rowLaw, rowLaw, hν, tilted_map' _ (measurable_smul_l l) hm, e,
    integral_map (measurable_smul_l l).aemeasurable (by fun_prop), integral_smul]

lemma support_scaled (hl : l ≠ 0) (hq : q'.meas = q.meas.map fun x => l • x) {x : V}
    (hx : x ∈ q.meas.support) : l • x ∈ q'.meas.support := by
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro U hU
  have h1 : (fun y : V => l • y) ⁻¹' U ∈ 𝓝 x := (continuous_const_smul l).continuousAt hU
  refine (hx _ h1).trans_le ?_
  rw [hq]
  exact Measure.le_map_apply (measurable_smul_l l).aemeasurable U

end

theorem dilation_aux {l : ℝ} (hl : 0 < l) {ε ε' : Coeff} (hε : ε'.1 = l ^ 2 * ε.1) :
    (∀ q : PTwo V, ∃ q' : PTwo V, q'.meas = q.meas.map fun x => l • x) ∧
    ∀ q ν q' ν' : PTwo V, (q'.meas = q.meas.map fun x => l • x) → (ν'.meas = ν.meas.map fun x => l • x) →
      dist q' ν' = l * dist q ν ∧ sinkhornDiv ε' q' ν' = l ^ 2 * sinkhornDiv ε q ν ∧
      (optimalPlan ε' q' ν' = (optimalPlan ε q ν).map fun z => (l • z.1, l • z.2)) ∧
      (∀ x, condMean ε' q' ν' (l • x) = l • condMean ε q ν x) ∧
      (∀ x, velocity ε' q' ν' (l • x) = l • velocity ε q ν x) ∧
      (IsStationary ε' q' ν' ↔ IsStationary ε q ν) := by
  refine ⟨exists_scaled l, fun q ν q' ν' hq hν => ?_⟩
  have vel : ∀ x, velocity ε' q' ν' (l • x) = l • velocity ε q ν x := fun x => by
    simp only [velocity, condMean_scaled hl.ne' hε hq hν, condMean_scaled hl.ne' hε hq hq,
      smul_sub]
  refine ⟨dist_scaled hl hq hν, ?_, optimalPlan_scaled hl.ne' hε hq hν,
    condMean_scaled hl.ne' hε hq hν, vel, ?_, ?_⟩
  · simp only [sinkhornDiv_eq_payoff, payoff_scaled hl.ne' hε hq hq,
      payoff_scaled hl.ne' hε hν hν, payoff_scaled hl.ne' hε hq hν]
    ring
  · intro h x hx
    have := h _ (support_scaled hl.ne' hq hx)
    rw [vel] at this
    exact (smul_eq_zero.1 this).resolve_left hl.ne'
  · intro h x hx
    have hx' := support_scaled (inv_ne_zero hl.ne') (scaled_back hl.ne' hq) hx
    have := vel (l⁻¹ • x)
    rwa [smul_inv_smul₀ hl.ne', h _ hx', smul_zero] at this

end SGF.Dil
