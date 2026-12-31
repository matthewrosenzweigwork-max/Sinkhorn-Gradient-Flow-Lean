module
public import SinkhornGradientFlow.Linear.SelfKernel
import SinkhornGradientFlow.Flow.Support

/-! # An upper bound for the change of the self payoff

Manuscript, Section 7.3, lines 9106–9145. The new self plan is lifted to the old positions and compared with the
exponential tilt of the old conditional laws. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q q' : PTwo V}

/-- Gibbs' inequality against a density of mass at most one -/
theorem integral_sub_nonneg_of_mass_le {Ω : Type*} [MeasurableSpace Ω] {l₁ l₂ : Measure Ω} [IsProbabilityMeasure l₁]
    [IsProbabilityMeasure l₂] {s s' : Ω × Ω → ℝ} (hs : Measurable s) (h : IsCoupling (expPlan l₁ l₂ s) l₁ l₂)
    (i : Integrable (fun z => Real.exp (s' z)) (l₁.prod l₂)) (h1 : ∫ z, Real.exp (s' z) ∂(l₁.prod l₂) ≤ 1)
    (hi : Integrable (fun z => s z - s' z) (expPlan l₁ l₂ s)) : 0 ≤ ∫ z, (s z - s' z) ∂(expPlan l₁ l₂ s) := by
  have e1 := integrable_exp_of_isCoupling hs h
  rw [integrable_expPlan_iff hs] at hi
  rw [integral_expPlan hs]
  have h2 : 0 ≤ ∫ z, (Real.exp (s z) - Real.exp (s' z)) ∂(l₁.prod l₂) := by
    rw [integral_sub e1 i, integral_exp_of_isCoupling hs h]; linarith
  refine h2.trans (integral_mono (e1.sub i) hi fun z => ?_)
  have h2 := Real.add_one_le_exp (s' z - s z)
  have h3 : Real.exp (s' z) = Real.exp (s' z - s z) * Real.exp (s z) := by rw [← Real.exp_add]; ring_nf
  simp only
  rw [h3]
  nlinarith [Real.exp_pos (s z)]

/-- l. 9126–9134: the exponential tilt of the old conditional law at `x` has mass `e^{f_q(x + 2W(x))/ε}` -/
theorem integral_tilted_density (ε : Coeff) (q : PTwo V) {F : V → V} (hF : Measurable F) :
    Integrable (fun z : V × V => Real.exp ((⟪F z.1, z.2⟫ - Lin.selfPot ε q (F z.1) - Lin.selfPot ε q z.2) / ε.1))
      (q.meas.prod q.meas) ∧
    ∫ z : V × V, Real.exp ((⟪F z.1, z.2⟫ - Lin.selfPot ε q (F z.1) - Lin.selfPot ε q z.2) / ε.1) ∂(q.meas.prod q.meas) = 1 := by
  have hc := Lin.continuous_selfPot ε q
  have hm : Measurable fun z : V × V =>
      Real.exp ((⟪F z.1, z.2⟫ - Lin.selfPot ε q (F z.1) - Lin.selfPot ε q z.2) / ε.1) := by
    have := hc.measurable
    fun_prop
  have e (x y : V) : Real.exp ((⟪F x, y⟫ - Lin.selfPot ε q (F x) - Lin.selfPot ε q y) / ε.1) =
      Real.exp (-(Lin.selfPot ε q (F x) / ε.1)) * Real.exp ((⟪F x, y⟫ - Lin.selfPot ε q y) / ε.1) := by
    rw [← Real.exp_add]; ring_nf
  have r1 (x : V) : Integrable (fun y => Real.exp ((⟪F x, y⟫ - Lin.selfPot ε q (F x) - Lin.selfPot ε q y) / ε.1)) q.meas := by
    simp only [e]
    exact (Lin.integrable_exp_selfPot ε q (F x)).const_mul _
  have r2 (x : V) : ∫ y, Real.exp ((⟪F x, y⟫ - Lin.selfPot ε q (F x) - Lin.selfPot ε q y) / ε.1) ∂q.meas = 1 := by
    simp only [e]
    rw [integral_const_mul, Lin.integral_exp_selfPot, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have i : Integrable (fun z : V × V => Real.exp ((⟪F z.1, z.2⟫ - Lin.selfPot ε q (F z.1) - Lin.selfPot ε q z.2) / ε.1))
      (q.meas.prod q.meas) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ r1, ?_⟩
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le, r2]
    exact integrable_const _
  refine ⟨i, ?_⟩
  rw [integral_prod _ i]
  simp [r2]

/-- **l. 9116–9138**: `A(q⁺,q⁺) - A(q,q) ≤ ∫ |W|² dq + ∫ (f_q(x + 2W(x)) - f_q(x)) dq` for `q⁺ = (Id + W)_# q`; the map
need not be injective -/
theorem payoff_self_sub_le (ε : Coeff) {W : V → V} (hW : Measurable W) (hW2 : MemLp W 2 q.meas)
    (hT : MeasurePreserving (fun x => x + W x) q.meas q'.meas)
    (hi : Integrable (fun x => Lin.selfPot ε q (x + (2 : ℝ) • W x) - Lin.selfPot ε q x) q.meas) :
    payoff ε q' q' - payoff ε q q ≤ ∫ x, ‖W x‖ ^ 2 ∂q.meas +
      ∫ x, (Lin.selfPot ε q (x + (2 : ℝ) • W x) - Lin.selfPot ε q x) ∂q.meas := by
  have hε := ε.2
  set φ := Lin.selfPot ε q with hφ
  have h := Lin.isDualPair_selfPot ε q
  obtain ⟨f, h'⟩ := exists_isDualPair_self ε q'
  set π := expPlan q.meas q.meas (labelExp ε f f (fun x => x + W x) fun x => x + W x) with hπ
  have hc : IsCoupling π q.meas q.meas := h'.isCoupling_label hT hT
  have hsm := h'.measurable_label hT.measurable hT.measurable
  have hTf : Integrable (fun x => f (x + W x)) q.meas := hT.integrable_comp_of_integrable h'.integrable.1
  have hTfi : ∫ x, f (x + W x) ∂q.meas = ∫ x, f x ∂q'.meas := by
    rw [← hT.map_eq, integral_map hT.measurable.aemeasurable h'.measurable_left.aestronglyMeasurable]
  have hφi : Integrable φ q.meas := h.integrable.1
  have hφ2 : Integrable (fun x => φ (x + (2 : ℝ) • W x)) q.meas :=
    (hi.add hφi).congr (ae_of_all _ fun x => by simp)
  -- the linear and the quadratic terms
  have M1 : MemLp (fun z : V × V => z.1) 2 π := q.memLp_id.comp_measurePreserving hc.measurePreserving_fst
  have M2 : MemLp (fun z : V × V => z.2) 2 π := q.memLp_id.comp_measurePreserving hc.measurePreserving_snd
  have W1 : MemLp (fun z : V × V => W z.1) 2 π := hW2.comp_measurePreserving hc.measurePreserving_fst
  have W2 : MemLp (fun z : V × V => W z.2) 2 π := hW2.comp_measurePreserving hc.measurePreserving_snd
  have j1 := integrable_inner_of_memLp_two M1 W2
  have j2 := integrable_inner_of_memLp_two W1 M2
  have j3 := integrable_inner_of_memLp_two W1 W2
  have hsw : ∫ z : V × V, ⟪z.1, W z.2⟫ ∂π = ∫ z : V × V, ⟪W z.1, z.2⟫ ∂π := by
    have := integral_expPlan_swap (P := q.meas) (ε := ε) h'.measurable_left hT.measurable
      (fun z : V × V => ⟪z.1, W z.2⟫)
    rw [← hπ] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _)
  have hquad : ∫ z : V × V, ⟪W z.1, W z.2⟫ ∂π ≤ ∫ x, ‖W x‖ ^ 2 ∂q.meas := by
    have n := hW2.integrable_norm_pow two_ne_zero
    have n1 : Integrable (fun z : V × V => ‖W z.1‖ ^ 2) π := hc.integrable_comp_fst n
    have n2 : Integrable (fun z : V × V => ‖W z.2‖ ^ 2) π := hc.integrable_comp_snd n
    have e1 : ∫ z : V × V, ‖W z.1‖ ^ 2 ∂π = ∫ x, ‖W x‖ ^ 2 ∂q.meas := hc.integral_comp_fst n.aestronglyMeasurable
    have e2 : ∫ z : V × V, ‖W z.2‖ ^ 2 ∂π = ∫ x, ‖W x‖ ^ 2 ∂q.meas := hc.integral_comp_snd n.aestronglyMeasurable
    have := integral_mono j3 ((n1.add n2).div_const 2) fun z : V × V => by
      have h1 := real_inner_le_norm (W z.1) (W z.2)
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖W z.1‖ - ‖W z.2‖)]
    simp only [Pi.add_apply] at this
    rw [integral_div, integral_add n1 n2, e1, e2] at this
    linarith
  -- comparison with the tilt
  obtain ⟨t1, t2⟩ := integral_tilted_density ε q (F := fun x => x + (2 : ℝ) • W x) (by fun_prop)
  rw [← hφ] at t1 t2
  have hsplit (z : V × V) : labelExp ε f f (fun x => x + W x) (fun x => x + W x) z -
      (⟪z.1 + (2 : ℝ) • W z.1, z.2⟫ - φ (z.1 + (2 : ℝ) • W z.1) - φ z.2) / ε.1 =
      ((⟪z.1, W z.2⟫ - ⟪W z.1, z.2⟫ + ⟪W z.1, W z.2⟫) + ((φ (z.1 + (2 : ℝ) • W z.1) - f (z.1 + W z.1)) +
        (φ z.2 - f (z.2 + W z.2)))) / ε.1 := by
    simp only [labelExp, inner_add_left, inner_add_right, inner_smul_left, RCLike.conj_to_real]
    ring
  have k1 : Integrable (fun z : V × V => ⟪z.1, W z.2⟫ - ⟪W z.1, z.2⟫ + ⟪W z.1, W z.2⟫) π := (j1.sub j2).add j3
  have k2 : Integrable (fun z : V × V => φ (z.1 + (2 : ℝ) • W z.1) - f (z.1 + W z.1)) π :=
    hc.integrable_comp_fst (hφ2.sub hTf)
  have k3 : Integrable (fun z : V × V => φ z.2 - f (z.2 + W z.2)) π := hc.integrable_comp_snd (hφi.sub hTf)
  have k23 : Integrable (fun z : V × V => (φ (z.1 + (2 : ℝ) • W z.1) - f (z.1 + W z.1)) + (φ z.2 - f (z.2 + W z.2))) π := k2.add k3
  have j12 : Integrable (fun z : V × V => ⟪z.1, W z.2⟫ - ⟪W z.1, z.2⟫) π := j1.sub j2
  have key := integral_sub_nonneg_of_mass_le hsm hc t1 t2.le
    (((k1.add k23).div_const ε.1).congr (ae_of_all _ fun z => (hsplit z).symm))
  simp only [hsplit] at key
  have e1 : ∫ z : V × V, (φ (z.1 + (2 : ℝ) • W z.1) - f (z.1 + W z.1)) ∂π =
      ∫ x, φ (x + (2 : ℝ) • W x) ∂q.meas - ∫ x, f x ∂q'.meas := by
    rw [hc.integral_comp_fst (f := fun x => φ (x + (2 : ℝ) • W x) - f (x + W x)) (hφ2.sub hTf).aestronglyMeasurable,
      integral_sub hφ2 hTf, hTfi]
  have e2 : ∫ z : V × V, (φ z.2 - f (z.2 + W z.2)) ∂π = ∫ x, φ x ∂q.meas - ∫ x, f x ∂q'.meas := by
    rw [hc.integral_comp_snd (f := fun x => φ x - f (x + W x)) (hφi.sub hTf).aestronglyMeasurable,
      integral_sub hφi hTf, hTfi]
  rw [← hπ, integral_div, le_div_iff₀ hε, zero_mul, integral_add k1 k23, integral_add k2 k3, e1, e2,
    integral_add j12 j3, integral_sub j1 j2, hsw] at key
  rw [(payoff_spec ε q' q').1 f f h', (payoff_spec ε q q).1 φ φ h, integral_sub hφ2 hφi]
  linarith

end SGF
