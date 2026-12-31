module

public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Plans.Payoff
import SinkhornGradientFlow.Plans.DualPair
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Plans.RowLaw
import SinkhornGradientFlow.Independent.ValuePerturbation
import SinkhornGradientFlow.Independent.ValueGap

/-!
# Lemma C.2, the energy coefficients: the first variation of the value

Manuscript lines 15721–15737: for bounded marginals, the derivative of `A_b(q,ν)` when the first law moves in the
direction of a signed measure `ρ q` of mass zero is `∫ w_{q,ν} ρ dq`, and for the self value it is twice that.

The manuscript differentiates the Gibbs representation, the potential depending smoothly on the weight. The proof
here uses no derivative of the potential: the dual functional of each of the two problems is evaluated at the
potentials of the other one, and its strict convexity on bounded potentials shows that the potentials move by `O(s)`
in `L²` (`Variation.abs_value_sub_le`).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Asymptotics
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace

noncomputable section

namespace SGF

namespace Variation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the marginal equations of a dual pair of the problem with marginals `(1 + sρ) μ`, `(1 + sσ) ν` -/
lemma weighted_marginals (ε : Coeff) (α β : PTwo V) {μ ν : Measure V} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ρ σ : V → ℝ} (hρ : Measurable ρ) (hσ : Measurable σ) {M s : ℝ}
    (hρM : ∀ x, |ρ x| ≤ M) (hσM : ∀ y, |σ y| ≤ M) (sM : |s| * M ≤ 1 / 2)
    (hα : α.meas = μ.withDensity fun x => ENNReal.ofReal (1 + s * ρ x))
    (hβ : β.meas = ν.withDensity fun y => ENNReal.ofReal (1 + s * σ y))
    {f g : V → ℝ} (k : IsDualPair ε α β f g) :
    (∀ w : V → ℝ, Integrable w μ →
      ∫ z, Real.exp (⟪z.1, z.2⟫ / ε.1 - (f z.1 / ε.1 + g z.2 / ε.1)) * ((1 + s * ρ z.1) * (1 + s * σ z.2)) * w z.1
        ∂μ.prod ν = ∫ x, (1 + s * ρ x) * w x ∂μ) ∧
    ∀ w : V → ℝ, Integrable w ν →
      ∫ z, Real.exp (⟪z.1, z.2⟫ / ε.1 - (f z.1 / ε.1 + g z.2 / ε.1)) * ((1 + s * ρ z.1) * (1 + s * σ z.2)) * w z.2
        ∂μ.prod ν = ∫ y, (1 + s * σ y) * w y ∂ν := by
  have lb : ∀ (w : V → ℝ), (∀ x, |w x| ≤ M) → ∀ x, 0 ≤ 1 + s * w x := by
    intro w hw x
    have h : |s * w x| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hw x) (abs_nonneg _)).trans sM
    have := (abs_le.1 h).1
    linarith
  have dm1 : Measurable fun x => ENNReal.ofReal (1 + s * ρ x) := ((hρ.const_mul s).const_add 1).ennreal_ofReal
  have dm2 : Measurable fun y => ENNReal.ofReal (1 + s * σ y) := ((hσ.const_mul s).const_add 1).ennreal_ofReal
  set d : V × V → ℝ := fun z => (1 + s * ρ z.1) * (1 + s * σ z.2) with hd
  have dmm : Measurable d :=
    ((hρ.comp measurable_fst).const_mul s |>.const_add 1).mul ((hσ.comp measurable_snd).const_mul s |>.const_add 1)
  set E : V × V → ℝ := fun z => ⟪z.1, z.2⟫ / ε.1 - (f z.1 / ε.1 + g z.2 / ε.1) with hE
  have Em : Measurable E := by
    have h1 : Measurable fun z : V × V => ⟪z.1, z.2⟫ / ε.1 :=
      (by fun_prop : Continuous fun z : V × V => ⟪z.1, z.2⟫ / ε.1).measurable
    exact h1.sub (((k.measurable_left.div_const _).comp measurable_fst).add
      ((k.measurable_right.div_const _).comp measurable_snd))
  have prodm : α.meas.prod β.meas = (μ.prod ν).withDensity fun z => ENNReal.ofReal (d z) := by
    have : IsProbabilityMeasure α.meas := (α : ProbabilityMeasure V).2
    have : IsProbabilityMeasure β.meas := (β : ProbabilityMeasure V).2
    rw [hα, hβ, prod_withDensity dm1 dm2]
    congr 1
    funext z
    rw [← ENNReal.ofReal_mul (lb ρ hρM z.1)]
  have cpl : IsCoupling ((α.meas.prod β.meas).withDensity fun z => ENNReal.ofReal (Real.exp (E z)))
      α.meas β.meas := by
    have e : ∀ z : V × V, (⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1 = E z := fun z => by
      simp only [hE]; ring
    have h := k.isCoupling
    simp only [e] at h
    exact h
  have wd : ∀ (w : V × V → ℝ), ∫ z, w z ∂(α.meas.prod β.meas).withDensity (fun z => ENNReal.ofReal (Real.exp (E z)))
      = ∫ z, Real.exp (E z) * d z * w z ∂μ.prod ν := by
    intro w
    have : IsProbabilityMeasure α.meas := (α : ProbabilityMeasure V).2
    have : IsProbabilityMeasure β.meas := (β : ProbabilityMeasure V).2
    rw [integral_withDensity_eq_integral_toReal_smul Em.exp.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), prodm,
      integral_withDensity_eq_integral_toReal_smul dmm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have d0 : 0 ≤ d z := mul_nonneg (lb ρ hρM z.1) (lb σ hσM z.2)
    change (ENNReal.ofReal (d z)).toReal • (ENNReal.ofReal (Real.exp (E z))).toReal • w z = _
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal d0, smul_eq_mul, smul_eq_mul]
    ring
  have wint : ∀ (m : Measure V) (w' : V → ℝ), Measurable w' → (∀ x, |w' x| ≤ M) → ∀ w : V → ℝ, Integrable w m →
      Integrable w (m.withDensity fun x => ENNReal.ofReal (1 + s * w' x)) ∧
      ∫ x, w x ∂m.withDensity (fun x => ENNReal.ofReal (1 + s * w' x)) = ∫ x, (1 + s * w' x) * w x ∂m := by
    intro m w' hw' hb w hw
    have dm : Measurable fun x => ENNReal.ofReal (1 + s * w' x) := ((hw'.const_mul s).const_add 1).ennreal_ofReal
    constructor
    · refine (integrable_withDensity_iff dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2 ?_
      refine (integrable_weight (s := s) hw hw' hb).congr (ae_of_all _ fun x => ?_)
      change (1 + s * w' x) * w x = w x * (ENNReal.ofReal (1 + s * w' x)).toReal
      rw [ENNReal.toReal_ofReal (lb w' hb x), mul_comm]
    · rw [integral_withDensity_eq_integral_toReal_smul dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (ENNReal.ofReal (1 + s * w' x)).toReal • w x = _
      rw [ENNReal.toReal_ofReal (lb w' hb x), smul_eq_mul]
  constructor
  · intro w hw
    obtain ⟨i, e⟩ := wint μ ρ hρ hρM w hw
    rw [← hα] at i e
    rw [← e, ← wd fun z => w z.1]
    exact cpl.integral_comp_fst i.1
  · intro w hw
    obtain ⟨i, e⟩ := wint ν σ hσ hσM w hw
    rw [← hβ] at i e
    rw [← e, ← wd fun z => w z.2]
    exact cpl.integral_comp_snd i.1

/-- **The first variation of the value**, both marginals moving; `(f,g)` are the potentials at `s = 0` -/
theorem hasDerivAt_value (ε : Coeff) (q ν : PTwo V) {R : ℝ} (hq : ∀ᵐ x ∂q.meas, ‖x‖ ≤ R)
    (hν : ∀ᵐ y ∂ν.meas, ‖y‖ ≤ R) {ρ σ : V → ℝ} (hρ : Measurable ρ) (hσ : Measurable σ) {M : ℝ}
    (hρM : ∀ x, |ρ x| ≤ M) (hσM : ∀ y, |σ y| ≤ M) (hρ0 : ∫ x, ρ x ∂q.meas = 0) (hσ0 : ∫ y, σ y ∂ν.meas = 0)
    (qs νs : ℝ → PTwo V)
    (hs : ∀ᶠ s in 𝓝 (0 : ℝ), (qs s).meas = q.meas.withDensity (fun x => ENNReal.ofReal (1 + s * ρ x)) ∧
      (νs s).meas = ν.meas.withDensity fun y => ENNReal.ofReal (1 + s * σ y))
    {f g : V → ℝ} (h : IsDualPair ε q ν f g) :
    HasDerivAt (fun s => ε.1⁻¹ * payoff ε (qs s) (νs s))
      (∫ x, f x / ε.1 * ρ x ∂q.meas + ∫ y, g y / ε.1 * σ y ∂ν.meas) 0 := by
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure V).2
  have : IsProbabilityMeasure ν.meas := (ν : ProbabilityMeasure V).2
  have hε := ε.2
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hρM 0)
  set C := ε.1⁻¹ * R ^ 2 with hC
  set c : V × V → ℝ := fun z => ⟪z.1, z.2⟫ / ε.1 with hc
  have cm : Measurable c := (by fun_prop : Continuous c).measurable
  have hR : ∀ (α β : Measure V) [SFinite α] [SFinite β], (∀ᵐ x ∂α, ‖x‖ ≤ R) → (∀ᵐ y ∂β, ‖y‖ ≤ R) →
      ∀ᵐ z ∂α.prod β, |c z| ≤ C := by
    intro α β _ _ hα hβ
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hα, Measure.quasiMeasurePreserving_snd.ae hβ]
      with z h1 h2
    simp only [hc]
    rw [abs_div, abs_of_pos hε, hC, div_eq_inv_mul, sq]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))) (inv_nonneg.2 hε.le)
  -- the potentials at `s = 0`
  set φ : V → ℝ := fun x => f x / ε.1 with hφ
  set ψ : V → ℝ := fun y => g y / ε.1 with hψ
  have φm : Measurable φ := h.measurable_left.div_const _
  have ψm : Measurable ψ := h.measurable_right.div_const _
  have φi : Integrable φ q.meas := h.integrable.1.div_const _
  have ψi : Integrable ψ ν.meas := h.integrable.2.div_const _
  have ub : ∀ᵐ z ∂q.meas.prod ν.meas, |φ z.1 + ψ z.2| ≤ 3 * C := abs_potential_add_le ε q ν h hq hν
  have K0 : (∀ w : V → ℝ, Integrable w q.meas →
        ∫ z, Real.exp (c z - (φ z.1 + ψ z.2)) * w z.1 ∂q.meas.prod ν.meas = ∫ x, w x ∂q.meas) ∧
      ∀ w : V → ℝ, Integrable w ν.meas →
        ∫ z, Real.exp (c z - (φ z.1 + ψ z.2)) * w z.2 ∂q.meas.prod ν.meas = ∫ y, w y ∂ν.meas := by
    have k := weighted_marginals ε q ν (μ := q.meas) (ν := ν.meas) (ρ := ρ) (σ := σ) (s := 0) hρ hσ hρM hσM
      (by simp) (by simp) (by simp) h
    simpa only [zero_mul, add_zero, mul_one, one_mul] using k
  set D := ∫ x, φ x * ρ x ∂q.meas + ∫ y, ψ y * σ y ∂ν.meas with hD
  set V0 := ε.1⁻¹ * payoff ε q ν with hV0
  have V0e : V0 = ∫ x, φ x ∂q.meas + ∫ y, ψ y ∂ν.meas := by
    rw [hV0, (payoff_spec ε q ν).1 f g h]
    simp only [hφ, hψ]
    rw [integral_div, integral_div]
    ring
  set B := 2 * (M ^ 2 / (Real.exp (-(4 * C)) / 4 * (Real.exp (-(6 * C)) / 2)) ^ 2
      + 27 * M ^ 2 / (Real.exp (-(4 * C)) / 4 * (Real.exp (-(6 * C)) / 2))) + M ^ 2 + 27 * M ^ 2 with hB
  have e0 : ∀ s : ℝ, s = 0 → (qs s).meas = q.meas → (νs s).meas = ν.meas → ε.1⁻¹ * payoff ε (qs s) (νs s) = V0 := by
    intro s _ e1 e2
    rw [hV0]
    unfold payoff entropicCost
    rw [e1, e2]
  have bound : ∀ᶠ s in 𝓝 (0 : ℝ), |ε.1⁻¹ * payoff ε (qs s) (νs s) - V0 - s * D| ≤ B * s ^ 2 := by
    have small : ∀ᶠ s in 𝓝 (0 : ℝ), |s| * M ≤ 1 / 2 := by
      have t : Tendsto (fun s : ℝ => |s| * M) (𝓝 0) (𝓝 (|0| * M)) :=
        (continuous_id.abs.mul continuous_const).tendsto 0
      rw [abs_zero, zero_mul] at t
      exact t.eventually_le_const (by norm_num)
    filter_upwards [hs, small] with s hsm sM
    rcases eq_or_ne s 0 with s0 | s0
    · have e1 : (qs s).meas = q.meas := by rw [hsm.1, s0]; simp
      have e2 : (νs s).meas = ν.meas := by rw [hsm.2, s0]; simp
      rw [e0 s s0 e1 e2, s0]
      simp
    have : IsProbabilityMeasure (qs s).meas := ((qs s : ProbabilityMeasure V)).2
    have : IsProbabilityMeasure (νs s).meas := ((νs s : ProbabilityMeasure V)).2
    have pos : ∀ (w : V → ℝ), (∀ x, |w x| ≤ M) → ∀ x, 0 < 1 + s * w x := by
      intro w hw x
      have h : |s * w x| ≤ 1 / 2 := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hw x) (abs_nonneg _)).trans sM
      have := (abs_le.1 h).1
      linarith
    have dm1 : Measurable fun x => ENNReal.ofReal (1 + s * ρ x) := ((hρ.const_mul s).const_add 1).ennreal_ofReal
    have dm2 : Measurable fun y => ENNReal.ofReal (1 + s * σ y) := ((hσ.const_mul s).const_add 1).ennreal_ofReal
    have ac1 : q.meas ≪ (qs s).meas := by
      rw [hsm.1]
      exact withDensity_absolutelyContinuous' dm1.aemeasurable
        (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (pos ρ hρM x)).ne')
    have ac2 : ν.meas ≪ (νs s).meas := by
      rw [hsm.2]
      exact withDensity_absolutelyContinuous' dm2.aemeasurable
        (ae_of_all _ fun y => (ENNReal.ofReal_pos.2 (pos σ hσM y)).ne')
    have hq' : ∀ᵐ x ∂(qs s).meas, ‖x‖ ≤ R := by
      rw [hsm.1]; exact (withDensity_absolutelyContinuous _ _).ae_le hq
    have hν' : ∀ᵐ y ∂(νs s).meas, ‖y‖ ≤ R := by
      rw [hsm.2]; exact (withDensity_absolutelyContinuous _ _).ae_le hν
    obtain ⟨fs, gs, k⟩ := exists_isDualPair ε (qs s) (νs s)
    set φs : V → ℝ := fun x => fs x / ε.1 with hφs
    set ψs : V → ℝ := fun y => gs y / ε.1 with hψs
    have φsm : Measurable φs := k.measurable_left.div_const _
    have ψsm : Measurable ψs := k.measurable_right.div_const _
    have ubs : ∀ᵐ z ∂q.meas.prod ν.meas, |φs z.1 + ψs z.2| ≤ 3 * C :=
      (ac1.prod ac2).ae_le (abs_potential_add_le ε (qs s) (νs s) k hq' hν')
    have φsi' : Integrable φs (qs s).meas := k.integrable.1.div_const _
    have ψsi' : Integrable ψs (νs s).meas := k.integrable.2.div_const _
    -- integrability with respect to `q` and `ν`
    have back : ∀ (μ : Measure V) (w w' : V → ℝ), Measurable w' → (∀ x, |w' x| ≤ M) → Measurable w →
        Integrable w (μ.withDensity fun x => ENNReal.ofReal (1 + s * w' x)) → Integrable w μ := by
      intro μ w w' hw' hb hw hi
      have dm : Measurable fun x => ENNReal.ofReal (1 + s * w' x) := ((hw'.const_mul s).const_add 1).ennreal_ofReal
      rw [integrable_withDensity_iff dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
      refine (hi.norm.const_mul 2).mono' hw.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      have h12 : 1 / 2 ≤ 1 + s * w' x := by
        have h : |s * w' x| ≤ 1 / 2 := by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)).trans sM
        have := (abs_le.1 h).1
        linarith
      rw [ENNReal.toReal_ofReal (pos w' hb x).le, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_of_pos (pos w' hb x)]
      nlinarith [abs_nonneg (w x)]
    have φsi : Integrable φs q.meas := back q.meas φs ρ hρ hρM φsm (hsm.1 ▸ φsi')
    have ψsi : Integrable ψs ν.meas := back ν.meas ψs σ hσ hσM ψsm (hsm.2 ▸ ψsi')
    have Ks := weighted_marginals ε (qs s) (νs s) (μ := q.meas) (ν := ν.meas) hρ hσ hρM hσM sM hsm.1 hsm.2 k
    -- the value at `s`
    have Vs : ε.1⁻¹ * payoff ε (qs s) (νs s)
        = ∫ x, (1 + s * ρ x) * φs x ∂q.meas + ∫ y, (1 + s * σ y) * ψs y ∂ν.meas := by
      have wint : ∀ (μ : Measure V) (w' w : V → ℝ), Measurable w' → (∀ x, |w' x| ≤ M) →
          ∫ x, w x ∂μ.withDensity (fun x => ENNReal.ofReal (1 + s * w' x)) = ∫ x, (1 + s * w' x) * w x ∂μ := by
        intro μ w' w hw' hb
        have dm : Measurable fun x => ENNReal.ofReal (1 + s * w' x) := ((hw'.const_mul s).const_add 1).ennreal_ofReal
        rw [integral_withDensity_eq_integral_toReal_smul dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change (ENNReal.ofReal (1 + s * w' x)).toReal • w x = _
        rw [ENNReal.toReal_ofReal (pos w' hb x).le, smul_eq_mul]
      rw [(payoff_spec ε (qs s) (νs s)).1 fs gs k, ← wint q.meas ρ φs hρ hρM, ← wint ν.meas σ ψs hσ hσM,
        ← hsm.1, ← hsm.2]
      simp only [hφs, hψs]
      rw [integral_div, integral_div]
      ring
    rw [Vs, V0e, hD, hB]
    exact abs_value_sub_le hρ hσ hρM hσM hρ0 hσ0 M0 s0 sM cm (hR q.meas ν.meas hq hν) φm φsm ψm ψsm φi φsi ψi ψsi
      ub ubs K0.1 K0.2 Ks.1 Ks.2
  have big : (fun s => ε.1⁻¹ * payoff ε (qs s) (νs s) - V0 - s * D) =O[𝓝 (0 : ℝ)] fun s => s ^ 2 := by
    refine IsBigO.of_bound B (bound.mono fun s hs => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg s)]
    exact hs
  have z0 : ε.1⁻¹ * payoff ε (qs 0) (νs 0) = V0 := by
    have h0 := hs.self_of_nhds
    exact e0 0 rfl (by rw [h0.1]; simp) (by rw [h0.2]; simp)
  rw [hasDerivAt_iff_isLittleO]
  simp only [sub_zero, smul_eq_mul]
  rw [z0]
  exact big.trans_isLittleO (isLittleO_pow_id one_lt_two)

end Variation

/-- **l. 15721–15737**: the first variation of the value in a direction `ξ = ρ q` of mass zero, for bounded marginals,
in the first marginal alone and in both marginals of the self value -/
theorem value_variation {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (q ν : PTwo V) (hq : ∃ R, ∀ᵐ x ∂q.meas, ‖x‖ ≤ R)
    (hν : ∃ R, ∀ᵐ x ∂ν.meas, ‖x‖ ≤ R) {ρ : V → ℝ} (hρ : Measurable ρ) (hρb : ∃ M, ∀ x, |ρ x| ≤ M)
    (hρ0 : ∫ x, ρ x ∂q.meas = 0) (qs : ℝ → PTwo V)
    (hqs : ∀ᶠ s in 𝓝 (0 : ℝ), (qs s).meas = q.meas.withDensity fun x => ENNReal.ofReal (1 + s * ρ x)) :
    HasDerivAt (fun s => ε.1⁻¹ * payoff ε (qs s) ν) (∫ x, logPartition ε q ν x * ρ x ∂q.meas) 0 ∧
    HasDerivAt (fun s => ε.1⁻¹ * payoff ε (qs s) (qs s)) (2 * ∫ x, logPartition ε q q x * ρ x ∂q.meas) 0 := by
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure V).2
  have : IsProbabilityMeasure ν.meas := (ν : ProbabilityMeasure V).2
  obtain ⟨R1, h1⟩ := hq
  obtain ⟨R2, h2⟩ := hν
  obtain ⟨M, hM⟩ := hρb
  have hqR : ∀ᵐ x ∂q.meas, ‖x‖ ≤ max R1 R2 := h1.mono fun x hx => hx.trans (le_max_left _ _)
  have hνR : ∀ᵐ x ∂ν.meas, ‖x‖ ≤ max R1 R2 := h2.mono fun x hx => hx.trans (le_max_right _ _)
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have ρi : Integrable ρ q.meas := Variation.integrable_of_bound hρ hM
  -- the normalised potential is the potential up to a constant, which `ρ` does not see
  have gm : ∀ (α : PTwo V) (R : ℝ), (∀ᵐ x ∂α.meas, ‖x‖ ≤ R) → HasGaussianMoment α.meas := by
    intro α R hα
    have : IsProbabilityMeasure α.meas := (α : ProbabilityMeasure V).2
    refine ⟨1, one_pos, (integrable_const (Real.exp (R ^ 2))).mono' (by fun_prop) (hα.mono fun x hx => ?_)⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact Real.exp_le_exp.2 (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have key : ∀ (α : PTwo V), (HasGaussianMoment α.meas ∨ α = q) → ∃ f g, IsDualPair ε q α f g ∧
      ∫ x, logPartition ε q α x * ρ x ∂q.meas = ∫ x, f x / ε.1 * ρ x ∂q.meas := by
    intro α hα
    have : IsProbabilityMeasure α.meas := (α : ProbabilityMeasure V).2
    obtain ⟨f, g, h, hw⟩ := (existsUnique_logPartition ε q α).choose_spec.1
    change ∀ x, logPartition ε q α x = _ at hw
    refine ⟨f, g, h, ?_⟩
    have U0 : 0 < ∫ y, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂α.meas := integral_exp_pos (h.rowFinite hα 0).1
    set c := Real.log (∫ y, Real.exp ((⟪(0 : V), y⟫ - g y) / ε.1) ∂α.meas) with hc
    have w_ae : ∀ᵐ x ∂q.meas, logPartition ε q α x = f x / ε.1 - c := by
      filter_upwards [h.ae_exp_eq] with x hx
      rw [hw x, hx.2, Real.log_div (Real.exp_pos _).ne' U0.ne', Real.log_exp]
    have fi : Integrable (fun x => f x / ε.1 * ρ x) q.meas :=
      Variation.integrable_mul_bound (h.integrable.1.div_const _) hρ hM
    have e : ∫ x, logPartition ε q α x * ρ x ∂q.meas = ∫ x, f x / ε.1 * ρ x - c * ρ x ∂q.meas := by
      refine integral_congr_ae (w_ae.mono fun x hx => ?_)
      change _ * ρ x = _
      rw [hx, sub_mul]
    rw [e, integral_sub fi (ρi.const_mul c), integral_const_mul, hρ0, mul_zero, sub_zero]
  constructor
  · obtain ⟨f, g, h, e⟩ := key ν (Or.inl (gm ν _ hνR))
    have d := Variation.hasDerivAt_value ε q ν hqR hνR hρ (σ := fun _ => 0) measurable_const hM
      (fun _ => by simpa using M0) hρ0 (by simp) qs (fun _ => ν)
      (hqs.mono fun s hs => ⟨hs, by simp⟩) h
    simp only [mul_zero, integral_zero, add_zero] at d
    rw [e]
    exact d
  · obtain ⟨f, g, h, e⟩ := key q (Or.inr rfl)
    have d := Variation.hasDerivAt_value ε q q hqR hqR hρ hρ hM hM hρ0 hρ0 qs qs
      (hqs.mono fun s hs => ⟨hs, hs⟩) h
    obtain ⟨a, -, hb⟩ := h.unique h.swap
    have gi : ∫ y, g y / ε.1 * ρ y ∂q.meas = ∫ x, f x / ε.1 * ρ x ∂q.meas := by
      have fi : Integrable (fun x => f x / ε.1 * ρ x) q.meas :=
        Variation.integrable_mul_bound (h.integrable.1.div_const _) hρ hM
      have e1 : ∫ y, g y / ε.1 * ρ y ∂q.meas = ∫ x, f x / ε.1 * ρ x - a / ε.1 * ρ x ∂q.meas := by
        refine integral_congr_ae (hb.mono fun x hx => ?_)
        change g x / ε.1 * ρ x = _
        rw [hx]
        ring
      rw [e1, integral_sub fi (ρi.const_mul _), integral_const_mul, hρ0, mul_zero, sub_zero]
    rw [gi, ← two_mul] at d
    rw [e]
    exact d

end SGF
