module

public import SinkhornGradientFlow.Defs.Basic
import SinkhornGradientFlow.Plans.RowLaw
import SinkhornGradientFlow.Independent.ValuePerturbation

/-!
# Lemma C.2, the energy coefficients: the second order estimate of the perturbed value

Manuscript lines 15721–15737. `abs_potential_add_le`: the potentials of bounded marginals have a bounded sum.
`abs_value_sub_le`: two entropic problems with the same bounded cost and marginals `(μ,ν)` and
`((1 + sρ) μ, (1 + sσ) ν)` have values which differ by `s (∫ φ ρ dμ + ∫ ψ σ dν)` up to an explicit multiple of `s²`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF

namespace Variation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the potentials of bounded marginals have a bounded sum -/
lemma abs_potential_add_le (ε : Coeff) (q ν : PTwo V) {f g : V → ℝ} (h : IsDualPair ε q ν f g) {R : ℝ}
    (hq : ∀ᵐ x ∂q.meas, ‖x‖ ≤ R) (hν : ∀ᵐ y ∂ν.meas, ‖y‖ ≤ R) :
    ∀ᵐ z ∂q.meas.prod ν.meas, |f z.1 / ε.1 + g z.2 / ε.1| ≤ 3 * (ε.1⁻¹ * R ^ 2) := by
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure V).2
  have : IsProbabilityMeasure ν.meas := (ν : ProbabilityMeasure V).2
  have hε := ε.2
  set C := ε.1⁻¹ * R ^ 2 with hC
  have ip : ∀ x y : V, ‖x‖ ≤ R → ‖y‖ ≤ R → |⟪x, y⟫ / ε.1| ≤ C := by
    intro x y hx hy
    rw [abs_div, abs_of_pos hε, hC, div_eq_inv_mul, sq]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))) (inv_nonneg.2 hε.le)
  -- the two equations of the pair
  have rows : ∀ {α β : PTwo V} {a c : V → ℝ}, IsDualPair ε α β a c → (∀ᵐ x ∂α.meas, ‖x‖ ≤ R) →
      (∀ᵐ y ∂β.meas, ‖y‖ ≤ R) →
      Integrable (fun y => Real.exp (-(c y / ε.1))) β.meas ∧ ∀ᵐ x ∂α.meas,
        Real.exp (-C) * ∫ y, Real.exp (-(c y / ε.1)) ∂β.meas ≤ Real.exp (a x / ε.1) ∧
        Real.exp (a x / ε.1) ≤ Real.exp C * ∫ y, Real.exp (-(c y / ε.1)) ∂β.meas := by
    intro α β a c hac hα hβ
    have : IsProbabilityMeasure α.meas := (α : ProbabilityMeasure V).2
    have : IsProbabilityMeasure β.meas := (β : ProbabilityMeasure V).2
    have hc := hac.measurable_right
    have eq := hac.ae_exp_eq
    have split : ∀ x y : V, (⟪x, y⟫ - c y) / ε.1 = ⟪x, y⟫ / ε.1 + -(c y / ε.1) := fun x y => by
      rw [sub_div, sub_eq_add_neg]
    have Z : Integrable (fun y => Real.exp (-(c y / ε.1))) β.meas := by
      obtain ⟨x, ⟨i, -⟩, hx⟩ := (eq.and hα).exists
      refine (i.const_mul (Real.exp C)).mono' (by fun_prop) ?_
      filter_upwards [hβ] with y hy
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, split]
      refine Real.exp_le_exp.2 ?_
      linarith [(abs_le.1 (ip x y hx hy)).1]
    refine ⟨Z, ?_⟩
    filter_upwards [eq, hα] with x ⟨i, e⟩ hx
    rw [← e, ← integral_const_mul, ← integral_const_mul]
    constructor
    · refine integral_mono_ae (Z.const_mul _) i ?_
      filter_upwards [hβ] with y hy
      rw [← Real.exp_add, split]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (ip x y hx hy)).1])
    · refine integral_mono_ae i (Z.const_mul _) ?_
      filter_upwards [hβ] with y hy
      rw [← Real.exp_add, split]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (ip x y hx hy)).2])
  obtain ⟨Zi, A⟩ := rows h hq hν
  obtain ⟨Wi, B⟩ := rows h.swap hν hq
  set Z := ∫ y, Real.exp (-(g y / ε.1)) ∂ν.meas with hZ
  set W := ∫ x, Real.exp (-(f x / ε.1)) ∂q.meas with hW
  have Z0 : 0 < Z := integral_exp_pos Zi
  have W0 : 0 < W := integral_exp_pos Wi
  -- `Z W` is between `e^{-C}` and `e^{C}`
  have B' : ∀ᵐ y ∂ν.meas, Real.exp (-C) / W ≤ Real.exp (-(g y / ε.1)) ∧
      Real.exp (-(g y / ε.1)) ≤ Real.exp C / W := by
    filter_upwards [B] with y hy
    have p := Real.exp_pos (g y / ε.1)
    rw [Real.exp_neg C, Real.exp_neg (g y / ε.1)]
    rw [Real.exp_neg C] at hy
    constructor
    · rw [div_le_iff₀ W0, ← div_eq_inv_mul, le_div_iff₀ p, inv_mul_le_iff₀ (Real.exp_pos C)]
      exact hy.2
    · rw [le_div_iff₀ W0, ← div_eq_inv_mul, div_le_iff₀ p]
      have h1 := hy.1
      rwa [inv_mul_le_iff₀ (Real.exp_pos C)] at h1
  have ZW : Real.exp (-C) ≤ Z * W ∧ Z * W ≤ Real.exp C := by
    have lo : Real.exp (-C) / W ≤ Z := by
      refine le_trans (le_of_eq (by simp)) (integral_mono_ae (integrable_const (Real.exp (-C) / W)) Zi ?_)
      exact B'.mono fun y hy => hy.1
    have up : Z ≤ Real.exp C / W := by
      refine (integral_mono_ae Zi (integrable_const (Real.exp C / W)) (B'.mono fun y hy => hy.2)).trans_eq (by simp)
    exact ⟨(div_le_iff₀ W0).1 lo, (le_div_iff₀ W0).1 up⟩
  have P1 : ∀ᵐ z ∂q.meas.prod ν.meas, Real.exp (-C) * Z ≤ Real.exp (f z.1 / ε.1) ∧
      Real.exp (f z.1 / ε.1) ≤ Real.exp C * Z := Measure.quasiMeasurePreserving_fst.ae A
  have P2 : ∀ᵐ z ∂q.meas.prod ν.meas, Real.exp (-C) * W ≤ Real.exp (g z.2 / ε.1) ∧
      Real.exp (g z.2 / ε.1) ≤ Real.exp C * W := Measure.quasiMeasurePreserving_snd.ae B
  filter_upwards [P1, P2] with z h1 h2
  rw [abs_le]
  constructor
  · rw [← Real.exp_le_exp, Real.exp_add]
    have e : Real.exp (-(3 * C)) = Real.exp (-C) * Real.exp (-C) * Real.exp (-C) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-(3 * C)) = Real.exp (-C) * Real.exp (-C) * Real.exp (-C) := e
      _ ≤ Real.exp (-C) * Real.exp (-C) * (Z * W) := mul_le_mul_of_nonneg_left ZW.1 (by positivity)
      _ = (Real.exp (-C) * Z) * (Real.exp (-C) * W) := by ring
      _ ≤ _ := mul_le_mul h1.1 h2.1 (mul_nonneg (Real.exp_pos _).le W0.le) (Real.exp_pos _).le
  · rw [← Real.exp_le_exp, Real.exp_add]
    have e : Real.exp (3 * C) = Real.exp C * Real.exp C * Real.exp C := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ ≤ (Real.exp C * Z) * (Real.exp C * W) :=
          mul_le_mul h1.2 h2.2 (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le Z0.le)
      _ = Real.exp C * Real.exp C * (Z * W) := by ring
      _ ≤ Real.exp C * Real.exp C * Real.exp C := mul_le_mul_of_nonneg_left ZW.2 (by positivity)
      _ = _ := e.symm

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **The second order estimate**: `c` is the cost divided by the coefficient, `(φ,ψ)` and `(φs,ψs)` are the
potentials, divided by the coefficient, of the two problems, and the last four hypotheses are the marginal equations -/
lemma abs_value_sub_le {ρ : α → ℝ} {σ : β → ℝ} {M s C : ℝ} (hρ : Measurable ρ) (hσ : Measurable σ)
    (hρM : ∀ x, |ρ x| ≤ M) (hσM : ∀ y, |σ y| ≤ M) (hρ0 : ∫ x, ρ x ∂μ = 0) (hσ0 : ∫ y, σ y ∂ν = 0)
    (M0 : 0 ≤ M) (s0 : s ≠ 0) (sM : |s| * M ≤ 1 / 2)
    {c : α × β → ℝ} (cm : Measurable c) (hc : ∀ᵐ z ∂μ.prod ν, |c z| ≤ C)
    {φ φs : α → ℝ} {ψ ψs : β → ℝ} (φm : Measurable φ) (φsm : Measurable φs) (ψm : Measurable ψ)
    (ψsm : Measurable ψs) (φi : Integrable φ μ) (φsi : Integrable φs μ) (ψi : Integrable ψ ν)
    (ψsi : Integrable ψs ν) (ub : ∀ᵐ z ∂μ.prod ν, |φ z.1 + ψ z.2| ≤ 3 * C)
    (ubs : ∀ᵐ z ∂μ.prod ν, |φs z.1 + ψs z.2| ≤ 3 * C)
    (hK1 : ∀ w : α → ℝ, Integrable w μ →
      ∫ z, Real.exp (c z - (φ z.1 + ψ z.2)) * w z.1 ∂μ.prod ν = ∫ x, w x ∂μ)
    (hK2 : ∀ w : β → ℝ, Integrable w ν →
      ∫ z, Real.exp (c z - (φ z.1 + ψ z.2)) * w z.2 ∂μ.prod ν = ∫ y, w y ∂ν)
    (hKs1 : ∀ w : α → ℝ, Integrable w μ →
      ∫ z, Real.exp (c z - (φs z.1 + ψs z.2)) * ((1 + s * ρ z.1) * (1 + s * σ z.2)) * w z.1 ∂μ.prod ν
        = ∫ x, (1 + s * ρ x) * w x ∂μ)
    (hKs2 : ∀ w : β → ℝ, Integrable w ν →
      ∫ z, Real.exp (c z - (φs z.1 + ψs z.2)) * ((1 + s * ρ z.1) * (1 + s * σ z.2)) * w z.2 ∂μ.prod ν
        = ∫ y, (1 + s * σ y) * w y ∂ν) :
    |(∫ x, (1 + s * ρ x) * φs x ∂μ + ∫ y, (1 + s * σ y) * ψs y ∂ν) - (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν)
        - s * (∫ x, φ x * ρ x ∂μ + ∫ y, ψ y * σ y ∂ν)|
      ≤ (2 * (M ^ 2 / (Real.exp (-(4 * C)) / 4 * (Real.exp (-(6 * C)) / 2)) ^ 2
          + 27 * M ^ 2 / (Real.exp (-(4 * C)) / 4 * (Real.exp (-(6 * C)) / 2))) + M ^ 2 + 27 * M ^ 2) * s ^ 2 := by
  set m := μ.prod ν with hm
  set κ := Real.exp (-(4 * C)) / 4 * (Real.exp (-(6 * C)) / 2) with hκ
  have κ0 : 0 < κ := by positivity
  set K : α × β → ℝ := fun z => c z - (φ z.1 + ψ z.2) with hK
  set Ks : α × β → ℝ := fun z => c z - (φs z.1 + ψs z.2) with hKs
  set d : α × β → ℝ := fun z => (1 + s * ρ z.1) * (1 + s * σ z.2) with hd
  have Km : Measurable K := cm.sub ((φm.comp measurable_fst).add (ψm.comp measurable_snd))
  have Ksm : Measurable Ks := cm.sub ((φsm.comp measurable_fst).add (ψsm.comp measurable_snd))
  have dmm : Measurable d :=
    ((hρ.comp measurable_fst).const_mul s |>.const_add 1).mul
      ((hσ.comp measurable_snd).const_mul s |>.const_add 1)
  have W : ∀ z, 1 / 4 ≤ d z ∧ d z ≤ 9 / 4 := fun z => by
    refine weight_bounds ?_ ?_
    · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hρM _) (abs_nonneg _)).trans sM
    · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hσM _) (abs_nonneg _)).trans sM
  have d0 : ∀ z, 0 ≤ d z := fun z => le_trans (by norm_num) (W z).1
  have Kb : ∀ᵐ z ∂m, K z ≤ 4 * C := by
    filter_upwards [hc, ub] with z h1 h2
    have h3 := (le_abs_self _).trans h1
    have h4 := neg_abs_le (φ z.1 + ψ z.2)
    change c z - (φ z.1 + ψ z.2) ≤ _
    linarith
  have Ksb : ∀ᵐ z ∂m, -(4 * C) ≤ Ks z ∧ Ks z ≤ 4 * C := by
    filter_upwards [hc, ubs] with z h1 h2
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    change -(4 * C) ≤ c z - (φs z.1 + ψs z.2) ∧ c z - (φs z.1 + ψs z.2) ≤ 4 * C
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have expi : ∀ (E : α × β → ℝ), Measurable E → (∀ᵐ z ∂m, E z ≤ 4 * C) → Integrable (fun z => Real.exp (E z)) m := by
    intro E Em Eb
    refine (integrable_const (Real.exp (4 * C))).mono' (Real.measurable_exp.comp Em).aestronglyMeasurable ?_
    filter_upwards [Eb] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 hz
  have eK : Integrable (fun z => Real.exp (K z)) m := expi K Km Kb
  have eKs : Integrable (fun z => Real.exp (Ks z)) m := expi Ks Ksm (Ksb.mono fun _ h => h.2)
  have edi : ∀ (E : α × β → ℝ), Integrable (fun z => Real.exp (E z)) m →
      Integrable (fun z => Real.exp (E z) * d z) m := by
    intro E hE
    refine hE.mul_bdd (c := 9 / 4) dmm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (d0 z)]
    exact (W z).2
  -- the differences of the potentials
  set F : α → ℝ := fun x => φ x - φs x with hF
  set G : β → ℝ := fun y => ψ y - ψs y with hG
  have Fm : Measurable F := φm.sub φsm
  have Gm : Measurable G := ψm.sub ψsm
  have hb : ∀ᵐ z ∂m, |F z.1 + G z.2| ≤ 6 * C := by
    filter_upwards [ub, ubs] with z h1 h2
    have e : F z.1 + G z.2 = (φ z.1 + ψ z.2) - (φs z.1 + ψs z.2) := by
      change (φ z.1 - φs z.1) + (ψ z.2 - ψs z.2) = _
      ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  have hb1 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, |F x + G y| ≤ 6 * C := Measure.ae_ae_of_ae_prod hb
  have Fb : MemLp F ⊤ μ := by
    have hS : MeasurableSet {z : α × β | |F z.1 + G z.2| ≤ 6 * C} :=
      measurableSet_le (show Measurable fun z : α × β => |F z.1 + G z.2| from
        ((Fm.comp measurable_fst).add (Gm.comp measurable_snd)).norm) measurable_const
    have h2 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, |F x + G y| ≤ 6 * C := (Measure.ae_ae_comm hS).1 hb1
    obtain ⟨y, hy⟩ := h2.exists
    refine memLp_top_of_bound Fm.aestronglyMeasurable (6 * C + |G y|) (hy.mono fun x hx => ?_)
    rw [Real.norm_eq_abs]
    have := abs_sub (F x + G y) (G y)
    rw [add_sub_cancel_right] at this
    linarith
  have Gb : MemLp G ⊤ ν := by
    obtain ⟨x, hx⟩ := hb1.exists
    refine memLp_top_of_bound Gm.aestronglyMeasurable (6 * C + |F x|) (hx.mono fun y hy => ?_)
    rw [Real.norm_eq_abs]
    have := abs_sub (F x + G y) (F x)
    rw [add_sub_cancel_left] at this
    linarith
  set VF := ∫ x, (F x - ∫ x, F x ∂μ) ^ 2 ∂μ with hVF
  set VG := ∫ y, (G y - ∫ y, G y ∂ν) ^ 2 ∂ν with hVG
  have VF0 : 0 ≤ VF := integral_nonneg fun _ => sq_nonneg _
  have VG0 : 0 ≤ VG := integral_nonneg fun _ => sq_nonneg _
  have hsq : Integrable (fun z : α × β => (F z.1 + G z.2) ^ 2) m := by
    have Fm' : Measurable fun z : α × β => (F z.1 + G z.2) ^ 2 :=
      ((Fm.comp measurable_fst).add (Gm.comp measurable_snd)).pow_const 2
    refine (integrable_const ((6 * C) ^ 2)).mono' Fm'.aestronglyMeasurable (hb.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have Vle : VF + VG ≤ ∫ z, (F z.1 + G z.2) ^ 2 ∂m := var_add_le_integral_sq Fb Gb
  have F1 : Integrable F μ := Fb.integrable le_top
  have G1 : Integrable G ν := Gb.integrable le_top
  -- the values
  set D := ∫ x, φ x * ρ x ∂μ + ∫ y, ψ y * σ y ∂ν with hD
  set Ds := ∫ x, φs x * ρ x ∂μ + ∫ y, ψs y * σ y ∂ν with hDs
  set E := ∫ z, Real.exp (K z) * (ρ z.1 * σ z.2) ∂m with hE
  have ρi : Integrable ρ μ := integrable_of_bound hρ hρM
  have σi : Integrable σ ν := integrable_of_bound hσ hσM
  have mass : ∫ z, Real.exp (K z) ∂m = 1 := by
    have h := hK1 (fun _ => 1) (integrable_const _)
    simpa using h
  have ρσ : ∀ z : α × β, |ρ z.1 * σ z.2| ≤ M ^ 2 := fun z => by
    rw [abs_mul, sq]
    exact mul_le_mul (hρM _) (hσM _) (abs_nonneg _) M0
  have ρσm : Measurable fun z : α × β => ρ z.1 * σ z.2 := (hρ.comp measurable_fst).mul (hσ.comp measurable_snd)
  have eKρσ : Integrable (fun z => Real.exp (K z) * (ρ z.1 * σ z.2)) m := integrable_mul_bound eK ρσm ρσ
  have E1 : |E| ≤ M ^ 2 := by
    rw [hE, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (eK.mul_const (M ^ 2)) (ae_of_all _ fun z => ?_)).trans_eq ?_
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (ρσ z) (Real.exp_pos _).le
    · rw [integral_mul_const, mass, one_mul]
  have Kdv : ∫ z, Real.exp (K z) * d z ∂m = 1 + s ^ 2 * E := by
    have i1 : Integrable (fun z => Real.exp (K z) * ρ z.1) m :=
      integrable_mul_bound eK (hρ.comp measurable_fst) fun z => hρM _
    have i2 : Integrable (fun z => Real.exp (K z) * σ z.2) m :=
      integrable_mul_bound eK (hσ.comp measurable_snd) fun z => hσM _
    have e : (fun z => Real.exp (K z) * d z) = fun z => Real.exp (K z) + s * (Real.exp (K z) * ρ z.1)
        + s * (Real.exp (K z) * σ z.2) + s ^ 2 * (Real.exp (K z) * (ρ z.1 * σ z.2)) := by
      funext z; simp only [hd]; ring
    have j1 : Integrable (fun z => Real.exp (K z) + s * (Real.exp (K z) * ρ z.1)) m := eK.add (i1.const_mul s)
    have j2 : Integrable (fun z => Real.exp (K z) + s * (Real.exp (K z) * ρ z.1)
        + s * (Real.exp (K z) * σ z.2)) m := j1.add (i2.const_mul s)
    have m1 : ∫ z, Real.exp (K z) * ρ z.1 ∂m = 0 := (hK1 ρ ρi).trans hρ0
    have m2 : ∫ z, Real.exp (K z) * σ z.2 ∂m = 0 := (hK2 σ σi).trans hσ0
    rw [e, integral_add j2 (eKρσ.const_mul _), integral_add j1 (i2.const_mul s),
      integral_add eK (i1.const_mul s), integral_const_mul, integral_const_mul, integral_const_mul,
      mass, m1, m2, ← hE]
    ring
  have udi := integral_add_mul_weight (s := s) hρ hσ hρM hσM hρ0 hσ0 φi ψi
  have usdi := integral_add_mul_weight (s := s) hρ hσ hρM hσM hρ0 hσ0 φsi ψsi
  have udv : ∫ z, (φ z.1 + ψ z.2) * d z ∂m = (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) + s * D := by
    rw [udi.2, integral_weight φi hρ hρM, integral_weight ψi hσ hσM, hD]
    ring
  set Vv := ∫ x, (1 + s * ρ x) * φs x ∂μ + ∫ y, (1 + s * σ y) * ψs y ∂ν with hVv
  have Vsv : Vv = (∫ x, φs x ∂μ + ∫ y, ψs y ∂ν) + s * Ds := by
    rw [hVv, integral_weight φsi hρ hρM, integral_weight ψsi hσ hσM, hDs]
    ring
  -- the first inequality: the dual functional of the second problem at the potentials of the first one
  have gap : κ * (VF + VG) ≤ (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) + s * D + s ^ 2 * E - Vv := by
    have FG := integral_add_mul_weight (s := s) hρ hσ hρM hσM hρ0 hσ0 F1 G1
    have Kd := edi K eK
    have Ksd := edi Ks eKs
    have wm : AEStronglyMeasurable (fun z => Real.exp (Ks z) * d z) m :=
      ((Real.measurable_exp.comp Ksm).mul dmm).aestronglyMeasurable
    have wb : ∀ᵐ z ∂m, ‖Real.exp (Ks z) * d z‖ ≤ Real.exp (4 * C) * (9 / 4) := by
      filter_upwards [Ksb] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (d0 z))]
      exact mul_le_mul (Real.exp_le_exp.2 hz.2) (W z).2 (d0 z) (Real.exp_pos _).le
    have lin : ∫ z, Real.exp (Ks z) * d z * (F z.1 + G z.2) ∂m = ∫ z, (F z.1 + G z.2) * d z ∂m := by
      have i1 : Integrable (fun z => Real.exp (Ks z) * d z * F z.1) m := (F1.comp_fst ν).bdd_mul wm wb
      have i2 : Integrable (fun z => Real.exp (Ks z) * d z * G z.2) m := (G1.comp_snd μ).bdd_mul wm wb
      have s1 : ∫ z, Real.exp (Ks z) * d z * F z.1 ∂m = ∫ x, (1 + s * ρ x) * F x ∂μ := hKs1 F F1
      have s2 : ∫ z, Real.exp (Ks z) * d z * G z.2 ∂m = ∫ y, (1 + s * σ y) * G y ∂ν := hKs2 G G1
      simp only [mul_add]
      rw [integral_add i1 i2, s1, s2, ← FG.2]
    have lini : Integrable (fun z => Real.exp (Ks z) * d z * (F z.1 + G z.2)) m := by
      have e : (fun z => Real.exp (Ks z) * d z * (F z.1 + G z.2))
          = fun z => Real.exp (Ks z) * ((F z.1 + G z.2) * d z) := by funext z; ring
      rw [e]
      refine FG.1.bdd_mul (c := Real.exp (4 * C)) (Real.measurable_exp.comp Ksm).aestronglyMeasurable ?_
      filter_upwards [Ksb] with z hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 hz.2
    have FGd : Integrable (fun z => (F z.1 + G z.2) * d z) m := FG.1
    have J1 : Integrable (fun z => (F z.1 + G z.2) * d z + (Real.exp (K z) * d z - Real.exp (Ks z) * d z)) m :=
      FGd.add (Kd.sub Ksd)
    have J2 : Integrable (fun z => (F z.1 + G z.2) * d z - Real.exp (Ks z) * d z * (F z.1 + G z.2)) m :=
      FGd.sub lini
    have J3 : ∫ z, (F z.1 + G z.2) * d z - Real.exp (Ks z) * d z * (F z.1 + G z.2) ∂m = 0 := by
      rw [integral_sub FGd lini, lin, sub_self]
    have mass_s : ∫ z, Real.exp (Ks z) * d z ∂m = 1 := by
      have h := hKs1 (fun _ => 1) (integrable_const _)
      simp only [mul_one] at h
      exact h.trans (integral_weight_one hρ hρM hρ0)
    have eq1 : (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) + s * D + s ^ 2 * E - Vv
        = ∫ z, (F z.1 + G z.2) * d z + (Real.exp (K z) * d z - Real.exp (Ks z) * d z) ∂m := by
      have ui : Integrable (fun z => (φ z.1 + ψ z.2) * d z) m := udi.1
      have usi : Integrable (fun z => (φs z.1 + ψs z.2) * d z) m := usdi.1
      have e1 : ∫ z, (F z.1 + G z.2) * d z ∂m
          = ∫ z, (φ z.1 + ψ z.2) * d z ∂m - ∫ z, (φs z.1 + ψs z.2) * d z ∂m := by
        rw [← integral_sub ui usi]
        exact integral_congr_ae (ae_of_all _ fun z => by simp only [hF, hG]; ring)
      have e2 : ∫ z, (Real.exp (K z) * d z - Real.exp (Ks z) * d z) ∂m = s ^ 2 * E := by
        rw [integral_sub Kd Ksd, mass_s, Kdv]; ring
      have e3 : ∫ z, (F z.1 + G z.2) * d z + (Real.exp (K z) * d z - Real.exp (Ks z) * d z) ∂m
          = ∫ z, (F z.1 + G z.2) * d z ∂m + ∫ z, (Real.exp (K z) * d z - Real.exp (Ks z) * d z) ∂m :=
        integral_add FGd (Kd.sub Ksd)
      have e4 : ∫ z, (φs z.1 + ψs z.2) * d z ∂m = Vv := usdi.2
      rw [e3, e1, e2, e4, udv]
      ring
    have step : ∫ z, κ * (F z.1 + G z.2) ^ 2 ∂m ≤
        ∫ z, ((F z.1 + G z.2) * d z + (Real.exp (K z) * d z - Real.exp (Ks z) * d z))
          - ((F z.1 + G z.2) * d z - Real.exp (Ks z) * d z * (F z.1 + G z.2)) ∂m := by
      refine integral_mono_ae (hsq.const_mul _) (J1.sub J2) ?_
      filter_upwards [hb, Ksb] with z h1 h2
      have e : Real.exp (K z) = Real.exp (Ks z) * Real.exp (-(F z.1 + G z.2)) := by
        rw [← Real.exp_add]
        congr 1
        change c z - (φ z.1 + ψ z.2) = c z - (φs z.1 + ψs z.2) + -((φ z.1 - φs z.1) + (ψ z.2 - ψs z.2))
        ring
      have t := sq_le_exp_remainder h1
      have k1 : Real.exp (-(4 * C)) / 4 ≤ Real.exp (Ks z) * d z := by
        have h3 := Real.exp_le_exp.2 h2.1
        calc Real.exp (-(4 * C)) / 4 = Real.exp (-(4 * C)) * (1 / 4) := by ring
          _ ≤ Real.exp (Ks z) * d z := mul_le_mul h3 (W z).1 (by norm_num) (Real.exp_pos _).le
      have k2 := mul_le_mul k1 t (mul_nonneg (by positivity) (sq_nonneg _))
        (mul_nonneg (Real.exp_pos _).le (d0 z))
      calc κ * (F z.1 + G z.2) ^ 2
          = Real.exp (-(4 * C)) / 4 * (Real.exp (-(6 * C)) / 2 * (F z.1 + G z.2) ^ 2) := by rw [hκ]; ring
        _ ≤ Real.exp (Ks z) * d z * ((F z.1 + G z.2) + Real.exp (-(F z.1 + G z.2)) - 1) := k2
        _ = _ := by rw [e]; ring
    rw [integral_sub J1 J2, J3, sub_zero, ← eq1, integral_const_mul] at step
    exact (mul_le_mul_of_nonneg_left Vle κ0.le).trans step
  -- the second inequality, the total mass, and Young's inequality
  have low : ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν
      ≤ ∫ x, φs x ∂μ + ∫ y, ψs y ∂ν + (∫ z, Real.exp (Ks z) ∂m - 1) :=
    value_le_of_marginals Km (fun z => by simp only [hK, hKs]; ring) eK eKs Kb hK1 hK2 Fb Gb φi φsi ψi ψsi
  have E2 : |∫ z, Real.exp (Ks z) ∂m - 1| ≤ 26 * M ^ 2 * s ^ 2 :=
    abs_mass_sub_one_le hρ hσ hρM hσM hρ0 hσ0 M0 sM eKs hKs1 hKs2
  have DD : ∀ k > 0, |D - Ds| ≤ k / 2 * (VF + VG) + M ^ 2 / k := by
    intro k hk
    have e1 : ∫ x, F x * ρ x ∂μ = ∫ x, φ x * ρ x ∂μ - ∫ x, φs x * ρ x ∂μ := by
      rw [← integral_sub (integrable_mul_bound φi hρ hρM) (integrable_mul_bound φsi hρ hρM)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [hF]; ring)
    have e2 : ∫ y, G y * σ y ∂ν = ∫ y, ψ y * σ y ∂ν - ∫ y, ψs y * σ y ∂ν := by
      rw [← integral_sub (integrable_mul_bound ψi hσ hσM) (integrable_mul_bound ψsi hσ hσM)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [hG]; ring)
    have DDs : D - Ds = ∫ x, F x * ρ x ∂μ + ∫ y, G y * σ y ∂ν := by
      rw [e1, e2, hD, hDs]; ring
    have h1 := abs_integral_mul_le Fb hρ hρM hρ0 hk
    have h2 := abs_integral_mul_le Gb hσ hσM hσ0 hk
    rw [DDs]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← hVF, ← hVG]
    ring
  exact perturbation_arith κ0 s0 (add_nonneg VF0 VG0) E1 gap Vsv low E2 DD

end Variation

end SGF
