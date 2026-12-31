module

public import SinkhornGradientFlow.DefsB.Rest4

/-!
# Lemma C.2, the energy coefficients: the perturbation estimate behind the first variation

Manuscript lines 15721–15737. Two entropic problems with the same bounded cost, the second one with marginals
`(1 + sρ) μ` and `(1 + sσ) ν`: the second value differs from the first one by `s (∫ φ ρ dμ + ∫ ψ σ dν)` up to
`O(s²)`, where `(φ,ψ)` are the potentials of the first problem. The potentials are used only through the two
marginal equations and a bound of their sum.
-/

public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace SGF

namespace Variation

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- an integrable function times a bounded one -/
lemma integrable_mul_bound {γ : Type*} [MeasurableSpace γ] {m : Measure γ} {a w : γ → ℝ} {M : ℝ}
    (ha : Integrable a m) (hw : Measurable w) (hb : ∀ x, |w x| ≤ M) : Integrable (fun x => a x * w x) m :=
  ha.mul_bdd hw.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))

/-- a bounded measurable function is integrable -/
lemma integrable_of_bound {γ : Type*} [MeasurableSpace γ] {m : Measure γ} [IsFiniteMeasure m] {w : γ → ℝ} {M : ℝ}
    (hw : Measurable w) (hb : ∀ x, |w x| ≤ M) : Integrable w m :=
  (integrable_const M).mono' hw.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))

/-- the integral against the weight `1 + s w` -/
lemma integral_weight {γ : Type*} [MeasurableSpace γ] {m : Measure γ} {a w : γ → ℝ} {M s : ℝ}
    (ha : Integrable a m) (hw : Measurable w) (hb : ∀ x, |w x| ≤ M) :
    ∫ x, (1 + s * w x) * a x ∂m = ∫ x, a x ∂m + s * ∫ x, a x * w x ∂m := by
  rw [← integral_const_mul, ← integral_add ha ((integrable_mul_bound ha hw hb).const_mul s)]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- an integrable function times the weight `1 + s w` -/
lemma integrable_weight {γ : Type*} [MeasurableSpace γ] {m : Measure γ} {a w : γ → ℝ} {M s : ℝ}
    (ha : Integrable a m) (hw : Measurable w) (hb : ∀ x, |w x| ≤ M) :
    Integrable (fun x => (1 + s * w x) * a x) m := by
  refine (ha.add ((integrable_mul_bound ha hw hb).const_mul s)).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply]; ring

/-- the weight has mass one -/
lemma integral_weight_one {γ : Type*} [MeasurableSpace γ] {m : Measure γ} [IsProbabilityMeasure m] {w : γ → ℝ}
    {M s : ℝ} (hw : Measurable w) (hb : ∀ x, |w x| ≤ M) (h0 : ∫ x, w x ∂m = 0) :
    ∫ x, (1 + s * w x) ∂m = 1 := by
  have i : Integrable w m := integrable_of_bound hw hb
  rw [integral_add (integrable_const _) (i.const_mul s), integral_const_mul, h0]
  simp

/-- the product of the two weights lies in `[1/4, 9/4]` -/
lemma weight_bounds {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    1 / 4 ≤ (1 + a) * (1 + b) ∧ (1 + a) * (1 + b) ≤ 9 / 4 := by
  have h1 := abs_le.1 ha
  have h2 := abs_le.1 hb
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- the integral of a sum of functions of one variable against the product weight -/
lemma integral_add_mul_weight {ρ : α → ℝ} {σ : β → ℝ} {M s : ℝ} (hρ : Measurable ρ) (hσ : Measurable σ)
    (hρM : ∀ x, |ρ x| ≤ M) (hσM : ∀ y, |σ y| ≤ M) (hρ0 : ∫ x, ρ x ∂μ = 0) (hσ0 : ∫ y, σ y ∂ν = 0)
    {a : α → ℝ} {b : β → ℝ} (ha : Integrable a μ) (hb : Integrable b ν) :
    Integrable (fun z => (a z.1 + b z.2) * ((1 + s * ρ z.1) * (1 + s * σ z.2))) (μ.prod ν) ∧
      ∫ z, (a z.1 + b z.2) * ((1 + s * ρ z.1) * (1 + s * σ z.2)) ∂μ.prod ν
        = ∫ x, (1 + s * ρ x) * a x ∂μ + ∫ y, (1 + s * σ y) * b y ∂ν := by
  have a1 := integrable_weight (s := s) ha hρ hρM
  have b1 := integrable_weight (s := s) hb hσ hσM
  have one1 : Integrable (fun x => 1 + s * ρ x) μ :=
    (integrable_const 1).add ((integrable_of_bound hρ hρM).const_mul s)
  have one2 : Integrable (fun y => 1 + s * σ y) ν :=
    (integrable_const 1).add ((integrable_of_bound hσ hσM).const_mul s)
  have p1 := a1.mul_prod one2
  have p2 := one1.mul_prod b1
  have e : (fun z : α × β => (a z.1 + b z.2) * ((1 + s * ρ z.1) * (1 + s * σ z.2))) = fun z =>
      ((1 + s * ρ z.1) * a z.1) * (1 + s * σ z.2) + (1 + s * ρ z.1) * ((1 + s * σ z.2) * b z.2) := by
    funext z; ring
  rw [e]
  refine ⟨p1.add p2, ?_⟩
  rw [integral_add p1 p2, integral_prod_mul (fun x => (1 + s * ρ x) * a x) fun y => 1 + s * σ y,
    integral_prod_mul (fun x => 1 + s * ρ x) fun y => (1 + s * σ y) * b y,
    integral_weight_one hρ hρM hρ0, integral_weight_one hσ hσM hσ0, mul_one, one_mul]

/-- the second order lower bound of the exponential on a bounded set -/
lemma sq_le_exp_remainder {h H : ℝ} (hh : |h| ≤ H) : Real.exp (-H) / 2 * h ^ 2 ≤ h + Real.exp (-h) - 1 := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans hh
  have e1 : Real.exp (-H) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 H0)
  rcases le_total h 0 with c | c
  · have q := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 c)
    have : Real.exp (-H) / 2 * h ^ 2 ≤ 1 / 2 * h ^ 2 := by gcongr
    nlinarith
  · have key : ∀ u : ℝ, 0 ≤ u → u ^ 2 / 2 * Real.exp (-u) ≤ u + Real.exp (-u) - 1 := by
      intro u hu
      have m : MonotoneOn (fun u : ℝ => (u - 1) * Real.exp u - u ^ 2 / 2) (Ici 0) := by
        have d : ∀ x : ℝ, HasDerivAt (fun u : ℝ => (u - 1) * Real.exp u - u ^ 2 / 2) (x * Real.exp x - x) x := by
          intro x
          have h1 := ((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)
          have h2 := (hasDerivAt_pow 2 x).div_const 2
          refine (h1.sub h2).congr_deriv ?_
          simp only [id_eq]
          push_cast
          ring
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [interior_Ici] at hx
        have x0 : (0 : ℝ) < x := hx
        rw [(d x).deriv]
        have := Real.one_le_exp x0.le
        nlinarith
      have h := m (self_mem_Ici) hu hu
      simp only [zero_sub, Real.exp_zero, mul_one] at h
      have e : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h' : u ^ 2 / 2 - 1 ≤ (u - 1) * Real.exp u := by norm_num at h; linarith
      have := mul_le_mul_of_nonneg_right h' (Real.exp_pos (-u)).le
      rw [mul_assoc, e, mul_one, sub_mul, one_mul] at this
      linarith
    have h1 := key h c
    have h2 : Real.exp (-H) ≤ Real.exp (-h) :=
      Real.exp_le_exp.2 (neg_le_neg ((le_abs_self _).trans hh))
    refine le_trans ?_ h1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (h ^ 2)]
    gcongr

/-- the variances of two bounded functions are at most the second moment of their sum under the product -/
lemma var_add_le_integral_sq {F : α → ℝ} {G : β → ℝ}
    (hF : MemLp F ⊤ μ) (hG : MemLp G ⊤ ν) :
    (∫ x, (F x - ∫ x, F x ∂μ) ^ 2 ∂μ) + (∫ y, (G y - ∫ y, G y ∂ν) ^ 2 ∂ν) ≤
      ∫ z, (F z.1 + G z.2) ^ 2 ∂μ.prod ν := by
  set a := ∫ x, F x ∂μ with ha
  set c := ∫ y, G y ∂ν with hc
  have F1 : MemLp (fun x => F x - a) 2 μ := (hF.mono_exponent le_top).sub (memLp_const a)
  have G1 : MemLp (fun y => G y - c) 2 ν := (hG.mono_exponent le_top).sub (memLp_const c)
  have F0 : ∫ x, (F x - a) ∂μ = 0 := by
    rw [integral_sub (hF.integrable le_top) (integrable_const _), integral_const, probReal_univ, one_smul,
      ← ha, sub_self]
  have G0 : ∫ y, (G y - c) ∂ν = 0 := by
    rw [integral_sub (hG.integrable le_top) (integrable_const _), integral_const, probReal_univ, one_smul,
      ← hc, sub_self]
  have i1 : Integrable (fun z : α × β => (F z.1 - a) ^ 2) (μ.prod ν) := F1.integrable_sq.comp_fst ν
  have i2 : Integrable (fun z : α × β => (G z.2 - c) ^ 2) (μ.prod ν) := G1.integrable_sq.comp_snd μ
  have i3 : Integrable (fun z : α × β => 2 * ((F z.1 - a) * (G z.2 - c))) (μ.prod ν) :=
    ((F1.integrable one_le_two).mul_prod (G1.integrable one_le_two)).const_mul 2
  have i4 : Integrable (fun z : α × β => 2 * (a + c) * (F z.1 - a)) (μ.prod ν) :=
    ((F1.integrable one_le_two).comp_fst ν).const_mul _
  have i5 : Integrable (fun z : α × β => 2 * (a + c) * (G z.2 - c)) (μ.prod ν) :=
    ((G1.integrable one_le_two).comp_snd μ).const_mul _
  have e : (fun z : α × β => (F z.1 + G z.2) ^ 2) = fun z => (F z.1 - a) ^ 2 + (G z.2 - c) ^ 2 +
      2 * ((F z.1 - a) * (G z.2 - c)) + 2 * (a + c) * (F z.1 - a) + 2 * (a + c) * (G z.2 - c) + (a + c) ^ 2 := by
    funext z; ring
  have j1 : Integrable (fun z : α × β => (F z.1 - a) ^ 2 + (G z.2 - c) ^ 2) (μ.prod ν) := i1.add i2
  have j2 : Integrable (fun z : α × β => (F z.1 - a) ^ 2 + (G z.2 - c) ^ 2 +
      2 * ((F z.1 - a) * (G z.2 - c))) (μ.prod ν) := j1.add i3
  have j3 : Integrable (fun z : α × β => (F z.1 - a) ^ 2 + (G z.2 - c) ^ 2 +
      2 * ((F z.1 - a) * (G z.2 - c)) + 2 * (a + c) * (F z.1 - a)) (μ.prod ν) := j2.add i4
  have j4 : Integrable (fun z : α × β => (F z.1 - a) ^ 2 + (G z.2 - c) ^ 2 +
      2 * ((F z.1 - a) * (G z.2 - c)) + 2 * (a + c) * (F z.1 - a) + 2 * (a + c) * (G z.2 - c)) (μ.prod ν) :=
    j3.add i5
  have s1 : ∫ z, (F z.1 - a) ^ 2 ∂μ.prod ν = ∫ x, (F x - a) ^ 2 ∂μ := by
    rw [integral_fun_fst (fun x => (F x - a) ^ 2), probReal_univ, one_smul]
  have s2 : ∫ z, (G z.2 - c) ^ 2 ∂μ.prod ν = ∫ y, (G y - c) ^ 2 ∂ν := by
    rw [integral_fun_snd (fun y => (G y - c) ^ 2), probReal_univ, one_smul]
  have s3 : ∫ z, 2 * ((F z.1 - a) * (G z.2 - c)) ∂μ.prod ν = 0 := by
    rw [integral_const_mul, integral_prod_mul (fun x => F x - a) fun y => G y - c, F0, zero_mul, mul_zero]
  have s4 : ∫ z, 2 * (a + c) * (F z.1 - a) ∂μ.prod ν = 0 := by
    rw [integral_const_mul, integral_fun_fst (fun x => F x - a), F0, smul_zero, mul_zero]
  have s5 : ∫ z, 2 * (a + c) * (G z.2 - c) ∂μ.prod ν = 0 := by
    rw [integral_const_mul, integral_fun_snd (fun y => G y - c), G0, smul_zero, mul_zero]
  rw [e, integral_add j4 (integrable_const _), integral_add j3 i5, integral_add j2 i4, integral_add j1 i3,
    integral_add i1 i2, s1, s2, s3, s4, s5, integral_const, probReal_univ, one_smul]
  linarith [sq_nonneg (a + c)]

/-- Young's inequality for a bounded function against a weight of mean zero -/
lemma abs_integral_mul_le {γ : Type*} [MeasurableSpace γ] {m : Measure γ} [IsProbabilityMeasure m] {a w : γ → ℝ}
    {M : ℝ} (ha : MemLp a ⊤ m) (hw : Measurable w) (hb : ∀ x, |w x| ≤ M) (hw0 : ∫ x, w x ∂m = 0) {κ : ℝ}
    (hκ : 0 < κ) : |∫ x, a x * w x ∂m| ≤ κ / 2 * (∫ x, (a x - ∫ x, a x ∂m) ^ 2 ∂m) + M ^ 2 / (2 * κ) := by
  set av := ∫ x, a x ∂m with hav
  have a1 : MemLp (fun x => a x - av) 2 m := (ha.mono_exponent le_top).sub (memLp_const av)
  have wi : Integrable w m := integrable_of_bound hw hb
  have e : ∫ x, a x * w x ∂m = ∫ x, (a x - av) * w x ∂m := by
    have i1 := integrable_mul_bound (a1.integrable one_le_two) hw hb
    have e' : (fun x => a x * w x) = fun x => (a x - av) * w x + av * w x := by funext x; ring
    rw [e', integral_add i1 (wi.const_mul av), integral_const_mul, hw0, mul_zero, add_zero]
  rw [e]
  have i2 : Integrable (fun x => κ / 2 * (a x - av) ^ 2 + M ^ 2 / (2 * κ)) m :=
    (a1.integrable_sq.const_mul _).add (integrable_const _)
  have bd : ∀ x, ‖(a x - av) * w x‖ ≤ κ / 2 * (a x - av) ^ 2 + M ^ 2 / (2 * κ) := by
    intro x
    rw [Real.norm_eq_abs, abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)) ?_
    have key : |a x - av| * M * (2 * κ) ≤ κ ^ 2 * (a x - av) ^ 2 + M ^ 2 := by
      have := sq_nonneg (κ * |a x - av| - M)
      rw [← sq_abs (a x - av)]
      nlinarith
    rw [show κ / 2 * (a x - av) ^ 2 + M ^ 2 / (2 * κ)
      = (κ ^ 2 * (a x - av) ^ 2 + M ^ 2) / (2 * κ) by field_simp, le_div_iff₀ (by positivity)]
    exact key
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i2 (ae_of_all _ bd)).trans_eq ?_
  rw [integral_add (a1.integrable_sq.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]

/-- the dual functional of the first problem at the potentials of the second one -/
lemma value_le_of_marginals {K Ks : α × β → ℝ} {φ φs : α → ℝ} {ψ ψs : β → ℝ} (Km : Measurable K)
    (hKKs : ∀ z, Ks z = K z + ((φ z.1 - φs z.1) + (ψ z.2 - ψs z.2)))
    (eK : Integrable (fun z => Real.exp (K z)) (μ.prod ν)) (eKs : Integrable (fun z => Real.exp (Ks z)) (μ.prod ν))
    {B : ℝ} (Kb : ∀ᵐ z ∂μ.prod ν, K z ≤ B)
    (hK1 : ∀ w : α → ℝ, Integrable w μ → ∫ z, Real.exp (K z) * w z.1 ∂μ.prod ν = ∫ x, w x ∂μ)
    (hK2 : ∀ w : β → ℝ, Integrable w ν → ∫ z, Real.exp (K z) * w z.2 ∂μ.prod ν = ∫ y, w y ∂ν)
    (Fb : MemLp (fun x => φ x - φs x) ⊤ μ) (Gb : MemLp (fun y => ψ y - ψs y) ⊤ ν)
    (φi : Integrable φ μ) (φsi : Integrable φs μ) (ψi : Integrable ψ ν) (ψsi : Integrable ψs ν) :
    ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν
      ≤ ∫ x, φs x ∂μ + ∫ y, ψs y ∂ν + (∫ z, Real.exp (Ks z) ∂μ.prod ν - 1) := by
  set m := μ.prod ν with hm
  set F : α → ℝ := fun x => φ x - φs x with hF
  set G : β → ℝ := fun y => ψ y - ψs y with hG
  have F1 : Integrable F μ := Fb.integrable le_top
  have G1 : Integrable G ν := Gb.integrable le_top
  have p1 : Integrable (fun z : α × β => F z.1) m := F1.comp_fst ν
  have p2 : Integrable (fun z : α × β => G z.2) m := G1.comp_snd μ
  have eKb : ∀ᵐ z ∂m, ‖Real.exp (K z)‖ ≤ Real.exp B := by
    filter_upwards [Kb] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 hz
  have eKm := (Real.measurable_exp.comp Km).aestronglyMeasurable (μ := m)
  have j1 : Integrable (fun z => Real.exp (K z) * F z.1) m := p1.bdd_mul eKm eKb
  have j2 : Integrable (fun z => Real.exp (K z) * G z.2) m := p2.bdd_mul eKm eKb
  have mass : ∫ z, Real.exp (K z) ∂m = 1 := by
    have h := hK1 (fun _ => 1) (integrable_const _)
    simpa using h
  have lin0 : ∫ z, Real.exp (K z) * (F z.1 + G z.2) ∂m = ∫ x, F x ∂μ + ∫ y, G y ∂ν := by
    simp only [mul_add]
    rw [integral_add j1 j2, hK1 F F1, hK2 G G1]
  have step : 0 ≤ ∫ z, (Real.exp (Ks z) - Real.exp (K z) - Real.exp (K z) * (F z.1 + G z.2)) ∂m := by
    refine integral_nonneg fun z => ?_
    have e : Real.exp (Ks z) = Real.exp (K z) * Real.exp (F z.1 + G z.2) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (hKKs z)
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (F z.1 + G z.2)) (Real.exp_pos (K z)).le
    rw [← e] at h1
    change 0 ≤ Real.exp (Ks z) - Real.exp (K z) - Real.exp (K z) * (F z.1 + G z.2)
    linarith
  have k1 : Integrable (fun z => Real.exp (Ks z) - Real.exp (K z)) m := eKs.sub eK
  have k2 : Integrable (fun z => Real.exp (K z) * (F z.1 + G z.2)) m := by
    simp only [mul_add]; exact j1.add j2
  rw [integral_sub k1 k2, integral_sub eKs eK, mass, lin0] at step
  have eF : ∫ x, F x ∂μ = ∫ x, φ x ∂μ - ∫ x, φs x ∂μ := integral_sub φi φsi
  have eG : ∫ y, G y ∂ν = ∫ y, ψ y ∂ν - ∫ y, ψs y ∂ν := integral_sub ψi ψsi
  linarith

/-- the remainder of the reciprocal of the product weight -/
lemma abs_inv_weight_le {a b t : ℝ} (ha : |a| ≤ t) (hb : |b| ≤ t) (ht : t ≤ 1 / 2) :
    |1 - ((1 + a) * (1 + b))⁻¹ - (a + b)| ≤ 24 * t ^ 2 := by
  have t0 : 0 ≤ t := (abs_nonneg _).trans ha
  have W := weight_bounds (ha.trans ht) (hb.trans ht)
  have dp : (0 : ℝ) < (1 + a) * (1 + b) := lt_of_lt_of_le (by norm_num) W.1
  have e : 1 - ((1 + a) * (1 + b))⁻¹ - (a + b) = (a * b - (a + b) ^ 2 - (a + b) * (a * b)) / ((1 + a) * (1 + b)) := by
    have i := inv_mul_cancel₀ dp.ne'
    rw [eq_div_iff dp.ne']
    linear_combination (-1 : ℝ) * i
  have ab : |a * b| ≤ t ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) t0
  have apb : |a + b| ≤ 2 * t := (abs_add_le _ _).trans (by linarith)
  have apb2 : (a + b) ^ 2 ≤ 4 * t ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) apb 2
    rw [sq_abs] at this
    linarith
  have num : |a * b - (a + b) ^ 2 - (a + b) * (a * b)| ≤ 6 * t ^ 2 := by
    have h3 : |(a + b) * (a * b)| ≤ t ^ 2 := by
      rw [abs_mul]
      calc |a + b| * |a * b| ≤ 1 * t ^ 2 := mul_le_mul (apb.trans (by linarith)) ab (abs_nonneg _) zero_le_one
        _ = t ^ 2 := one_mul _
    have h4 : |(a + b) ^ 2| ≤ 4 * t ^ 2 := by rwa [abs_of_nonneg (sq_nonneg _)]
    have := abs_sub (a * b - (a + b) ^ 2) ((a + b) * (a * b))
    have := abs_sub (a * b) ((a + b) ^ 2)
    linarith
  rw [e, abs_div, abs_of_pos dp, div_le_iff₀ dp]
  calc _ ≤ 6 * t ^ 2 := num
    _ = 24 * t ^ 2 * (1 / 4) := by ring
    _ ≤ 24 * t ^ 2 * ((1 + a) * (1 + b)) := mul_le_mul_of_nonneg_left W.1 (by positivity)

/-- the square term of a weight of bounded size -/
lemma abs_sq_weight_le {γ : Type*} [MeasurableSpace γ] {m : Measure γ} [IsProbabilityMeasure m] {w : γ → ℝ}
    {M s : ℝ} (M0 : 0 ≤ M) (hw : ∀ x, |w x| ≤ M) : |s * (s * ∫ x, w x * w x ∂m)| ≤ M ^ 2 * s ^ 2 := by
  have h : |∫ x, w x * w x ∂m| ≤ M ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M ^ 2) (ae_of_all _ fun x => ?_)).trans_eq (by simp)
    rw [norm_mul, sq]
    exact mul_le_mul (hw x) (hw x) (norm_nonneg _) M0
  rw [← mul_assoc, abs_mul, abs_mul_self, ← sq, mul_comm (M ^ 2)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- the total mass, with respect to `μ ⊗ ν`, of the plan of the second problem -/
lemma abs_mass_sub_one_le {ρ : α → ℝ} {σ : β → ℝ} {M s : ℝ} (hρ : Measurable ρ) (hσ : Measurable σ)
    (hρM : ∀ x, |ρ x| ≤ M) (hσM : ∀ y, |σ y| ≤ M) (hρ0 : ∫ x, ρ x ∂μ = 0) (hσ0 : ∫ y, σ y ∂ν = 0)
    (M0 : 0 ≤ M) (sM : |s| * M ≤ 1 / 2) {E : α × β → ℝ}
    (eE : Integrable (fun z => Real.exp (E z)) (μ.prod ν))
    (h1 : ∀ w : α → ℝ, Integrable w μ →
      ∫ z, Real.exp (E z) * ((1 + s * ρ z.1) * (1 + s * σ z.2)) * w z.1 ∂μ.prod ν = ∫ x, (1 + s * ρ x) * w x ∂μ)
    (h2 : ∀ w : β → ℝ, Integrable w ν →
      ∫ z, Real.exp (E z) * ((1 + s * ρ z.1) * (1 + s * σ z.2)) * w z.2 ∂μ.prod ν = ∫ y, (1 + s * σ y) * w y ∂ν) :
    |∫ z, Real.exp (E z) ∂μ.prod ν - 1| ≤ 26 * M ^ 2 * s ^ 2 := by
  set m := μ.prod ν with hm
  set d : α × β → ℝ := fun z => (1 + s * ρ z.1) * (1 + s * σ z.2) with hd
  have dmm : Measurable d := by
    exact ((hρ.comp measurable_fst).const_mul s |>.const_add 1).mul
      ((hσ.comp measurable_snd).const_mul s |>.const_add 1)
  have aM : ∀ x, |s * ρ x| ≤ |s| * M := fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hρM _) (abs_nonneg _)
  have bM : ∀ y, |s * σ y| ≤ |s| * M := fun y => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hσM _) (abs_nonneg _)
  have W : ∀ z, 1 / 4 ≤ d z ∧ d z ≤ 9 / 4 := fun z => weight_bounds ((aM z.1).trans sM) ((bM z.2).trans sM)
  have d0 : ∀ z, 0 < d z := fun z => lt_of_lt_of_le (by norm_num) (W z).1
  set p : α × β → ℝ := fun z => Real.exp (E z) * d z with hp
  have pi : Integrable p m := by
    refine eE.mul_bdd (c := 9 / 4) dmm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (d0 z).le]
    exact (W z).2
  have p0 : ∀ z, 0 ≤ p z := fun z => mul_nonneg (Real.exp_pos _).le (d0 z).le
  have pmass : ∫ z, p z ∂m = 1 := by
    have h := h1 (fun _ => 1) (integrable_const _)
    simp only [mul_one] at h
    exact h.trans (integral_weight_one hρ hρM hρ0)
  have ρi : Integrable ρ μ := integrable_of_bound hρ hρM
  have σi : Integrable σ ν := integrable_of_bound hσ hσM
  have pρ : ∫ z, p z * ρ z.1 ∂m = s * ∫ x, ρ x * ρ x ∂μ := by
    have h := h1 ρ ρi
    rw [integral_weight ρi hρ hρM, hρ0, zero_add] at h
    exact h
  have pσ : ∫ z, p z * σ z.2 ∂m = s * ∫ y, σ y * σ y ∂ν := by
    have h := h2 σ σi
    rw [integral_weight σi hσ hσM, hσ0, zero_add] at h
    exact h
  set rem : α × β → ℝ := fun z => 1 - (d z)⁻¹ - (s * ρ z.1 + s * σ z.2) with hrem
  have remm : Measurable rem :=
    (measurable_const.sub dmm.inv).sub
      (((hρ.comp measurable_fst).const_mul s).add ((hσ.comp measurable_snd).const_mul s))
  have remb : ∀ z, |rem z| ≤ 24 * M ^ 2 * s ^ 2 := by
    intro z
    refine (abs_inv_weight_le (aM z.1) (bM z.2) sM).trans_eq ?_
    rw [mul_pow, sq_abs]; ring
  have pρi : Integrable (fun z => p z * ρ z.1) m :=
    integrable_mul_bound pi (hρ.comp measurable_fst) fun z => hρM _
  have pσi : Integrable (fun z => p z * σ z.2) m :=
    integrable_mul_bound pi (hσ.comp measurable_snd) fun z => hσM _
  have premi : Integrable (fun z => p z * rem z) m := integrable_mul_bound pi remm remb
  have Ee : ∫ z, Real.exp (E z) ∂m - 1 = -(s * ∫ z, p z * ρ z.1 ∂m) - s * (∫ z, p z * σ z.2 ∂m)
      - ∫ z, p z * rem z ∂m := by
    have e : (fun z => Real.exp (E z)) = fun z => p z - s * (p z * ρ z.1) - s * (p z * σ z.2)
        - p z * rem z := by
      funext z
      have h1 : p z * (d z)⁻¹ = Real.exp (E z) := mul_inv_cancel_right₀ (d0 z).ne' _
      simp only [hrem]
      linear_combination (-1 : ℝ) * h1
    have j1 : Integrable (fun z => p z - s * (p z * ρ z.1)) m := pi.sub (pρi.const_mul s)
    have j2 : Integrable (fun z => p z - s * (p z * ρ z.1) - s * (p z * σ z.2)) m := j1.sub (pσi.const_mul s)
    rw [e, integral_sub j2 premi, integral_sub j1 (pσi.const_mul s), integral_sub pi (pρi.const_mul s),
      integral_const_mul, integral_const_mul, pmass]
    ring
  have remi : |∫ z, p z * rem z ∂m| ≤ 24 * M ^ 2 * s ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (pi.mul_const (24 * M ^ 2 * s ^ 2)) (ae_of_all _ fun z => ?_)).trans_eq ?_
    · rw [norm_mul, Real.norm_of_nonneg (p0 z), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (remb z) (p0 z)
    · rw [integral_mul_const, pmass, one_mul]
  have a1 : |s * ∫ z, p z * ρ z.1 ∂m| ≤ M ^ 2 * s ^ 2 := by rw [pρ]; exact abs_sq_weight_le M0 hρM
  have a2 : |s * ∫ z, p z * σ z.2 ∂m| ≤ M ^ 2 * s ^ 2 := by rw [pσ]; exact abs_sq_weight_le M0 hσM
  rw [Ee]
  have t1 := abs_sub (-(s * ∫ z, p z * ρ z.1 ∂m) - s * ∫ z, p z * σ z.2 ∂m) (∫ z, p z * rem z ∂m)
  have t2 := abs_sub (-(s * ∫ z, p z * ρ z.1 ∂m)) (s * ∫ z, p z * σ z.2 ∂m)
  rw [abs_neg] at t2
  linarith

/-- the arithmetic of the two inequalities -/
lemma perturbation_arith {s D Ds Vv V0 X e E W M κ : ℝ} (κ0 : 0 < κ) (s0 : s ≠ 0) (W0 : 0 ≤ W)
    (E1 : |E| ≤ M ^ 2) (gap : κ * W ≤ V0 + s * D + s ^ 2 * E - Vv) (hV : Vv = X + s * Ds) (low : V0 ≤ X + e)
    (he : |e| ≤ 26 * M ^ 2 * s ^ 2) (DD : ∀ k > 0, |D - Ds| ≤ k / 2 * W + M ^ 2 / k) :
    |Vv - V0 - s * D| ≤ (2 * (M ^ 2 / κ ^ 2 + 27 * M ^ 2 / κ) + M ^ 2 + 27 * M ^ 2) * s ^ 2 := by
  have s1 : 0 < |s| := abs_pos.2 s0
  set A := M ^ 2 / κ ^ 2 + 27 * M ^ 2 / κ with hA
  set B := 2 * A + M ^ 2 with hB
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have h2E : s ^ 2 * E ≤ s ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans E1) (sq_nonneg _)
  have gap2 : κ * W ≤ |s| * |D - Ds| + 27 * M ^ 2 * s ^ 2 := by
    have h3 : s * (D - Ds) ≤ |s| * |D - Ds| := by rw [← abs_mul]; exact le_abs_self _
    have h4 := (le_abs_self _).trans he
    linear_combination gap + h2E + low + h3 + h4 - hV
  have Wsum : W ≤ 2 * A * s ^ 2 := by
    have h1 := DD (κ / |s|) (div_pos κ0 s1)
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
    have e1 : |s| * (κ / |s| / 2 * W + M ^ 2 / (κ / |s|)) = κ / 2 * W + M ^ 2 * s ^ 2 / κ := by
      rw [← sq_abs s]
      field_simp
    rw [e1] at h2
    have h3 : κ / 2 * W ≤ M ^ 2 * s ^ 2 / κ + 27 * M ^ 2 * s ^ 2 := by linarith
    have e2 : M ^ 2 * s ^ 2 / κ + 27 * M ^ 2 * s ^ 2 = κ / 2 * (2 * A * s ^ 2) := by
      rw [hA]; field_simp
    exact le_of_mul_le_mul_left (h3.trans_eq e2) (half_pos κ0)
  have DDb : |D - Ds| ≤ B * |s| := by
    have h1 := DD (1 / |s|) (by positivity)
    have e1 : 1 / |s| / 2 * (2 * A * s ^ 2) + M ^ 2 / (1 / |s|) = (A + M ^ 2) * |s| := by
      rw [← sq_abs s]
      field_simp
    have h2 : 1 / |s| / 2 * W + M ^ 2 / (1 / |s|) ≤ (A + M ^ 2) * |s| := by
      rw [← e1]
      have := mul_le_mul_of_nonneg_left Wsum (show (0 : ℝ) ≤ 1 / |s| / 2 by positivity)
      linarith
    refine (h1.trans h2).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [hB]; linarith
  have h1 : s * (D - Ds) ≤ B * s ^ 2 := by
    calc s * (D - Ds) ≤ |s * (D - Ds)| := le_abs_self _
      _ = |s| * |D - Ds| := abs_mul _ _
      _ ≤ |s| * (B * |s|) := mul_le_mul_of_nonneg_left DDb (abs_nonneg _)
      _ = B * s ^ 2 := by rw [← sq_abs s]; ring
  have h2 : 0 ≤ B * s ^ 2 := mul_nonneg B0 (sq_nonneg _)
  have h3 : 0 ≤ M ^ 2 * s ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h4 : 0 ≤ κ * W := mul_nonneg κ0.le W0
  have h5 := (le_abs_self _).trans he
  rw [abs_le]
  constructor <;> linarith

end Variation

end SGF
