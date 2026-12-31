module
public import SinkhornGradientFlow.Independent.ChangeCalc
public import SinkhornGradientFlow.Independent.ChangeClass
public import SinkhornGradientFlow.Independent.PotentialKern

/-!
# Lemma C.3: the two potentials `U` agree to order `a^48`
-/

@[expose] public section
open MeasureTheory Filter Topology Set Metric TauCeti
open scoped ContDiff Nat RealInnerProductSpace ENNReal
open Finset (range)
noncomputable section
namespace SGF.Change

open SGF.Pot SGF.Bnd SGF.Fml SGF.Ident

/-- a line composed with a smooth function -/
lemma norm_iteratedDeriv_line {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : B → ℝ}
    (hf : ContDiff ℝ ∞ f) (c g : B) (n : ℕ) (a : ℝ) :
    ‖iteratedDeriv n (fun a => f (c + a • g)) a‖ ≤ ‖iteratedFDeriv ℝ n f (c + a • g)‖ * ‖g‖ ^ n := by
  set L : ℝ →L[ℝ] B := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g with hL
  have e : (fun a : ℝ => f (c + a • g)) = (fun y => f (c + y)) ∘ L := by
    funext a; simp [hL]
  have cf : ContDiff ℝ ∞ fun y => f (c + y) := hf.comp (contDiff_const.add contDiff_id)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, e,
    L.iteratedFDeriv_comp_right cf a (i := n) (WithTop.coe_le_coe.2 le_top),
    iteratedFDeriv_comp_add_left]
  have eL : L a = a • g := by simp [hL]
  rw [eL]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hL,
    ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul]

variable {κ : Type} [Fintype κ] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- the label part `X0`, the block part `Z` -/
structure Split (P : Measure Ω) (κ : Type) [Fintype κ] where
  X0 : Lp (Hk κ) ⊤ P
  Z : Lp (Hk κ) ⊤ P
  R : ℝ
  one_le : 1 ≤ R
  X0_le : ‖X0‖ ≤ R
  Z_le : ‖Z‖ ≤ R
  bk_X0 : ∀ᵐ w ∂P, bk (X0 w) = 0
  lc_Z : ∀ᵐ w ∂P, lc (Z w) = 0

variable (A : Split P κ)

def Split.Y (a : ℝ) : Lp (Hk κ) ⊤ P := A.X0 + a • A.Z

lemma Split.Y_ae (a : ℝ) : ∀ᵐ w ∂P, (A.Y a : Ω → Hk κ) w = A.X0 w + a • A.Z w := by
  filter_upwards [Lp.coeFn_add A.X0 (a • A.Z), Lp.coeFn_smul a A.Z] with w h1 h2
  rw [Split.Y, h1, Pi.add_apply, h2, Pi.smul_apply]

lemma Split.ae_le : ∀ᵐ w ∂P, ‖(A.X0 : Ω → Hk κ) w‖ ≤ A.R ∧ ‖(A.Z : Ω → Hk κ) w‖ ≤ A.R := by
  filter_upwards [SGF.Bnd.ae_le_norm A.X0, SGF.Bnd.ae_le_norm A.Z] with w h1 h2
  exact ⟨h1.trans A.X0_le, h2.trans A.Z_le⟩

variable (t : ℝ) (v : Lp ℝ ⊤ P)

/-- the constant in front of the exponential in `S` -/
def Split.c (y : Hk κ) (w : Ω) : ℝ := Real.exp (t * (lc (A.X0 w) * lc y) - v w)

def Split.b (y : Hk κ) (w : Ω) : ℝ := t * ⟪bk (A.Z w), bk y⟫

lemma Split.S_line (y : Hk κ) (a : ℝ) :
    S (P := P) (V := Hk κ) (t, A.Y a, v) y
      = ∫ w, A.c t v y w * Real.exp (a * A.b t y w) ∂P := by
  rw [S_eq]
  refine integral_congr_ae ?_
  filter_upwards [A.Y_ae a, A.bk_X0, A.lc_Z] with w h1 h2 h3
  rw [Split.c, Split.b, ← Real.exp_add, h1]
  congr 1
  rw [inner_add_left, real_inner_smul_left, inner_split (A.X0 w), inner_split (A.Z w), h2, h3,
    inner_zero_left]
  ring

lemma Split.meas_c (y : Hk κ) : AEStronglyMeasurable (A.c t v y) P := by
  have m1 : AEStronglyMeasurable (fun w => lc (A.X0 w)) P :=
    continuous_lc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  exact Real.continuous_exp.comp_aestronglyMeasurable
    (((m1.mul_const _).const_mul _).sub (Lp.aestronglyMeasurable v))

lemma Split.le_c (ht : 0 ≤ t) (hv : ‖v‖ ≤ 2) (y : Hk κ) : ∀ᵐ w ∂P,
    Real.exp (-(t * A.R * |lc y| + 2)) ≤ A.c t v y w ∧ A.c t v y w ≤ Real.exp (t * A.R * |lc y| + 2)
    := by
  filter_upwards [A.ae_le, SGF.Bnd.ae_le_norm v] with w h1 h2
  have h3 : |lc (A.X0 w)| ≤ A.R := (abs_lc_le _).trans h1.1
  have h4 : |v w| ≤ 2 := h2.trans hv
  have R0 : 0 ≤ A.R := by linarith [A.one_le]
  have h5 : |t * (lc (A.X0 w) * lc y)| ≤ t * A.R * |lc y| := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)) ht
  have h6 := abs_le.1 h5
  have h7 := abs_le.1 h4
  unfold Split.c
  constructor <;> refine Real.exp_le_exp.2 ?_ <;> linarith [h6.1, h6.2, h7.1, h7.2]

lemma Split.int_c (ht : 0 ≤ t) (hv : ‖v‖ ≤ 2) (y : Hk κ) : Integrable (A.c t v y) P := by
  refine (integrable_const (Real.exp (t * A.R * |lc y| + 2))).mono' (A.meas_c t v y) ?_
  filter_upwards [A.le_c t v ht hv y] with w h
  rw [Real.norm_of_nonneg ((Real.exp_pos _).le.trans h.1)]
  exact h.2

lemma Split.meas_b (y : Hk κ) : AEStronglyMeasurable (A.b t y) P := by
  have c : Continuous fun z : Hk κ => ⟪bk z, bk y⟫ := by fun_prop
  exact (c.comp_aestronglyMeasurable (Lp.aestronglyMeasurable A.Z)).const_mul t

lemma Split.le_b (y : Hk κ) : ∀ᵐ w ∂P, |A.b t y w| ≤ |t| * (A.R * ‖bk y‖) := by
  filter_upwards [A.ae_le] with w h
  rw [Split.b, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_bk_le _).trans h.2) (norm_nonneg _))

/-- derivatives of `S` at `a = 0` -/
def Split.Sd (n : ℕ) (y : Hk κ) : ℝ := ∫ w, A.c t v y w * A.b t y w ^ n ∂P

lemma Split.deriv_S (ht : 0 ≤ t) (hv : ‖v‖ ≤ 2) (y : Hk κ) (n : ℕ) :
    iteratedDeriv n (fun a => S (P := P) (V := Hk κ) (t, A.Y a, v) y) 0 = A.Sd t v n y := by
  have e : (fun a => S (P := P) (V := Hk κ) (t, A.Y a, v) y)
      = fun a => ∫ w, A.c t v y w * Real.exp (a * A.b t y w) ∂P := by
    funext a; exact A.S_line t v y a
  rw [e, iteratedDeriv_integral_exp (A.int_c t v ht hv y) (A.meas_b t y) (A.le_b t y) n]
  simp [Split.Sd]

/-- the coefficient of a block monomial, a function of the last coordinate -/
def Split.Fb (β : κ →₀ ℕ) (h : ℝ) : ℝ :=
  ∫ w, Real.exp (t * (lc (A.X0 w) * h) - v w) * monomialAt β (bk (A.Z w)) ∂P

lemma Split.meas_Fb (β : κ →₀ ℕ) : Measurable (A.Fb t v β) := by
  have m1 : Measurable fun w => lc (A.X0 w) :=
    continuous_lc.measurable.comp (Lp.stronglyMeasurable A.X0).measurable
  have m2 : Measurable fun w => monomialAt β (bk (A.Z w)) :=
    ((SGF.Ident.monomialAt_cont β).comp continuous_bk).measurable.comp
      (Lp.stronglyMeasurable A.Z).measurable
  have mv : Measurable fun w => v w := (Lp.stronglyMeasurable v).measurable
  have m : Measurable fun q : ℝ × Ω =>
      Real.exp (t * (lc (A.X0 q.2) * q.1) - v q.2) * monomialAt β (bk (A.Z q.2)) := by
    refine Measurable.mul (Real.measurable_exp.comp ?_) (m2.comp measurable_snd)
    exact (((m1.comp measurable_snd).mul measurable_fst).const_mul t).sub
      (mv.comp measurable_snd)
  exact (m.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

lemma Split.EB_Fb (ht : 0 ≤ t) (hv : ‖v‖ ≤ 2) (β : κ →₀ ℕ) : EB (A.Fb t v β) := by
  have R0 : 0 ≤ A.R := by linarith [A.one_le]
  refine ⟨Real.exp 2 * Real.exp A.R ^ (∑ i, β i), t * A.R, by positivity,
    mul_nonneg ht R0, fun h => ?_⟩
  rw [← Real.norm_eq_abs, Split.Fb]
  refine (norm_integral_le_of_norm_le_const (μ := P)
    (C := Real.exp (t * A.R * |h| + 2) * Real.exp A.R ^ (∑ i, β i)) ?_).trans_eq ?_
  · filter_upwards [A.ae_le, SGF.Bnd.ae_le_norm v] with w h1 h2
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (abs_nonneg _) (Real.exp_pos _).le
    · have h3 : |lc (A.X0 w)| ≤ A.R := (abs_lc_le _).trans h1.1
      have h4 : |v w| ≤ 2 := h2.trans hv
      have h5 : |t * (lc (A.X0 w) * h)| ≤ t * A.R * |h| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)) ht
      linarith [(abs_le.1 h5).2, (abs_le.1 h4).1]
    · refine (SGF.Ident.abs_monomialAt_le β _).trans (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.2 ((norm_bk_le _).trans h1.2)) _)
  · simp only [probReal_univ, mul_one, Real.exp_add]; ring

lemma Split.Sd_eq (ht : 0 ≤ t) (hv : ‖v‖ ≤ 2) (n : ℕ) (y : Hk κ) [DecidableEq κ] :
    A.Sd t v n y = ∑ β ∈ ordI κ n, ((n ! : ℝ) * t ^ n * (ifact β : ℝ))
      * (monomialAt β (bk y) * A.Fb t v β (lc y)) := by
  have R0 : 0 ≤ A.R := by linarith [A.one_le]
  have int : ∀ β : κ →₀ ℕ, Integrable
      (fun w => A.c t v y w * monomialAt β (bk (A.Z w))) P := by
    intro β
    have m2 : AEStronglyMeasurable (fun w => monomialAt β (bk (A.Z w))) P :=
      ((SGF.Ident.monomialAt_cont β).comp continuous_bk).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable A.Z)
    refine (A.int_c t v ht hv y).mul_bdd (c := Real.exp A.R ^ (∑ i, β i)) m2 ?_
    filter_upwards [A.ae_le] with w h
    exact (SGF.Ident.abs_monomialAt_le β _).trans (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.2 ((norm_bk_le _).trans h.2)) _)
  have pt : ∀ w, A.c t v y w * A.b t y w ^ n = ∑ β ∈ ordI κ n,
      ((n ! : ℝ) * t ^ n * (ifact β : ℝ) * monomialAt β (bk y))
        * (A.c t v y w * monomialAt β (bk (A.Z w))) := by
    intro w
    have h := pow_inner n (bk (A.Z w)) (bk y)
    have f0 : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [div_eq_iff f0] at h
    rw [Split.b, mul_pow, h, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  rw [Split.Sd, integral_congr_ae (Eventually.of_forall pt),
    integral_finsetSum _ fun β _ => (int β).const_mul _]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_const_mul]
  unfold Split.Fb Split.c
  ring

lemma Split.Cl_Sd (ht : 0 ≤ t) (hv : ‖v‖ ≤ 2) (n : ℕ) : A.Sd t v n ∈ Cl κ n := by
  classical
  have e : A.Sd t v n = ∑ β ∈ ordI κ n, ((n ! : ℝ) * t ^ n * (ifact β : ℝ))
      • fun y : Hk κ => monomialAt β (bk y) * A.Fb t v β (lc y) := by
    funext y
    rw [A.Sd_eq t v ht hv, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun β hβ => Submodule.smul_mem _ _ ?_
  exact Cl_gen (mem_ordI.1 hβ).le (A.meas_Fb t v β) (A.EB_Fb t v ht hv β)

end SGF.Change
