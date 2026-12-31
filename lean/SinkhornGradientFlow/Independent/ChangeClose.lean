module
public import SinkhornGradientFlow.Independent.ChangeTaylor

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

variable {κ : Type} [Fintype κ] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] (A : Split P κ) (t : ℝ) (v : Lp ℝ ⊤ P)

lemma Split.smooth_Y : ContDiff ℝ ∞ fun a : ℝ => A.Y a := by
  have h : ContDiff ℝ ∞ fun a : ℝ => a • A.Z := contDiff_id.smul contDiff_const
  exact (contDiff_const (c := A.X0)).add h

lemma Split.smooth_S (y : Hk κ) :
    ContDiff ℝ ∞ fun a : ℝ => S (P := P) (V := Hk κ) (t, A.Y a, v) y := by
  have c1 : ContDiff ℝ ∞ fun a : ℝ => ((t, A.Y a, v) : SGF.Pot.Z P (Hk κ)) :=
    (contDiff_const (c := t)).prodMk (A.smooth_Y.prodMk (contDiff_const (c := v)))
  have c2 : ContDiff ℝ ∞ fun a : ℝ => ((((t, A.Y a, v), (0 : Hk κ)), y) : Wv P (Hk κ)) :=
    (c1.prodMk (contDiff_const (c := (0 : Hk κ)))).prodMk (contDiff_const (c := y))
  have h := (S_smooth (P := P) (V := Hk κ)).comp c2
  exact h

/-- derivatives of `1/S` at `a = 0` -/
def Split.Rd (n : ℕ) (y : Hk κ) : ℝ :=
  iteratedDeriv n (fun a => (S (P := P) (V := Hk κ) (t, A.Y a, v) y)⁻¹) 0

lemma Split.Sd_zero (y : Hk κ) : A.Sd t v 0 y = A.Fb t v 0 (lc y) := by
  simp [Split.Sd, Split.Fb, Split.c, monomialAt]

lemma Split.S_zero (ht : 0 ≤ t) (hv : ‖v‖ ≤ 2) (y : Hk κ) :
    S (P := P) (V := Hk κ) (t, A.Y 0, v) y = A.Fb t v 0 (lc y) := by
  rw [← A.Sd_zero t v y, ← A.deriv_S t v ht hv y 0, iteratedDeriv_zero]

lemma Split.le_Fb0 (ht : 0 ≤ t) (hv : ‖v‖ ≤ 2) (y : Hk κ) :
    Real.exp (-(t * A.R * |lc y| + 2)) ≤ A.Fb t v 0 (lc y) := by
  have e : A.Fb t v 0 (lc y) = ∫ w, A.c t v y w ∂P := by
    rw [← A.Sd_zero t v y]; simp [Split.Sd]
  rw [e]
  have h := integral_mono_ae (μ := P) (integrable_const (Real.exp (-(t * A.R * |lc y| + 2))))
    (A.int_c t v ht hv y) (by
      filter_upwards [A.le_c t v ht hv y] with w h using h.1)
  simpa using h

lemma Split.Cl_Rd0 (ht : 0 ≤ t) (hv : ‖v‖ ≤ 2) : A.Rd t v 0 ∈ Cl κ 0 := by
  have R0 : 0 ≤ A.R := by linarith [A.one_le]
  have e : A.Rd t v 0 = fun y : Hk κ => (A.Fb t v 0 (lc y))⁻¹ := by
    funext y
    rw [Split.Rd, iteratedDeriv_zero, A.S_zero t v ht hv]
  rw [e]
  refine Cl_fun (f := fun h => (A.Fb t v 0 h)⁻¹) (A.meas_Fb t v 0).inv
    ⟨Real.exp 2, t * A.R, (Real.exp_pos _).le, mul_nonneg ht R0, fun h => ?_⟩
  set y : Hk κ := WithLp.toLp 2 (Sum.elim 0 fun _ => h) with hy
  have l : lc y = h := rfl
  have low := A.le_Fb0 t v ht hv y
  rw [l] at low
  have pos := (Real.exp_pos _).trans_le low
  rw [abs_inv, abs_of_pos pos, ← Real.exp_add, show 2 + t * A.R * |h| = -(-(t * A.R * |h| + 2)) by
    ring, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) low

lemma Split.Cl_Rd (ht : 0 ≤ t) (hv : ‖v‖ ≤ 2) (n : ℕ) : A.Rd t v n ∈ Cl κ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact A.Cl_Rd0 t v ht hv
    have key : A.Rd t v n = -(A.Rd t v 0 *
        ∑ i ∈ range n, (n.choose i : ℝ) • (A.Rd t v i * A.Sd t v (n - i))) := by
      funext y
      set f : ℝ → ℝ := fun a => S (P := P) (V := Hk κ) (t, A.Y a, v) y with hf
      have cf : ContDiff ℝ ∞ f := A.smooth_S t v y
      have pos : ∀ a, 0 < f a := fun a => S_pos _ _
      have cg : ContDiff ℝ ∞ fun a => (f a)⁻¹ := cf.inv fun a => (pos a).ne'
      have le : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
      have m := iteratedDeriv_mul (𝕜 := ℝ) (n := n) (x := 0) (f := fun a => (f a)⁻¹) (g := f)
        (cg.contDiffAt.of_le le) (cf.contDiffAt.of_le le)
      have one : ((fun a => (f a)⁻¹) * f) = fun _ => (1 : ℝ) := by
        funext a; exact inv_mul_cancel₀ (pos a).ne'
      rw [one, iteratedDeriv_const, ite_eq_right hn.ne', Finset.sum_range_succ] at m
      have dS : ∀ i, iteratedDeriv i f 0 = A.Sd t v i y := fun i => A.deriv_S t v ht hv y i
      have dR : ∀ i, iteratedDeriv i (fun a => (f a)⁻¹) 0 = A.Rd t v i y := fun i => rfl
      simp only [dS, dR, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self] at m
      have R0 : A.Rd t v 0 y * A.Sd t v 0 y = 1 := by
        rw [← dR, ← dS, iteratedDeriv_zero, iteratedDeriv_zero]
        exact inv_mul_cancel₀ (pos 0).ne'
      simp only [Pi.neg_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp only [mul_assoc] at m ⊢
      linear_combination (-(A.Rd t v n y)) * R0 - A.Rd t v 0 y * m
    rw [key]
    refine neg_mem ?_
    have h : ∑ i ∈ range n, (n.choose i : ℝ) • (A.Rd t v i * A.Sd t v (n - i)) ∈ Cl κ n := by
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      have hi' := Finset.mem_range.1 hi
      have m := Cl_mul (ih i hi') (A.Cl_Sd t v ht hv (n - i))
      rwa [Nat.add_sub_cancel' hi'.le] at m
    have m := Cl_mul (A.Cl_Rd0 t v ht hv) h
    rwa [zero_add] at m

/-! ### the integrand of `U` -/

/-- the integrand of `U` along the line -/
def Split.f (e y0 y : Hk κ) (a : ℝ) : ℝ :=
  Gf ((((t, A.Y a, v), a • e + y0), y) : Wv P (Hk κ))

lemma Split.Cl_f (ht : 0 ≤ t) (hv : ‖v‖ ≤ 2) {e y0 : Hk κ} (he : lc e = 0) (h0 : bk y0 = 0)
    (k : ℕ) : (fun y => iteratedDeriv k (A.f t v e y0 y) 0) ∈ Cl κ k := by
  set N : Hk κ → ℝ → ℝ := fun y a =>
    Real.exp (t * (lc y0 * lc y)) * Real.exp (⟪t • bk e, bk y⟫ * a) with hN
  have eN : ∀ y, A.f t v e y0 y
      = N y * fun a => (S (P := P) (V := Hk κ) (t, A.Y a, v) y)⁻¹ := by
    intro y
    funext a
    simp only [Split.f, Gf, Pi.mul_apply, hN]
    rw [← Real.exp_add]
    congr 2
    rw [inner_add_left, real_inner_smul_left, inner_split e, inner_split y0, he, h0,
      inner_zero_left, real_inner_smul_left]
    ring
  have dN : ∀ y i, iteratedDeriv i (N y) 0
      = Real.exp (t * (lc y0 * lc y)) * ⟪t • bk e, bk y⟫ ^ i := by
    intro y i
    simp only [hN]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
    simp
  have key : (fun y => iteratedDeriv k (A.f t v e y0 y) 0)
      = ∑ i ∈ range (k + 1), (k.choose i : ℝ) •
        (((fun y : Hk κ => Real.exp (t * (lc y0 * lc y))) * (fun y => ⟪t • bk e, bk y⟫) ^ i)
          * A.Rd t v (k - i)) := by
    funext y
    have cN : ContDiff ℝ ∞ (N y) := by
      simp only [hN]
      exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have cg : ContDiff ℝ ∞ fun a => (S (P := P) (V := Hk κ) (t, A.Y a, v) y)⁻¹ :=
      (A.smooth_S t v y).inv fun a => (S_pos _ _).ne'
    have le : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    rw [eN, iteratedDeriv_mul (cN.contDiffAt.of_le le) (cg.contDiffAt.of_le le),
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dN, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, Split.Rd]
    ring
  rw [key]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have c0 : (fun y : Hk κ => Real.exp (t * (lc y0 * lc y))) ∈ Cl κ 0 := by
    refine Cl_fun (f := fun h => Real.exp (t * (lc y0 * h))) (by fun_prop)
      ⟨1, |t * lc y0|, zero_le_one, abs_nonneg _, fun h => ?_⟩
    rw [Real.abs_exp, one_mul]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans_eq ?_)
    rw [← mul_assoc, abs_mul]
  have cp := Cl_pow (Cl_inner (κ := κ) (t • bk e)) i
  have m := Cl_mul (Cl_mul c0 cp) (A.Cl_Rd t v ht hv (k - i))
  rwa [zero_add, mul_one, Nat.add_sub_cancel' hi'] at m

/-- **The two potentials `U` agree to order `a^48`.** -/
lemma Split.U_close (d : Data P (Hk κ)) (ht : 0 < t) (htb : t < d.beta) {a0 : ℝ} (ha1 : a0 ≤ 1)
    (hY : ∀ s ∈ Icc 0 a0, A.Y s ∈ ball d.X 1) (p p' : Measure (Hk κ)) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] (hp : ExpM p) (hp' : ExpM p') (hag : Agree 47 p p') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : Lp ℝ ⊤ P) (e y0 : Hk κ), ‖v‖ < 2 → lc e = 0 → ‖e‖ ≤ A.R → bk y0 = 0 →
      (∀ s ∈ Icc 0 a0, ‖s • e + y0‖ < d.L + 1) → ∀ a, 0 < a → a ≤ a0 →
      |Icross p Gf ((t, A.Y a, v), a • e + y0) - Icross p' Gf ((t, A.Y a, v), a • e + y0)|
        ≤ K * a ^ 48 := by
  have R0 : 0 ≤ A.R := by linarith [A.one_le]
  have L1 := d.one_le
  set B : Hk κ → ℝ := fun y => ((d.L + 3) * Real.exp ‖y‖) ^ KG 48 * A.R ^ 48 with hB
  have iB : ∀ q : Measure (Hk κ), ExpM q → Integrable B q := by
    intro q hq
    simp only [hB, mul_pow]
    exact ((hq (KG 48)).const_mul _).mul_const _
  have B0 : ∀ y, 0 ≤ B y := fun y => by
    simp only [hB]
    have : 0 ≤ (d.L + 3) * Real.exp ‖y‖ := mul_nonneg (by linarith) (Real.exp_pos _).le
    positivity
  refine ⟨(∫ y, B y ∂p) + ∫ y, B y ∂p', add_nonneg (integral_nonneg B0) (integral_nonneg B0),
    fun v e y0 hv he heR h0 hx a ha haa => ?_⟩
  have hv' : ‖v‖ ≤ 2 := hv.le
  have mem : ∀ s ∈ Icc 0 a0, (((t, A.Y s, v), s • e + y0) : SGF.Pot.Z P (Hk κ) × Hk κ) ∈ d.dom := by
    intro s hs
    refine ⟨?_, hY s hs, mem_ball_zero_iff.2 hv, mem_ball_zero_iff.2 (hx s hs)⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.le]
    exact htb
  -- the line in the space of all variables
  set g : Wv P (Hk κ) := ((((0 : ℝ), A.Z, (0 : Lp ℝ ⊤ P)), e), 0) with hg
  set c : Hk κ → Wv P (Hk κ) := fun y => (((t, A.X0, v), y0), y) with hc
  have line : ∀ y s, ((((t, A.Y s, v), s • e + y0), y) : Wv P (Hk κ)) = c y + s • g := by
    intro y s
    simp only [hc, hg, Split.Y, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    rw [add_comm (s • e)]
  have ng : ‖g‖ ≤ A.R := by
    simp only [hg, Prod.norm_def, norm_zero]
    refine max_le (max_le (max_le R0 (max_le A.Z_le R0)) heR) R0
  have ef : ∀ y, A.f t v e y0 y = fun s => Gf (c y + s • g) := by
    intro y; funext s; rw [Split.f, line]
  have cf : ∀ y, ContDiff ℝ ∞ (A.f t v e y0 y) := by
    intro y
    rw [ef]
    exact (Gf_smooth (P := P) (V := Hk κ)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have bd : ∀ y, ∀ s ∈ Icc 0 a0, |iteratedDeriv 48 (A.f t v e y0 y) s| ≤ B y := by
    intro y s hs
    rw [ef, ← Real.norm_eq_abs]
    refine (norm_iteratedDeriv_line (Gf_smooth (P := P) (V := Hk κ)) (c y) g 48 s).trans ?_
    have h := Gf_Bd (d.adm_cross (mem s hs) y)
    rw [line] at h
    exact mul_le_mul (h 48) (pow_le_pow_left₀ (norm_nonneg _) ng _)
      (pow_nonneg (norm_nonneg _) _) (pow_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) _)
  have ty : ∀ y, |A.f t v e y0 y a
      - ∑ k ∈ range 48, iteratedDeriv k (A.f t v e y0 y) 0 / k ! * a ^ k| ≤ B y * a ^ 48 := by
    intro y
    exact taylor_bound (by norm_num) ha (fun x _ => (cf y).contDiffAt)
      (fun x hx => bd y x ⟨hx.1, hx.2.trans haa⟩)
  -- integrability of the integrand
  have intf : ∀ q : Measure (Hk κ), IsProbabilityMeasure q → ExpM q →
      Integrable (fun y => A.f t v e y0 y a) q := by
    intro q _ hq
    have cont : Continuous fun y => A.f t v e y0 y a := by
      simp only [ef]
      refine (Gf_smooth (P := P) (V := Hk κ)).continuous.comp ?_
      simp only [hc]
      fun_prop
    refine (show Integrable (fun y => ((d.L + 3) * Real.exp ‖y‖) ^ KG 0) q by
      simp only [mul_pow]; exact (hq (KG 0)).const_mul _).mono' cont.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have h := Gf_Bd (d.adm_cross (mem a ⟨ha.le, haa⟩) y) 0
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  -- the Taylor polynomial has the same integral
  have co : ∀ k ∈ range 48, (fun y => iteratedDeriv k (A.f t v e y0 y) 0 / k ! * a ^ k)
      = (a ^ k / k !) • fun y => iteratedDeriv k (A.f t v e y0 y) 0 := by
    intro k _; funext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
  set T : Hk κ → ℝ := fun y => ∑ k ∈ range 48,
    iteratedDeriv k (A.f t v e y0 y) 0 / k ! * a ^ k with hT
  have CT : T ∈ Cl κ 47 := by
    have eT : T = ∑ k ∈ range 48, (a ^ k / k !) • fun y => iteratedDeriv k (A.f t v e y0 y) 0 := by
      funext y
      rw [hT, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k hk => congrFun (co k hk) y
    rw [eT]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
    exact Cl_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) (A.Cl_f t v ht.le hv' he h0 k)
  obtain ⟨iT, iT', eqT⟩ := Cl_int le_rfl hp hp' hag CT
  have close : ∀ q : Measure (Hk κ), IsProbabilityMeasure q → ExpM q → Integrable T q →
      |(∫ y, A.f t v e y0 y a ∂q) - ∫ y, T y ∂q| ≤ (∫ y, B y ∂q) * a ^ 48 := by
    intro q hq1 hq hTq
    rw [← integral_sub (intf q hq1 hq) hTq, ← integral_mul_const, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le ((iB q hq).mul_const _) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact ty y)
  have h1 := close p inferInstance hp iT
  have h2 := close p' inferInstance hp' iT'
  change |(∫ y, A.f t v e y0 y a ∂p) - ∫ y, A.f t v e y0 y a ∂p'| ≤ _
  rw [eqT] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end SGF.Change
