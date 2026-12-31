module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Polynomial density in `L^q(γ)`, `1 ≤ q < ∞` (lines 17179 to 17187)

The manuscript argues by duality.  Here: the Taylor series of `cos` and `sin` converge in `L^q(γ)`, trigonometric
polynomials are uniformly dense in the continuous periodic functions, and periodisations of compactly supported
functions approximate them in `L^q(γ)`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial
open scoped ENNReal NNReal Nat

noncomputable section

namespace SGF.StartText

/-- `f` is a limit of polynomials in `L^q(γ)` -/
@[expose] def PolyAppr (q : ℝ≥0∞) (f : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ P : ℝ[X], eLpNorm (fun x => f x - P.eval x) q (gaussianReal 0 1) ≤ ENNReal.ofReal δ

variable {q : ℝ≥0∞} {f g : ℝ → ℝ}

lemma aesm_eval (P : ℝ[X]) : AEStronglyMeasurable (fun x => P.eval x) (gaussianReal 0 1) :=
  P.continuous.aestronglyMeasurable

lemma PolyAppr.add (q1 : 1 ≤ q) (mf : AEStronglyMeasurable f (gaussianReal 0 1))
    (mg : AEStronglyMeasurable g (gaussianReal 0 1)) (hf : PolyAppr q f) (hg : PolyAppr q g) :
    PolyAppr q fun x => f x + g x := by
  intro δ δ0
  obtain ⟨P, hP⟩ := hf (δ / 2) (by positivity)
  obtain ⟨Q, hQ⟩ := hg (δ / 2) (by positivity)
  refine ⟨P + Q, ?_⟩
  have e : (fun x => f x + g x - (P + Q).eval x) = (fun x => f x - P.eval x) + fun x => g x - Q.eval x :=
    funext fun x => by
      rw [eval_add, Pi.add_apply]
      ring
  rw [e]
  refine (eLpNorm_add_le q1).trans ((add_le_add hP hQ).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

lemma PolyAppr.const_mul (c : ℝ) (hf : PolyAppr q f) : PolyAppr q fun x => c * f x := by
  intro δ δ0
  obtain ⟨P, hP⟩ := hf (δ / (|c| + 1)) (by positivity)
  refine ⟨C c * P, ?_⟩
  have e : (fun x => c * f x - (C c * P).eval x) = c • fun x => f x - P.eval x := funext fun x => by
    rw [eval_mul, eval_C, Pi.smul_apply, smul_eq_mul, mul_sub]
  rw [e, eLpNorm_const_smul]
  refine (mul_le_mul_right hP _).trans ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have := abs_nonneg c
  nlinarith only [this, δ0]

lemma PolyAppr.zero : PolyAppr q fun _ => 0 := fun δ _ => ⟨0, by
  have e : (fun x : ℝ => (0 : ℝ) - (0 : ℝ[X]).eval x) = fun _ => 0 := funext fun x => by rw [eval_zero, sub_zero]
  rw [e, eLpNorm_zero']
  exact zero_le⟩

lemma PolyAppr.sum (q1 : 1 ≤ q) {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ}
    (mF : ∀ i, AEStronglyMeasurable (F i) (gaussianReal 0 1)) (hF : ∀ i ∈ s, PolyAppr q (F i)) :
    PolyAppr q fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using PolyAppr.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine PolyAppr.add q1 (mF i) ?_ (hF i (Finset.mem_insert_self _ _))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
    exact Finset.aestronglyMeasurable_fun_sum s fun j _ => mF j

lemma PolyAppr.of_approx (q1 : 1 ≤ q) (mf : AEStronglyMeasurable f (gaussianReal 0 1))
    (h : ∀ δ : ℝ, 0 < δ → ∃ g : ℝ → ℝ, AEStronglyMeasurable g (gaussianReal 0 1) ∧ PolyAppr q g ∧
      eLpNorm (fun x => f x - g x) q (gaussianReal 0 1) ≤ ENNReal.ofReal δ) : PolyAppr q f := by
  intro δ δ0
  obtain ⟨g, mg, hg, le⟩ := h (δ / 2) (by positivity)
  obtain ⟨P, hP⟩ := hg (δ / 2) (by positivity)
  refine ⟨P, ?_⟩
  have e : (fun x => f x - P.eval x) = (fun x => f x - g x) + fun x => g x - P.eval x := funext fun x => by
    rw [Pi.add_apply]
    ring
  rw [e]
  refine (eLpNorm_add_le q1).trans ((add_le_add le hP).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

lemma memLp_exp_abs (t : ℝ) (q0 : q ≠ 0) (qt : q ≠ ⊤) :
    MemLp (fun x => Real.exp (|t * x|)) q (gaussianReal 0 1) := by
  have a : ∀ s : ℝ, MemLp (fun x => Real.exp (s * x)) q (gaussianReal 0 1) := fun s => by
    have m : AEStronglyMeasurable (fun x => Real.exp (s * x)) (gaussianReal 0 1) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    refine (integrable_norm_rpow_iff m q0 qt).1 ?_
    refine (integrable_exp_mul_gaussianReal (q.toReal * s)).congr (.of_forall fun x => ?_)
    change Real.exp (q.toReal * s * x) = ‖Real.exp (s * x)‖ ^ q.toReal
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
    congr 1
    ring
  refine ((a t).add (a (-t))).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  change _ ≤ Real.exp (t * x) + Real.exp (-t * x)
  rw [neg_mul]
  exact Real.exp_abs_le _

/-- dominated convergence of polynomials in `L^q(γ)` -/
lemma PolyAppr.of_tendsto (q0 : q ≠ 0) (qt : q ≠ ⊤) (P : ℕ → ℝ[X]) {b : ℝ → ℝ}
    (mf : AEStronglyMeasurable f (gaussianReal 0 1)) (mb : MemLp b q (gaussianReal 0 1))
    (le : ∀ n x, ‖f x - (P n).eval x‖ ≤ b x) (lim : ∀ x, Tendsto (fun n => (P n).eval x) atTop (𝓝 (f x))) :
    PolyAppr q f := by
  have r0 : 0 < q.toReal := ENNReal.toReal_pos q0 qt
  have T : Tendsto (fun n => ∫⁻ x, ‖f x - (P n).eval x‖ₑ ^ q.toReal ∂gaussianReal 0 1) atTop (𝓝 0) := by
    have z : ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂gaussianReal 0 1 = 0 := lintegral_zero
    rw [← z]
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖b x‖ₑ ^ q.toReal)
      (fun n => ((mf.sub (aesm_eval (P n))).eNorm.pow_const _)) (fun n => .of_forall fun x => ?_) ?_
      (.of_forall fun x => ?_)
    · refine ENNReal.rpow_le_rpow ?_ r0.le
      exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 ((le n x).trans (le_abs_self _)))
    · exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top q0 qt mb.eLpNorm_lt_top).ne
    · have a : Tendsto (fun n => ‖f x - (P n).eval x‖ₑ) atTop (𝓝 0) := by
        have c := (tendsto_const_nhds (x := f x)).sub (lim x)
        rw [sub_self] at c
        simpa using c.eNorm
      have c := (ENNReal.continuous_rpow_const (y := q.toReal)).tendsto 0 |>.comp a
      rwa [ENNReal.zero_rpow_of_pos r0] at c
  have T2 : Tendsto (fun n => eLpNorm (fun x => f x - (P n).eval x) q (gaussianReal 0 1)) atTop (𝓝 0) := by
    have c := (ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto 0 |>.comp T
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at c
    refine c.congr fun n => ?_
    exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal q0 qt (mf.sub (aesm_eval (P n)))).symm
  intro δ δ0
  obtain ⟨n, hn⟩ := (T2.eventually_le_const (ENNReal.ofReal_pos.2 δ0)).exists
  exact ⟨P n, hn⟩

/-- the Taylor polynomials of `x ↦ Re (z e^{itx})` -/
lemma polyAppr_trig (q0 : q ≠ 0) (qt : q ≠ ⊤) (z : ℂ) (t : ℝ) :
    PolyAppr q fun x => (z * Complex.exp ((t * x : ℝ) * Complex.I)).re := by
  set P : ℕ → ℝ[X] := fun n => ∑ k ∈ Finset.range n,
    C ((z * ((t : ℂ) * Complex.I) ^ k / (k ! : ℂ)).re) * X ^ k with hP
  have ev : ∀ n x, (P n).eval x
      = (z * ∑ k ∈ Finset.range n, (((t * x : ℝ) : ℂ) * Complex.I) ^ k / (k ! : ℂ)).re := fun n x => by
    rw [hP, Finset.mul_sum, Complex.re_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : z * ((((t * x : ℝ) : ℂ) * Complex.I) ^ k / (k ! : ℂ))
        = z * ((t : ℂ) * Complex.I) ^ k / (k ! : ℂ) * (x ^ k : ℝ) := by
      push_cast
      ring
    rw [e, Complex.re_mul_ofReal, eval_mul, eval_C, eval_pow, eval_X]
  refine PolyAppr.of_tendsto q0 qt P (b := fun x => ‖z‖ * (2 * Real.exp (|t * x|)))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (((memLp_exp_abs t q0 qt).const_mul 2).const_mul ‖z‖) (fun n x => ?_) (fun x => ?_)
  · have nw : ‖((t * x : ℝ) : ℂ) * Complex.I‖ = |t * x| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [ev, ← Complex.sub_re, ← mul_sub, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    have a : ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ ≤ Real.exp (|t * x|) := by
      rw [Complex.norm_exp_ofReal_mul_I]
      exact Real.one_le_exp (abs_nonneg _)
    have c : ‖∑ k ∈ Finset.range n, (((t * x : ℝ) : ℂ) * Complex.I) ^ k / (k ! : ℂ)‖ ≤ Real.exp (|t * x|) := by
      refine (norm_sum_le _ _).trans (le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        (Real.sum_le_exp_of_nonneg (abs_nonneg (t * x)) n))
      rw [norm_div, norm_pow, nw, Complex.norm_natCast]
    linarith
  · have s := NormedSpace.expSeries_div_hasSum_exp (((t * x : ℝ) : ℂ) * Complex.I)
    rw [← Complex.exp_eq_exp_ℂ] at s
    have c := (s.tendsto_sum_nat.const_mul z)
    have d := (Complex.continuous_re.tendsto _).comp c
    exact d.congr fun n => (ev n x).symm

/-- uniform approximation gives approximation in `L^q(γ)` -/
lemma eLpNorm_le_of_bound {h : ℝ → ℝ} {c : ℝ} (mh : AEStronglyMeasurable h (gaussianReal 0 1)) (hb : ∀ x, ‖h x‖ ≤ c) :
    eLpNorm h q (gaussianReal 0 1) ≤ ENNReal.ofReal c := by
  refine (eLpNorm_le_of_ae_bound mh (.of_forall hb)).trans ?_
  rw [measure_univ, ENNReal.one_rpow, one_mul]

lemma polyAppr_periodic (q0 : q ≠ 0) (q1 : 1 ≤ q) (qt : q ≠ ⊤) {T : ℝ} [hT : Fact (0 < T)]
    (F : C(AddCircle T, ℝ)) : PolyAppr q fun x => F (x : AddCircle T) := by
  have cF : Continuous fun x : ℝ => F (x : AddCircle T) := F.continuous.comp (AddCircle.continuous_mk' T)
  refine PolyAppr.of_approx q1 cF.aestronglyMeasurable fun δ δ0 => ?_
  set G : C(AddCircle T, ℂ) := ⟨fun y => (F y : ℂ), Complex.continuous_ofReal.comp F.continuous⟩ with hG
  have mem : G ∈ (Submodule.span ℂ (range (@AddCircle.fourier T))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]
    exact Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at mem
  obtain ⟨H, hH, dH⟩ := mem δ δ0
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hH
  set g : ℝ → ℝ := fun x => ∑ n ∈ c.support,
    (c n * Complex.exp (((2 * Real.pi * n / T) * x : ℝ) * Complex.I)).re with hg
  have ev : ∀ x : ℝ, g x = ((c.sum fun n a => a • AddCircle.fourier (T := T) n) (x : AddCircle T)).re := fun x => by
    rw [hg, Finsupp.sum, sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ContinuousMap.smul_apply, AddCircle.fourier_coe_apply, smul_eq_mul]
    congr 3
    push_cast
    ring
  have cg : Continuous g := by
    rw [hg]
    fun_prop
  refine ⟨g, cg.aestronglyMeasurable, ?_, ?_⟩
  · rw [hg]
    exact PolyAppr.sum q1 _ (fun n => Continuous.aestronglyMeasurable (by fun_prop)) fun n _ =>
      polyAppr_trig q0 qt (c n) _
  · refine eLpNorm_le_of_bound (cF.sub cg).aestronglyMeasurable fun x => ?_
    have d := ContinuousMap.dist_apply_le_dist (f := G) (g := c.sum fun n a => a • AddCircle.fourier (T := T) n)
      (x : AddCircle T)
    have d' := d.trans dH.le
    rw [dist_eq_norm] at d'
    rw [ev, Real.norm_eq_abs]
    refine le_trans ?_ d'
    have e : F (x : AddCircle T) - ((c.sum fun n a => a • AddCircle.fourier (T := T) n) (x : AddCircle T)).re
        = (G (x : AddCircle T) - (c.sum fun n a => a • AddCircle.fourier (T := T) n) (x : AddCircle T)).re := by
      rw [Complex.sub_re]
      rfl
    rw [e]
    exact Complex.abs_re_le_norm _

/-- compactly supported continuous functions are limits of polynomials -/
lemma polyAppr_compact (q0 : q ≠ 0) (q1 : 1 ≤ q) (qt : q ≠ ⊤) (cf : Continuous f) (sf : HasCompactSupport f) :
    PolyAppr q f := by
  have r0 : 0 < q.toReal := ENNReal.toReal_pos q0 qt
  obtain ⟨M, hM⟩ := sf.exists_bound_of_continuous cf
  obtain ⟨R, R0, hR⟩ := sf.isCompact.isBounded.exists_pos_norm_le
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have zero : ∀ x : ℝ, R < |x| → f x = 0 := fun x h => by
    refine image_eq_zero_of_notMem_tsupport fun m => ?_
    have := hR x m
    rw [Real.norm_eq_abs] at this
    linarith
  refine PolyAppr.of_approx q1 cf.aestronglyMeasurable fun δ δ0 => ?_
  set s : ℕ → Set ℝ := fun n => {x | (n : ℝ) ≤ |x|} with hs
  have ms : ∀ n, MeasurableSet (s n) := fun n => measurableSet_le measurable_const measurable_norm
  have T : Tendsto (fun n => gaussianReal 0 1 (s n)) atTop (𝓝 0) := by
    have anti : Antitone s := fun m n h x hx => le_trans (by exact_mod_cast h) (show (n : ℝ) ≤ |x| from hx)
    have e : ⋂ n, s n = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact absurd (mem_iInter.1 hx n) (not_le.2 hn)
    have c := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1) (fun n => (ms n).nullMeasurableSet) anti
      ⟨0, measure_ne_top _ _⟩
    rwa [e, measure_empty] at c
  have T2 : Tendsto (fun n => ENNReal.ofReal (2 * M) * gaussianReal 0 1 (s n) ^ (1 / q.toReal)) atTop (𝓝 0) := by
    have c := (ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto 0 |>.comp T
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at c
    have d := ENNReal.Tendsto.const_mul c (a := ENNReal.ofReal (2 * M)) (.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at d
  obtain ⟨n, hn, hR'⟩ := ((T2.eventually_le_const (ENNReal.ofReal_pos.2 δ0)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop R)).exists
  set L : ℝ := (n : ℝ) + 1 with hL
  have L0 : 0 < L := by positivity
  have hT : Fact (0 < 2 * L) := ⟨by linarith⟩
  have ends : f (-L) = f (-L + 2 * L) := by
    rw [zero (-L) (by rw [abs_neg, abs_of_pos L0]; linarith),
      zero (-L + 2 * L) (by rw [show -L + 2 * L = L by ring, abs_of_pos L0]; linarith)]
  set F : C(AddCircle (2 * L), ℝ) := ⟨AddCircle.liftIco (2 * L) (-L) f,
    AddCircle.liftIco_continuous ends cf.continuousOn⟩ with hF
  have cF : Continuous fun x : ℝ => F (x : AddCircle (2 * L)) := F.continuous.comp (AddCircle.continuous_mk' _)
  refine ⟨fun x => F (x : AddCircle (2 * L)), cF.aestronglyMeasurable, polyAppr_periodic q0 q1 qt F, ?_⟩
  have Fb : ∀ y, ‖F y‖ ≤ M := fun y => by
    obtain ⟨x, hx, rfl⟩ := (AddCircle.coe_image_Ico_eq (2 * L) (-L)).ge (mem_univ y)
    change ‖AddCircle.liftIco (2 * L) (-L) f x‖ ≤ M
    rw [AddCircle.liftIco_coe_apply hx]
    exact hM _
  have le : ∀ x, ‖f x - F (x : AddCircle (2 * L))‖ ≤ ‖(s n).indicator (fun _ => 2 * M) x‖ := by
    intro x
    by_cases hx : x ∈ s n
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M)]
      exact ((norm_sub_le _ _).trans (add_le_add (hM _) (Fb _))).trans (two_mul M).ge
    · rw [indicator_of_notMem hx, norm_zero, norm_le_zero_iff, sub_eq_zero]
      have h : |x| < n := not_le.1 hx
      have mem : x ∈ Ico (-L) (-L + 2 * L) := by
        have := abs_lt.1 h
        exact ⟨by linarith, by linarith⟩
      exact (AddCircle.liftIco_coe_apply mem).symm
  refine (eLpNorm_mono (cf.sub cF).aestronglyMeasurable le).trans ?_
  rw [eLpNorm_indicator_const (ms n).nullMeasurableSet q0 qt, Real.enorm_eq_ofReal (by positivity : (0 : ℝ) ≤ 2 * M)]
  exact hn

/-- **polynomial density** -/
lemma polyAppr_memLp (q0 : q ≠ 0) (q1 : 1 ≤ q) (qt : q ≠ ⊤) (hf : MemLp f q (gaussianReal 0 1)) : PolyAppr q f := by
  refine PolyAppr.of_approx q1 hf.aestronglyMeasurable fun δ δ0 => ?_
  obtain ⟨g, sg, le, cg, mg⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le qt (ENNReal.ofReal_pos.2 δ0).ne'
  exact ⟨g, mg.aestronglyMeasurable, polyAppr_compact q0 q1 qt cg sg, le⟩

end SGF.StartText
