module

public import SinkhornGradientFlow.Independent.ArrayDensity
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # Preliminaries for Lemma `ng:lem:code-target` (line 16571)

Bounded derivatives of `P(z) e^{-|z|²}`, and the Gram form of the monomials of degree at most `24`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace SGF.Target

variable {ι : Type} [Fintype ι]

/-! ## `P(z) e^{-|z|²}` -/

def gp (P : MvPolynomial ι ℝ) (z : EuclideanSpace ℝ ι) : ℝ := MvPolynomial.eval (fun i => z i) P * Real.exp (-‖z‖ ^ 2)

lemma abs_coord_le (z : EuclideanSpace ℝ ι) (i : ι) : |z i| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le z i

lemma analytic_coord (i : ι) : AnalyticOnNhd ℝ (fun z : EuclideanSpace ℝ ι => z i) univ := by
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ ι →L[ℝ] ℝ, ∀ z, L z = z i :=
    ⟨EuclideanSpace.proj i, fun z => rfl⟩
  rw [show (fun z : EuclideanSpace ℝ ι => z i) = L from funext fun z => (hL z).symm]
  exact L.analyticOnNhd _

lemma analytic_eval (P : MvPolynomial ι ℝ) :
    AnalyticOnNhd ℝ (fun z : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => z i) P) univ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticOnNhd_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (analytic_coord i)

lemma analytic_normSq : AnalyticOnNhd ℝ (fun z : EuclideanSpace ℝ ι => ‖z‖ ^ 2) univ := by
  have e : (fun z : EuclideanSpace ℝ ι => ‖z‖ ^ 2) = fun z => ∑ i, z i ^ 2 :=
    funext fun z => EuclideanSpace.real_norm_sq_eq z
  rw [e]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ => (analytic_coord i).pow 2

lemma analytic_gp (P : MvPolynomial ι ℝ) : AnalyticOnNhd ℝ (gp P) univ := by
  refine (analytic_eval P).mul fun z _ => ?_
  exact (analytic_normSq z (mem_univ z)).neg.rexp

lemma contDiff_gp (P : MvPolynomial ι ℝ) : ContDiff ℝ ∞ (gp P) := (analytic_gp P).contDiff

lemma pow_exp_le (n : ℕ) : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → x ^ n * Real.exp (-x ^ 2) ≤ C := by
  refine ⟨n.factorial * Real.exp 1, fun x x0 => ?_⟩
  have h1 : x ^ n ≤ n.factorial * Real.exp x := by
    have := Real.pow_div_factorial_le_exp x x0 n
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  calc x ^ n * Real.exp (-x ^ 2) ≤ n.factorial * Real.exp x * Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = n.factorial * Real.exp (x - x ^ 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ n.factorial * Real.exp 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [sq_nonneg (x - 1 / 2)]

/-- `P e^{-|z|²}` is bounded -/
lemma gp_bounded (P : MvPolynomial ι ℝ) : ∃ C, ∀ z, |gp P z| ≤ C := by
  classical
  choose K hK using pow_exp_le
  refine ⟨∑ m ∈ P.support, |P.coeff m| * K (∑ i, m i), fun z => ?_⟩
  rw [gp, MvPolynomial.eval_eq', sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  rw [abs_mul, abs_mul, mul_assoc, abs_prod, Real.abs_exp]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hK _ ‖z‖ (norm_nonneg _))) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  rw [← prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le z i) _

/-- the partial derivative of `P e^{-|z|²}` -/
def dP (i : ι) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  MvPolynomial.pderiv i P - 2 * MvPolynomial.X i * P

lemma fderiv_eval (P : MvPolynomial ι ℝ) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => z i) P)
      (∑ i, MvPolynomial.eval (fun i => z i) (MvPolynomial.pderiv i P) • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
  classical
  have coord : ∀ i : ι, HasFDerivAt (fun z : EuclideanSpace ℝ ι => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_smul, sum_const_zero]
    exact hasFDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add, add_smul, sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine (hp.mul (coord j)).congr_fderiv ?_
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, add_smul, sum_add_distrib,
      MvPolynomial.pderiv_X, smul_sum, smul_smul]
    rw [add_comm]
    congr 1
    · exact sum_congr rfl fun i _ => by rw [mul_comm]
    · rw [sum_eq_single j (fun i _ ne => by rw [Pi.single_eq_of_ne' ne, map_zero, mul_zero, zero_smul])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, map_one, mul_one]

lemma fderiv_gp (P : MvPolynomial ι ℝ) :
    fderiv ℝ (gp P) = fun z => ∑ i, gp (dP i P) z • EuclideanSpace.proj (𝕜 := ℝ) i := by
  funext z
  have e := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg).exp
  have h := (fderiv_eval P z).mul e
  refine (h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)).fderiv
  have inn : inner ℝ z w = ∑ i, z i * w i := by
    rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ => mul_comm _ _
  simp only [add_apply, smul_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply, Pi.neg_apply,
    innerSL_apply_apply, inn, smul_eq_mul, gp, dP, map_sub, map_mul, map_ofNat, MvPolynomial.eval_X,
    nsmul_eq_mul, Nat.cast_ofNat, PiLp.proj_apply]
  rw [mul_sum, ← sum_neg_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **every derivative of `P e^{-|z|²}` is bounded** -/
theorem gp_derivs (k : ℕ) (P : MvPolynomial ι ℝ) : ∃ C, ∀ z, ‖iteratedFDeriv ℝ k (gp P) z‖ ≤ C := by
  induction k generalizing P with
  | zero =>
    obtain ⟨C, hC⟩ := gp_bounded P
    exact ⟨C, fun z => by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hC z⟩
  | succ k ih =>
    choose C hC using fun i => ih (dP i P)
    refine ⟨∑ i, ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i‖ * C i, fun z => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_gp]
    set L : ι → ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) := fun i =>
      (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i) with hL
    have e : (fun z => ∑ i, gp (dP i P) z • EuclideanSpace.proj (𝕜 := ℝ) i)
        = fun z => ∑ i, (L i ∘ gp (dP i P)) z := rfl
    have sm : ∀ i, ContDiff ℝ k (L i ∘ gp (dP i P)) := fun i =>
      (L i).contDiff.comp ((contDiff_gp _).of_le (by exact_mod_cast le_top))
    rw [e, iteratedFDeriv_sum fun i _ => sm i, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    have nL : ‖L i‖ ≤ ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t => ?_
      change ‖t • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i‖ ≤ _
      rw [norm_smul, mul_comm]
    refine ((L i).norm_iteratedFDeriv_comp_left ((contDiff_gp (dP i P)).contDiffAt (x := z))
      (n := k) (by exact_mod_cast le_top)).trans ?_
    exact mul_le_mul nL (hC i z) (norm_nonneg _) (norm_nonneg _)

/-! ## monomials of degree at most `24` -/

/-- exponents of degree at most `24` -/
abbrev Ex (σ : Type) [Fintype σ] := {α : σ → Fin 25 // ∑ s, (α s : ℕ) ≤ 24}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def mon (m : σ → ℕ) (x : EuclideanSpace ℝ σ) : ℝ := ∏ s, x s ^ m s

def ex (α : Ex σ) : σ → ℕ := fun s => (α.1 s : ℕ)

lemma continuous_mon (m : σ → ℕ) : Continuous (mon m) := by
  unfold mon; fun_prop

lemma abs_mon_le (m : σ → ℕ) (x : EuclideanSpace ℝ σ) : |mon m x| ≤ ‖x‖ ^ ∑ s, m s := by
  rw [mon, abs_prod, ← prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le x s) _

lemma mon_neg (m : σ → ℕ) (x : EuclideanSpace ℝ σ) : mon m (-x) = (-1) ^ (∑ s, m s) * mon m x := by
  rw [mon, mon, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun s _ => by rw [PiLp.neg_apply, neg_pow]

lemma integrable_mon (m : σ → ℕ) : Integrable (mon m) (stdGaussian (EuclideanSpace ℝ σ)) := by
  have h : MemLp id ((∑ s, m s : ℕ) : ℝ≥0∞) (stdGaussian (EuclideanSpace ℝ σ)) :=
    IsGaussian.memLp_id _ _ (ENNReal.natCast_ne_top _)
  refine h.integrable_norm_pow'.mono' (continuous_mon m).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]; exact abs_mon_le m x

/-- the polynomial with coefficients `v` -/
def pol (v : Ex σ → ℝ) (x : EuclideanSpace ℝ σ) : ℝ := ∑ α, v α * mon (ex α) x

lemma pol_eq_zero {v : Ex σ → ℝ} (h : ∀ x, pol v x = 0) : v = 0 := by
  classical
  set emb : Ex σ → (σ →₀ ℕ) := fun α => Finsupp.equivFunOnFinite.symm (ex α) with hemb
  have inj : Function.Injective emb := fun α β h => by
    have := Finsupp.equivFunOnFinite.symm.injective h
    exact Subtype.ext (funext fun s => Fin.ext (congrFun this s))
  set P : MvPolynomial σ ℝ := ∑ α, MvPolynomial.monomial (emb α) (v α) with hP
  have P0 : P = 0 := by
    refine MvPolynomial.funext fun y => ?_
    rw [map_zero, ← h (WithLp.toLp 2 y), hP, map_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl
  funext α
  have : P.coeff (emb α) = v α := by
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [sum_eq_single α (fun β _ ne => if_neg fun h => ne (inj h.symm))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  rw [← this, P0]
  rfl

/-- the weight `e^{-|x|²}` of the Gram form -/
def wt (x : EuclideanSpace ℝ σ) : ℝ := Real.exp (-‖x‖ ^ 2)

lemma wt_pos (x : EuclideanSpace ℝ σ) : 0 < wt x := Real.exp_pos _

lemma wt_le (x : EuclideanSpace ℝ σ) : wt x ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))

lemma continuous_wt : Continuous (wt : EuclideanSpace ℝ σ → ℝ) := by
  unfold wt; fun_prop

/-- the Gram matrix of the monomials against `μ` -/
def gram (μ : Measure (EuclideanSpace ℝ σ)) (α β : Ex σ) : ℝ := ∫ x, mon (ex α) x * mon (ex β) x * wt x ∂μ

variable {μ : Measure (EuclideanSpace ℝ σ)}

lemma integrable_term (int : ∀ m : σ → ℕ, Integrable (mon m) μ) (α β : Ex σ) :
    Integrable (fun x => mon (ex α) x * mon (ex β) x * wt x) μ := by
  have e : (fun x => mon (ex α) x * mon (ex β) x) = mon (fun s => ex α s + ex β s) := by
    funext x
    rw [mon, mon, mon, ← prod_mul_distrib]
    exact prod_congr rfl fun s _ => (pow_add _ _ _).symm
  have i := int fun s => ex α s + ex β s
  rw [← e] at i
  refine i.mul_bdd (c := 1) continuous_wt.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (wt_pos x).le]; exact wt_le x

/-- the Gram form is `∫ P² e^{-|x|²}` -/
lemma gram_form (int : ∀ m : σ → ℕ, Integrable (mon m) μ) (v : Ex σ → ℝ) :
    Integrable (fun x => pol v x ^ 2 * wt x) μ ∧
      ∑ α, v α * ∑ β, gram μ α β * v β = ∫ x, pol v x ^ 2 * wt x ∂μ := by
  have e : ∀ x, pol v x ^ 2 * wt x
      = ∑ α, ∑ β, (v α * v β) * (mon (ex α) x * mon (ex β) x * wt x) := fun x => by
    rw [pol, sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun β _ => by ring
  have it : ∀ α β, Integrable (fun x => (v α * v β) * (mon (ex α) x * mon (ex β) x * wt x)) μ := fun α β =>
    (integrable_term int α β).const_mul _
  simp only [e]
  refine ⟨integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => it α β, ?_⟩
  rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => it α β]
  refine sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => it α β, mul_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [integral_const_mul, gram]; ring

/-- **the Gaussian Gram form is positive definite** -/
theorem gram_gauss : ∃ lam > 0, ∀ v : Ex σ → ℝ,
    lam * ∑ α, v α ^ 2 ≤ ∫ x, pol v x ^ 2 * wt x ∂stdGaussian (EuclideanSpace ℝ σ) := by
  set γ := stdGaussian (EuclideanSpace ℝ σ) with hγ
  set Q : (Ex σ → ℝ) → ℝ := fun v => ∑ α, v α * ∑ β, gram γ α β * v β with hQ
  have form : ∀ v, Q v = ∫ x, pol v x ^ 2 * wt x ∂γ := fun v => (gram_form integrable_mon v).2
  have pos : ∀ v, v ≠ 0 → 0 < Q v := by
    intro v v0
    rw [form]
    refine lt_of_le_of_ne (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (wt_pos x).le) fun zero => v0 ?_
    have ae := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (sq_nonneg _) (wt_pos x).le)
      (gram_form integrable_mon v).1).1 zero.symm
    have cont : Continuous (pol v) := by
      unfold pol
      exact continuous_finsetSum _ fun α _ => continuous_const.mul (continuous_mon _)
    have vol : ∀ᵐ x : EuclideanSpace ℝ σ, pol v x = 0 := by
      have m : Measurable fun x : EuclideanSpace ℝ σ => ENNReal.ofReal (gaussDensity x) :=
        (CodeArr.contDiff_gaussDensity (ι := σ)).continuous.measurable.ennreal_ofReal
      rw [CodeArr.stdGaussian_eq_gaussDensity] at ae
      replace ae := (ae_withDensity_iff m).1 ae
      filter_upwards [ae] with x hx
      have := hx (ENNReal.ofReal_pos.2 (CodeArr.gaussDensity_pos x)).ne'
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (wt_pos x).ne')
    have : pol v = fun _ => 0 := Measure.eq_of_ae_eq vol cont continuous_const
    exact pol_eq_zero fun x => congrFun this x
  set sph : Set (Ex σ → ℝ) := {v | ∑ α, v α ^ 2 = 1} with hs
  have cs : IsCompact sph := by
    have box : IsCompact (Set.pi univ fun _ : Ex σ => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => CompactIccSpace.isCompact_Icc
    refine box.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) fun v hv α _ => ?_
    have h1 : v α ^ 2 ≤ ∑ β, v β ^ 2 :=
      single_le_sum (fun β _ => sq_nonneg (v β)) (Finset.mem_univ α)
    have h2 : ∑ β, v β ^ 2 = 1 := hv
    exact abs_le.1 ((sq_le_one_iff_abs_le_one (v α)).1 (h1.trans h2.le))
  have cQ : Continuous Q := by rw [hQ]; fun_prop
  have low : ∃ lam > 0, ∀ v ∈ sph, lam ≤ Q v := by
    refine cs.exists_forall_le' cQ.continuousOn fun v hv => pos v fun v0 => ?_
    have h2 : ∑ β, v β ^ 2 = 1 := hv
    simp [v0] at h2
  obtain ⟨lam, lam0, low⟩ := low
  refine ⟨lam, lam0, fun v => ?_⟩
  rw [← form]
  have nn : 0 ≤ ∑ α, v α ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases nn.lt_or_eq with p | z
  · set t := √(∑ α, v α ^ 2) with ht
    have t0 : 0 < t := Real.sqrt_pos.2 p
    have t2 : t ^ 2 = ∑ α, v α ^ 2 := Real.sq_sqrt nn
    have mem : (fun α => t⁻¹ * v α) ∈ sph := by
      change ∑ α, (t⁻¹ * v α) ^ 2 = 1
      simp only [mul_pow, ← mul_sum]
      rw [← t2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ t0.ne')]
    have scale : Q (fun α => t⁻¹ * v α) = (t ^ 2)⁻¹ * Q v := by
      simp only [hQ, mul_sum]
      exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by rw [← inv_pow]; ring
    have := low _ mem
    rw [scale, ← t2] at *
    rwa [inv_mul_eq_div, le_div_iff₀ (by positivity)] at this
  · have v0 : v = 0 := by
      funext α
      have := (sum_eq_zero_iff_of_nonneg fun β _ => sq_nonneg (v β)).1 z.symm α (Finset.mem_univ α)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [← z, mul_zero, v0]
    simp [hQ]

end SGF.Target
