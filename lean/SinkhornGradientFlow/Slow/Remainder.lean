module

public import SinkhornGradientFlow.Slow.Targets
public import SinkhornGradientFlow.Slow.PolyLog
import SinkhornGradientFlow.Independent.ExpansionMain
import SinkhornGradientFlow.Independent.ExpansionEnergy

/-! # Proposition C.11: the gradient of the remainder of the moment expansion (Lemma C.2 with one derivative), and the moment
polynomials of two independent blocks (l. 17710–17720) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

section remainder

variable {ι : Type} [Fintype ι]

theorem contDiff_momentJ (En : MvPolynomial (MomentVar ι) ℝ) (n : ℕ) (q p : Measure (EuclideanSpace ℝ ι)) {k : WithTop ℕ∞} : ContDiff ℝ k (momentJ En n q p) :=
  ContDiff.sum fun _ _ => ContDiff.sum fun α _ => contDiff_const.mul (contDiff_monomialAt α)

/-- the bound with an extended integral gives the bound with a real integral -/
theorem gaussianMoment_real {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] {a C₁ : ℝ} {μ : Measure V} [IsProbabilityMeasure μ] (ha : 0 < a)
    (hp : GaussianMomentLE a C₁ μ) : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) μ ∧ ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂μ ≤ C₁ := by
  have m : AEStronglyMeasurable (fun y : V => Real.exp (a * ‖y‖ ^ 2)) μ := (by fun_prop : Measurable fun y : V => Real.exp (a * ‖y‖ ^ 2)).aestronglyMeasurable
  have pos : 0 ≤ᵐ[μ] fun y => Real.exp (a * ‖y‖ ^ 2) := .of_forall fun _ => (Real.exp_pos _).le
  have i : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) μ := (lintegral_ofReal_ne_top_iff_integrable m pos).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp)
  refine ⟨i, ?_⟩
  have h1 : (1 : ℝ) ≤ ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂μ := by
    have h := integral_mono (μ := μ) (integrable_const (1 : ℝ)) i fun y => Real.one_le_exp (mul_nonneg ha.le (sq_nonneg _))
    simpa using h
  unfold GaussianMomentLE at hp
  rw [← ofReal_integral_eq_lintegral_ofReal i pos] at hp
  have C0 : 0 ≤ C₁ := by
    by_contra c
    rw [ENNReal.ofReal_of_nonpos (not_le.1 c).le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hp
    linarith
  exact (ENNReal.ofReal_le_ofReal_iff C0).1 hp

/-- the remainder of the expansion of the gradient of the first variation is `𝒫 t^49` -/
theorem remainder_gradient (C₀ : ℝ) {a : ℝ} (C₁ : ℝ) (ha : 0 < a) : ∃ C ≥ 1, ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∀ L, 1 ≤ L → L ≤ C₀ * √(Real.log (1 / t)) →
    ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ p q : PTwo (EuclideanSpace ℝ ι), GaussianMomentLE a C₁ p.meas → (∀ᵐ x ∂q.meas, ‖x‖ ≤ L) → ∀ x, ‖x‖ ≤ L →
      ‖gradient (energyJ ε q p) x - ∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) • gradient (momentJ (Mom.EnU ι n) n q.meas p.meas) x‖ ≤ C * t ^ 49 * (1 + L) ^ C := by
  obtain ⟨t₀, t0, ht₀⟩ := Ident.exists_t0 C₀ (Ident.N0 a C₁)
  refine ⟨max 1 (Ident.Cj a C₁ 1), le_max_left _ _, t₀, t0, fun t ht L hL hL' ε hε p q hp hq x hx => ?_⟩
  have hs : Ident.Small a C₁ L t := by
    have h := ht₀ t ht.1 ht.2 _ rfl (hL.trans hL')
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) ht.1.le).trans_lt h
  have : IsProbabilityMeasure p.meas := (p : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  have hp := gaussianMoment_real ha hp
  set T : Ident.Target ι a C₁ := ⟨p, ha, hp.1, hp.2⟩ with hT
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  -- `q` as the law of a bounded variable
  have mX : MemLp (fun x : EuclideanSpace ℝ ι => x) ⊤ q.meas := memLp_top_of_bound measurable_id.aestronglyMeasurable L hq
  set X : Lp (EuclideanSpace ℝ ι) ⊤ q.meas := mX.toLp _ with hX
  have Xn : ‖X‖ ≤ L := by
    rw [hX, Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
    refine (eLpNorm_le_of_ae_bound measurable_id.aestronglyMeasurable hq).trans (by simp)
  have law : lawOfBdd X = q := by
    refine PTwo.ext_meas ?_
    rw [Ident.lawOfBdd_meas, Measure.map_congr mX.coeFn_toLp]
    exact Measure.map_id
  -- the expansion of the gradient
  have smJ : Differentiable ℝ (energyJ ε q p) := (energyJ_smooth_velocity ε q p ⟨a, ha, hp.1⟩).1.differentiable (by simp)
  have rem : HasGradientAt (remainderJ (Mom.EnU ι) ε q p) (gradient (energyJ ε q p) x - ∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) • gradient (momentJ (Mom.EnU ι n) n q.meas p.meas) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_sum]
    refine ((smJ x).hasGradientAt.hasFDerivAt).fun_sub (HasFDerivAt.fun_sum fun n _ => ?_)
    rw [hε, inv_inv, map_smul]
    exact (((contDiff_momentJ (Mom.EnU ι n) n q.meas p.meas (k := 1)).differentiable one_ne_zero x).hasGradientAt.hasFDerivAt).const_mul _
  set g := gradient (energyJ ε q p) x - ∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) • gradient (momentJ (Mom.EnU ι n) n q.meas p.meas) x with hg
  have b := Ident.Gj_bound (P := q.meas) T ε (fun _ : Fin 1 => g) ht.1 hε hL hs Xn hx (k := 0) (by norm_num) Fin.elim0
  rw [iteratedFDeriv_zero_apply, Ident.Gj, law, iteratedFDeriv_one_apply, rem.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] at b
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one] at b
  rw [abs_of_nonneg (sq_nonneg _), sq] at b
  have p1 : 0 ≤ (1 + L) := by linarith
  have h1 : ‖g‖ ≤ Ident.Cj a C₁ 1 * t ^ 49 * (1 + L) ^ Ident.Cj a C₁ 1 := by
    rcases (norm_nonneg g).eq_or_lt with h | h
    · rw [← h]
      have : 0 ≤ Ident.Cj a C₁ 1 := by unfold Ident.Cj; positivity
      have := ht.1
      positivity
    · exact le_of_mul_le_mul_right b h
  refine h1.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht.1.le _)) (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _))
    (Real.rpow_nonneg p1 _) (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (pow_nonneg ht.1.le _))

end remainder

section two

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- the potentials of two independent factors add -/
theorem Wf_two {A : Type*} [CommRing A] [Algebra ℚ A] {m m' : (ι →₀ ℕ) → A} {g g' : (κ →₀ ℕ) → A} (hm : m 0 = 1) (hm' : m' 0 = 1) (hg : g 0 = 1) (hg' : g' 0 = 1) :
    Fml.Wf (Fml.prodM m g) (Fml.prodM m' g') = Fml.ren1S (Fml.Wf m m') + Fml.ren2S (Fml.Wf g g') := by
  have c1 := Fml.cc_Wf (ι := ι) hm hm'
  have c2 := Fml.cc_Wf (ι := κ) hg hg'
  have c : PowerSeries.constantCoeff (Fml.ren1S (κ := κ) (Fml.Wf m m') + Fml.ren2S (Fml.Wf g g')) = 0 := by
    rw [map_add, Fml.ren1S, Fml.ren2S, Fml.constantCoeff_map', Fml.constantCoeff_map', c1, c2, map_zero, map_zero, add_zero]
  refine ((Fml.gains_W (Fml.prodM_zero hm hg) (Fml.prodM_zero hm' hg')).eq_fix c ?_).symm
  rw [Function.comp_apply, Fml.ren_nz_logS_Kop hm hg c1 c2, Fml.ren_nz_logS_Kop hm' hg' (Fml.cc_Psi hm c1) (Fml.cc_Psi hg c2), Fml.Wf_eq hm hm', Fml.Wf_eq hg hg']

theorem momentJ_two (q p : Measure (EuclideanSpace ℝ ι)) (q' p' : Measure (EuclideanSpace ℝ κ)) [IsProbabilityMeasure q] [IsProbabilityMeasure p]
    [IsProbabilityMeasure q'] [IsProbabilityMeasure p'] (n : ℕ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    momentJ (Mom.EnU (ι ⊕ κ) n) n (prodLaw q q') (prodLaw p p') (joinE x y) = momentJ (Mom.EnU ι n) n q p x + momentJ (Mom.EnU κ n) n q' p' y := by
  classical
  have := Mom.isProb_prodLaw q q'
  have := Mom.isProb_prodLaw p p'
  have h : momentJ (Mom.En (ι ⊕ κ) n) n (prodLaw q q') (prodLaw p p') (joinE x y) = momentJ (Mom.En ι n) n q p x + momentJ (Mom.En κ n) n q' p' y := by
    rw [Mom.momentJ_En, Mom.momentJ_En, Mom.momentJ_En, Mom.rawMoment_prod, Mom.rawMoment_prod]
    have J : Mom.Jpoly (Fml.prodM (rawMoment q) (rawMoment q')) (Fml.prodM (rawMoment p) (rawMoment p')) n
        = Fml.ren1 (Mom.Jpoly (rawMoment q) (rawMoment p) n) + Fml.ren2 (Mom.Jpoly (rawMoment q') (rawMoment p') n) := by
      rw [Mom.Jpoly, Mom.Jpoly, Mom.Jpoly, Wf_two (Mom.rawMoment_zero q) (Mom.rawMoment_zero q) (Mom.rawMoment_zero q') (Mom.rawMoment_zero q'),
        Wf_two (Mom.rawMoment_zero q) (Mom.rawMoment_zero p) (Mom.rawMoment_zero q') (Mom.rawMoment_zero p'), map_add, map_add,
        PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, map_sub, map_sub]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
    rw [J, map_add, Fml.ren1, Fml.ren2, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    rfl
  unfold Mom.EnU
  convert h

end two

end SGF.SlowText
