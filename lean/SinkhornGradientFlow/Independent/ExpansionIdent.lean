module
public import Mathlib
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Independent.FormalSinkhorn
public import SinkhornGradientFlow.Independent.Jets
public import SinkhornGradientFlow.Independent.LogPartitionSmooth

/-!
# The Taylor coefficients of the potential are the formal coefficients
-/

@[expose] public section
open Set Metric Filter Topology MeasureTheory Asymptotics Finset
open scoped ContDiff Nat RealInnerProductSpace
noncomputable section
set_option maxSynthPendingDepth 3
namespace SGF.Ident
open SGF.Fml SGF.Jet SGF.Pot SGF.Bnd

variable {ι : Type} [Fintype ι]

/-- evaluation at a point of the Euclidean space -/
def ev (z : (EuclideanSpace ℝ ι)) : (MvPolynomial ι ℝ) →+* ℝ := MvPolynomial.eval fun i => z i

lemma ev_monomial (z : (EuclideanSpace ℝ ι)) (β : ι →₀ ℕ) (c : ℝ) :
    ev z (MvPolynomial.monomial β c) = c * monomialAt β z := by
  rw [ev, MvPolynomial.eval_monomial, monomialAt, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

lemma ev_cont (p : (MvPolynomial ι ℝ)) : Continuous fun z : (EuclideanSpace ℝ ι) => ev z p :=
  (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun i => (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i))

/-! ### moments -/

section moments

variable (μ : Measure (EuclideanSpace ℝ ι))

/-- all exponential moments -/
def ExpMom : Prop := ∀ K : ℕ, Integrable (fun z => Real.exp ‖z‖ ^ K) μ

lemma abs_monomialAt_le (β : ι →₀ ℕ) (z : (EuclideanSpace ℝ ι)) :
    |monomialAt β z| ≤ Real.exp ‖z‖ ^ (∑ i, β i) := by
  unfold monomialAt
  rw [Finset.abs_prod, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  have h := PiLp.norm_apply_le z i
  rw [Real.norm_eq_abs] at h
  linarith [Real.add_one_le_exp ‖z‖]

lemma monomialAt_cont (β : ι →₀ ℕ) : Continuous fun z : (EuclideanSpace ℝ ι) => monomialAt β z := by
  unfold monomialAt
  exact continuous_finsetProd _ fun i _ => (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).pow _

variable {μ}

lemma int_monomialAt (hμ : ExpMom μ) (β : ι →₀ ℕ) : Integrable (fun z => monomialAt β z) μ :=
  (hμ (∑ i, β i)).mono' (monomialAt_cont β).aestronglyMeasurable
    (Eventually.of_forall fun z => abs_monomialAt_le β z)

lemma int_ev (hμ : ExpMom μ) (p : (MvPolynomial ι ℝ)) : Integrable (fun z => ev z p) μ := by
  induction p using MvPolynomial.induction_on' with
  | monomial β c => simp only [ev_monomial]; exact (int_monomialAt hμ β).const_mul c
  | add p q hp hq => simp only [map_add]; exact hp.add hq

lemma Em_eq (hμ : ExpMom μ) (p : (MvPolynomial ι ℝ)) : Em (rawMoment μ) p = ∫ z, ev z p ∂μ := by
  induction p using MvPolynomial.induction_on' with
  | monomial β c =>
    simp only [ev_monomial]
    rw [Em_monomial, integral_const_mul, rawMoment]
  | add p q hp hq =>
    simp only [map_add]
    rw [hp, hq, integral_add (int_ev hμ p) (int_ev hμ q)]

lemma rawMoment_zero' [IsProbabilityMeasure μ] : rawMoment μ (0 : ι →₀ ℕ) = 1 := by
  simp [rawMoment, monomialAt]

/-- `⟨z, y⟩^k / k!` by the multinomial theorem -/
lemma pow_inner (k : ℕ) (z y : (EuclideanSpace ℝ ι)) :
    ⟪z, y⟫ ^ k / k ! = ∑ β ∈ ordI ι k, (ifact β : ℝ) * monomialAt β y * monomialAt β z := by
  classical
  have e1 : ⟪z, y⟫ = ∑ i, z i * y i := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  have e2 : ∑ β ∈ ordI ι k, (ifact β : ℝ) * monomialAt β y * monomialAt β z
      = ∑ f ∈ piAntidiag (univ : Finset ι) k, (∏ i, ((f i)! : ℝ))⁻¹ * ∏ i, (z i * y i) ^ f i := by
    refine sum_bij' (fun β _ => ⇑β) (fun f _ => Finsupp.equivFunOnFinite.symm f) ?_ ?_ ?_ ?_ ?_
    · intro β hβ
      rw [mem_ordI, Finsupp.degree_eq_sum] at hβ
      rw [mem_piAntidiag]
      exact ⟨hβ, fun _ _ => mem_univ _⟩
    · intro f hf
      rw [mem_piAntidiag] at hf
      rw [mem_ordI, Finsupp.degree_eq_sum]
      exact hf.1
    · intro β _
      exact Finsupp.equivFunOnFinite.symm_apply_apply β
    · intro f _
      rfl
    · intro β _
      have f : (ifact β : ℝ) = (∏ i, ((β i)! : ℝ))⁻¹ := by
        rw [ifact, Finsupp.prod_fintype _ _ fun _ => Nat.factorial_zero]
        push_cast
        ring
      rw [f, monomialAt, monomialAt, mul_assoc]
      congr 1
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by rw [mul_pow, mul_comm]
  rw [e1, e2, sum_pow_eq_sum_piAntidiag, sum_div]
  refine sum_congr rfl fun f hf => ?_
  rw [mem_piAntidiag] at hf
  have sp := Nat.multinomial_spec univ f
  rw [hf.1] at sp
  have c : (∏ i, ((f i)! : ℝ)) * (Nat.multinomial univ f : ℝ) = (k ! : ℝ) := by exact_mod_cast sp
  have p0 : (∏ i, ((f i)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => by exact_mod_cast Nat.factorial_ne_zero _
  have k0 : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← c] at k0 ⊢
  have m0 := right_ne_zero_of_mul k0
  field_simp

lemma coeff_expS_C_X (c : ℝ) (n : ℕ) :
    PowerSeries.coeff n (expS (PowerSeries.C c * PowerSeries.X)) = c ^ n / n ! := by
  have e : expS (PowerSeries.C c * PowerSeries.X) = PowerSeries.rescale c (PowerSeries.exp ℝ) := by
    rw [PowerSeries.rescale_eq_subst, expS, PowerSeries.smul_eq_C_mul]
  rw [e, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

/-- `∫ e^{b⟨z,y⟩} F(b, z) dμ(z)` as a formal series -/
lemma ev_Kop (hμ : ExpMom μ) (F : PowerSeries (MvPolynomial ι ℝ)) (y : (EuclideanSpace ℝ ι)) (n : ℕ) :
    Integrable (fun z => PowerSeries.coeff n
      (expS (PowerSeries.C ⟪z, y⟫ * PowerSeries.X) * PowerSeries.map (ev z) F)) μ ∧
    ev y (PowerSeries.coeff n (Kop (rawMoment μ) F))
      = ∫ z, PowerSeries.coeff n
          (expS (PowerSeries.C ⟪z, y⟫ * PowerSeries.X) * PowerSeries.map (ev z) F) ∂μ := by
  have pt : ∀ z : (EuclideanSpace ℝ ι), PowerSeries.coeff n
      (expS (PowerSeries.C ⟪z, y⟫ * PowerSeries.X) * PowerSeries.map (ev z) F)
      = ∑ x ∈ antidiagonal n, ∑ β ∈ ordI ι x.1, (ifact β : ℝ) * monomialAt β y
          * ev z (MvPolynomial.monomial β 1 * PowerSeries.coeff x.2 F) := by
    intro z
    rw [PowerSeries.coeff_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [coeff_expS_C_X, pow_inner, sum_mul, PowerSeries.coeff_map]
    refine sum_congr rfl fun β _ => ?_
    rw [map_mul, ev_monomial, one_mul]
    ring
  have i1 : ∀ x : ℕ × ℕ, ∀ β : ι →₀ ℕ, Integrable (fun z => (ifact β : ℝ) * monomialAt β y
      * ev z (MvPolynomial.monomial β 1 * PowerSeries.coeff x.2 F)) μ :=
    fun x β => (int_ev hμ _).const_mul _
  have i2 : ∀ x : ℕ × ℕ, Integrable (fun z => ∑ β ∈ ordI ι x.1, (ifact β : ℝ) * monomialAt β y
      * ev z (MvPolynomial.monomial β 1 * PowerSeries.coeff x.2 F)) μ :=
    fun x => integrable_finsetSum _ fun β _ => i1 x β
  refine ⟨(integrable_finsetSum _ fun x _ => i2 x).congr
    (Eventually.of_forall fun z => (pt z).symm), ?_⟩
  simp_rw [pt]
  rw [integral_finsetSum _ fun x _ => i2 x, coeff_Kop, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun β _ => i1 x β, kr, map_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [integral_const_mul, ← Em_eq hμ, ev_monomial, eq_ratCast]
  ring

end moments

/-! ### the identification -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : Data P (EuclideanSpace ℝ ι)} (Q : Kern d)

/-- what is needed of the second marginal -/
structure Setting (Y : Lp (EuclideanSpace ℝ ι) ⊤ P) (ν : Measure (EuclideanSpace ℝ ι)) : Prop where
  Y_mem : Y ∈ ball d.X 1
  prob : IsProbabilityMeasure ν
  mom : ExpMom ν
  hU : ∀ u ∈ d.dom, u.1.2.1 = Y → Q.U u = ∫ y, Gf ((u, y) : Wv P (EuclideanSpace ℝ ι)) ∂ν

variable {Q} {Y : Lp (EuclideanSpace ℝ ι) ⊤ P} {ν : Measure (EuclideanSpace ℝ ι)}

lemma norm_Y (h : Y ∈ ball d.X 1) : ‖Y‖ < d.L + 1 := by
  have h2 : dist Y d.X < 1 := h
  rw [dist_eq_norm] at h2
  have := norm_le_norm_add_norm_sub' Y d.X
  linarith [d.norm_X]

lemma law_expMom (h : Y ∈ ball d.X 1) : ExpMom (P.map Y) := by
  intro K
  have m := (Lp.aestronglyMeasurable Y).aemeasurable
  rw [integrable_map_measure (by fun_prop) m]
  refine (integrable_const (Real.exp (d.L + 1) ^ K)).mono'
    ((by fun_prop : Continuous fun z : (EuclideanSpace ℝ ι) => Real.exp ‖z‖ ^ K).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable Y)) ?_
  filter_upwards [ae_le_norm Y] with w hw
  change ‖Real.exp ‖Y w‖ ^ K‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (hw.trans (norm_Y h).le)) _

lemma law_prob (Y : Lp (EuclideanSpace ℝ ι) ⊤ P) : IsProbabilityMeasure (P.map Y) :=
  (Measure.isProbabilityMeasure_map_iff (Lp.aestronglyMeasurable Y).aemeasurable).2 inferInstance

lemma memLp_ev (h : Y ∈ ball d.X 1) (p : (MvPolynomial ι ℝ)) : MemLp (fun w => ev (Y w) p) ⊤ P := by
  have : ProperSpace (EuclideanSpace ℝ ι) := FiniteDimensional.proper ℝ (EuclideanSpace ℝ ι)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (EuclideanSpace ℝ ι)) (d.L + 1)).exists_bound_of_continuousOn
    (ev_cont p).continuousOn
  refine memLp_top_of_bound ((ev_cont p).comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y)) C ?_
  filter_upwards [ae_le_norm Y] with w hw
  exact hC _ (mem_closedBall_zero_iff.2 (hw.trans (norm_Y h).le))

/-- the truncated potential as a bounded label -/
def vL (h : Y ∈ ball d.X 1) (W : PowerSeries (MvPolynomial ι ℝ)) (b : ℝ) : Lp ℝ ⊤ P :=
  ∑ n ∈ range 50, b ^ n • (memLp_ev h (PowerSeries.coeff n W)).toLp _

lemma coe_vL (h : Y ∈ ball d.X 1) (W : PowerSeries (MvPolynomial ι ℝ)) (b : ℝ) :
    vL h W b =ᵐ[P] fun w => tv (PowerSeries.map (ev (Y w)) W) b := by
  set c : ℕ → Lp ℝ ⊤ P := fun n => (memLp_ev h (PowerSeries.coeff n W)).toLp _ with hc
  have all : ∀ᵐ w ∂P, ∀ n ∈ range 50, c n w = ev (Y w) (PowerSeries.coeff n W) :=
    (ae_ball_iff (range 50).countable_toSet).2 fun n _ => MemLp.coeFn_toLp _
  have sm : ∀ s : Finset ℕ, (∑ n ∈ s, b ^ n • c n : Lp ℝ ⊤ P)
      =ᵐ[P] fun w => ∑ n ∈ s, b ^ n * c n w := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (Lp.coeFn_zero ℝ ⊤ P).mono fun w hw => by simpa using hw
    | insert a s ha ih =>
      rw [sum_insert ha]
      filter_upwards [Lp.coeFn_add (b ^ a • c a) (∑ n ∈ s, b ^ n • c n),
        Lp.coeFn_smul (b ^ a) (c a), ih] with w h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul, sum_insert ha]
  change (∑ n ∈ range 50, b ^ n • c n : Lp ℝ ⊤ P) =ᵐ[P] _
  filter_upwards [sm (range 50), all] with w h1 h2
  rw [h1, tv_eq_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [h2 n hn, PowerSeries.coeff_map, mul_comm]

lemma vL_smooth (h : Y ∈ ball d.X 1) (W : PowerSeries (MvPolynomial ι ℝ)) : ContDiff ℝ ∞ (vL (P := P) h W) := by
  unfold vL
  exact ContDiff.sum fun n _ => (contDiff_id.pow n).smul contDiff_const

lemma vL_zero (h : Y ∈ ball d.X 1) {W : PowerSeries (MvPolynomial ι ℝ)} (hW : PowerSeries.constantCoeff W = 0) :
    vL (P := P) h W 0 = 0 := by
  refine sum_eq_zero fun n _ => ?_
  rcases n with - | n
  · have z : (memLp_ev h (PowerSeries.coeff 0 W)).toLp _ = (0 : Lp ℝ ⊤ P) := by
      refine Lp.ext ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_ev h (PowerSeries.coeff 0 W)),
        Lp.coeFn_zero ℝ ⊤ P] with w a b
      rw [a, b, PowerSeries.coeff_zero_eq_constantCoeff_apply, hW, map_zero]
      rfl
    rw [z, smul_zero]
  · rw [zero_pow (Nat.succ_ne_zero n), zero_smul]

/-- the labels of the truncated potential -/
def za (h : Y ∈ ball d.X 1) (W : PowerSeries (MvPolynomial ι ℝ)) (b : ℝ) : Z P (EuclideanSpace ℝ ι) := (b, Y, vL h W b)

lemma za_smooth (h : Y ∈ ball d.X 1) (W : PowerSeries (MvPolynomial ι ℝ)) : ContDiff ℝ ∞ (za (P := P) h W) :=
  contDiff_id.prodMk (contDiff_const.prodMk (vL_smooth h W))

/-- the range of `b` in which the truncated potential is admissible -/
lemma exists_beta (Q : Kern d) (h : Y ∈ ball d.X 1) {W : PowerSeries (MvPolynomial ι ℝ)}
    (hW : PowerSeries.constantCoeff W = 0) :
    ∃ β, 0 < β ∧ β ≤ Q.beta1 ∧ ∀ b ∈ Ioo (-β) β, ‖vL (P := P) h W b‖ < 1 := by
  have c : ContinuousAt (fun b => ‖vL (P := P) h W b‖) 0 :=
    (vL_smooth h W).continuous.norm.continuousAt
  have m : ∀ᶠ b in 𝓝 (0 : ℝ), ‖vL (P := P) h W b‖ < 1 :=
    c.eventually_lt_const (by change ‖vL (P := P) h W 0‖ < 1; rw [vL_zero h hW, norm_zero]; exact one_pos)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 m
  refine ⟨min r Q.beta1, lt_min hr Q.beta1_pos, min_le_right _ _, fun b hb' => hb ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (abs_lt.2 hb').trans_le (min_le_left _ _)

variable {β : ℝ} {h : Y ∈ ball d.X 1} {W : PowerSeries (MvPolynomial ι ℝ)}

lemma za_dom (hβ : β ≤ Q.beta1) (hv : ∀ b ∈ Ioo (-β) β, ‖vL (P := P) h W b‖ < 1)
    {b : ℝ} (hb : b ∈ Ioo (-β) β) {x : (EuclideanSpace ℝ ι)} (hx : ‖x‖ < d.L + 1) : (za h W b, x) ∈ d.dom := by
  refine ⟨?_, h, ?_, mem_ball_zero_iff.2 hx⟩
  · change b ∈ ball (0 : ℝ) d.beta
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_lt.2 hb).trans_le (hβ.trans Q.beta1_le)
  · change vL h W b ∈ ball (0 : Lp ℝ ⊤ P) 2
    rw [mem_ball_zero_iff]
    exact (hv b hb).trans (by norm_num)

/-- uniform bounds for the derivatives of the truncated labels -/
lemma za_bound (h : Y ∈ ball d.X 1) (W : PowerSeries (MvPolynomial ι ℝ)) (β : ℝ) (x y : (EuclideanSpace ℝ ι)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ b ∈ Icc (-β) β, ∀ i, 1 ≤ i → i ≤ 50 → ∀ (x y : (EuclideanSpace ℝ ι)),
      ‖iteratedFDeriv ℝ i (fun b => (((za (P := P) h W b, x), y) : Wv P (EuclideanSpace ℝ ι))) b‖ ≤ D ^ i := by
  set A : ℝ → Wv P (EuclideanSpace ℝ ι) := fun b => ((za (P := P) h W b, (0 : (EuclideanSpace ℝ ι))), (0 : (EuclideanSpace ℝ ι))) with hA
  have cA : ContDiff ℝ ∞ A := ((za_smooth h W).prodMk contDiff_const).prodMk contDiff_const
  have bd : ∀ i : ℕ, ∃ C, ∀ b ∈ Icc (-β) β, ‖iteratedFDeriv ℝ i A b‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn
      (cA.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).continuousOn
  choose C hC using bd
  refine ⟨1 + ∑ i ∈ range 51, |C i|, by
    have : 0 ≤ ∑ i ∈ range 51, |C i| := sum_nonneg fun _ _ => abs_nonneg _
    linarith, fun b hb i i1 i50 x y => ?_⟩
  set D := 1 + ∑ i ∈ range 51, |C i| with hD
  have D1 : 1 ≤ D := by
    have : 0 ≤ ∑ i ∈ range 51, |C i| := sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have e : (fun b => (((za (P := P) h W b, x), y) : Wv P (EuclideanSpace ℝ ι)))
      = fun b => A b + (((0, x), y) : Wv P (EuclideanSpace ℝ ι)) := by
    funext b
    rw [hA]
    change _ = ((za h W b + 0, 0 + x), 0 + y)
    rw [add_zero, zero_add, zero_add]
  have i0 : i ≠ 0 := by omega
  rw [e]
  rw [iteratedFDeriv_add_const_apply i1]
  refine le_trans ?_ (le_self_pow₀ D1 i0)
  refine ((hC i b hb).trans (le_abs_self _)).trans ?_
  have := single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
    (mem_range.2 (by omega : i < 51))
  linarith

end SGF.Ident
