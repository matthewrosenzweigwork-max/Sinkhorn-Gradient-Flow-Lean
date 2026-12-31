module

public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Plans.Payoff
public import SinkhornGradientFlow.Independent.MomentExpansionAlg
public import SinkhornGradientFlow.Independent.FormalEnergy
public import SinkhornGradientFlow.Independent.Jets
import SinkhornGradientFlow.Independent.MomentExpansion
import SinkhornGradientFlow.Independent.FormalNat
public import SinkhornGradientFlow.Independent.ExpansionDual
public import SinkhornGradientFlow.Independent.ExpansionBound
import SinkhornGradientFlow.Independent.ValueTermJet
import SinkhornGradientFlow.Independent.ValueFormula

/-!
# Lemma C.2, the energy coefficients

Manuscript lines 15718–15720: "the coefficient of order `n` in `A_b(q,q)/2 - A_b(q,p)` is our `E_n`".
The formal series `A(m,m')` of `Independent/FormalEnergy` is shown to be the expansion at `b = 0` of the true value
`A_b(q,ν) = b · payoff b⁻¹ q ν`, for a first marginal with bounded support and a second marginal with a Gaussian
moment.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Metric Asymptotics SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF

open SGF.Fml SGF.Jet SGF.Pot SGF.Bnd SGF.Ident

variable {ι : Type} [Fintype ι]

/-- naturality of the formal value under a map of the coefficients -/
lemma map_Aval {A A' : Type*} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A'] (fi : A →+* A')
    {m m' : (ι →₀ ℕ) → A} (hm : m 0 = 1) (hm' : m' 0 = 1) :
    PowerSeries.map fi (Aval m m') = Aval (fi ∘ m) (fi ∘ m') := by
  have E : ∀ (μ : (ι →₀ ℕ) → A) (F : PowerSeries (MvPolynomial ι A)),
      PowerSeries.map fi (Eser μ F) = Eser (fi ∘ μ) (mapS fi F) := by
    intro μ F
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_map, coeff_Eser, coeff_Eser, PowerSeries.coeff_map, map_Em]
  have c : PowerSeries.constantCoeff (-Wf m m' : PowerSeries (MvPolynomial ι A)) = 0 := by
    rw [map_neg, cc_Wf hm hm', neg_zero]
  have S : mapS fi (Sf m m') = Sf (fi ∘ m) (fi ∘ m') := by
    rw [Sf, map_Kop, mapS, map_expS _ c, map_neg]
    change Kop (fi ∘ m) (expS (-mapS fi (Wf m m'))) = _
    rw [map_Wf fi hm hm']
    rfl
  rw [Aval, Aval, map_add, E, E, map_Wf fi hm hm', mapS, map_logS _ (cc_Sf hm hm')]
  change _ + Eser (fi ∘ m') (logS (mapS fi (Sf m m'))) = _
  rw [S]

/-- the formal value has no constant term -/
lemma coeff_zero_Aval {A : Type*} [CommRing A] [Algebra ℚ A] {m m' : (ι →₀ ℕ) → A} (hm : m 0 = 1)
    (hm' : m' 0 = 1) : PowerSeries.coeff 0 (Aval m m') = 0 := by
  have h1 : PowerSeries.coeff 0 (Wf (ι := ι) m m') = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, cc_Wf hm hm']
  have h2 : PowerSeries.coeff 0 (logS (Sf (ι := ι) m m')) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_logS (cc_Sf hm hm')]
  rw [Aval, map_add, coeff_Eser, coeff_Eser, h1, h2, map_zero, map_zero, add_zero]

section potential

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : SGF.Pot.Data P (EuclideanSpace ℝ ι)} (Q : SGF.Pot.Kern d) {Y : Lp (EuclideanSpace ℝ ι) ⊤ P}
  {ν : Measure (EuclideanSpace ℝ ι)}

private lemma w_smoothOn (hY : Y ∈ ball d.X 1) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ ι) (d.L + 1)) :
    ContDiffOn ℝ ∞ (fun b => Q.w (b, (Y, x))) (Ioo (-Q.beta1) Q.beta1) :=
  Q.w_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hb => ⟨hb, ⟨hY, hx⟩⟩

private lemma w_deriv_le (hY : Y ∈ ball d.X 1) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ ι) (d.L + 1)) {b : ℝ} (hb : b ∈ Ioo (-Q.beta1) Q.beta1) (i : ℕ) :
    |iteratedDeriv i (fun b => Q.w (b, (Y, x))) b| ≤ d.M ^ Kw Q.K Q.m i := by
  have os : IsOpen (ball d.X 1 ×ˢ ball (0 : EuclideanSpace ℝ ι) (d.L + 1)) := isOpen_ball.prod isOpen_ball
  have m : (Y, x) ∈ ball d.X 1 ×ˢ ball (0 : EuclideanSpace ℝ ι) (d.L + 1) := ⟨hY, hx⟩
  rw [iteratedDeriv_db (β := Q.beta1) os (w := Q.w) Q.w_smooth m i b hb, ← Real.norm_eq_abs]
  have h := norm_db_le (β := Q.beta1) os (w := Q.w) Q.w_smooth i 0 (y := (b, (Y, x))) ⟨hb, m⟩
  rw [zero_add, norm_iteratedFDeriv_zero] at h
  have mS : ((b, (Y, x)) : Yx P (EuclideanSpace ℝ ι)) ∈ Q.S := ⟨hb, m⟩
  have h2 : ‖iteratedFDeriv ℝ i Q.w (b, (Y, x))‖ ≤ d.M ^ Kw Q.K Q.m i := Q.w_Bd (b, (Y, x)) mS i
  exact h.trans h2

private lemma w_rem (s : Setting Q Y ν) {x : EuclideanSpace ℝ ι} (hx : ‖x‖ < d.L + 1) {b : ℝ}
    (hb : b ∈ Ioo 0 Q.beta1) :
    |Q.w (b, (Y, x)) - tv (PowerSeries.map (ev x) (Wform P Y ν)) b| ≤ d.M ^ Kw Q.K Q.m 50 * b ^ 50 := by
  have m : (Y, x) ∈ dom2 d := ⟨s.Y_mem, mem_ball_zero_iff.2 hx⟩
  have h := (Rtay_w (d := d) hb.1 (Q := Q) hb.2).2 0 (Y, x) m
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at h
  have e : Rtay Q.w b (Y, x) = Q.w (b, (Y, x)) - tv (PowerSeries.map (ev x) (Wform P Y ν)) b := by
    have es : ∑ n ∈ Finset.range 50, (b ^ n / (n ! : ℝ)) • db n Q.w (0, (Y, x))
        = tv (PowerSeries.map (ev x) (Wform P Y ν)) b := by
      rw [tv_eq_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [db_w s hx (Finset.mem_range.1 hn), smul_eq_mul, PowerSeries.coeff_map]
      have : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp
    unfold Rtay
    rw [es]
  rw [e] at h
  exact h.trans_eq (mul_comm _ _)

private lemma exp_deriv_meas (hY : Y ∈ ball d.X 1) {μ : Measure (EuclideanSpace ℝ ι)}
    (inB : ∀ᵐ x ∂μ, x ∈ ball (0 : EuclideanSpace ℝ ι) (d.L + 1)) (y : EuclideanSpace ℝ ι) (n : ℕ) {b : ℝ}
    (hb : b ∈ Ioo (-Q.beta1) Q.beta1) :
    AEStronglyMeasurable (fun x => iteratedDeriv n (fun b => Real.exp (b * ⟪x, y⟫ - Q.w (b, (Y, x)))) b) μ := by
  have Bo : IsOpen (ball (0 : EuclideanSpace ℝ ι) (d.L + 1)) := isOpen_ball
  set G : ℝ × EuclideanSpace ℝ ι → ℝ := fun z => Real.exp (z.1 * ⟪z.2, y⟫ - Q.w (z.1, (Y, z.2))) with hG
  have Gs : ContDiffOn ℝ ∞ G (Ioo (-Q.beta1) Q.beta1 ×ˢ ball (0 : EuclideanSpace ℝ ι) (d.L + 1)) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ ι => Q.w (z.1, (Y, z.2)))
        (Ioo (-Q.beta1) Q.beta1 ×ˢ ball (0 : EuclideanSpace ℝ ι) (d.L + 1)) :=
      Q.w_smooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
        fun z hz => ⟨hz.1, ⟨hY, hz.2⟩⟩
    have h2 : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ ι => z.1 * ⟪z.2, y⟫ :=
      contDiff_fst.mul (contDiff_snd.inner ℝ contDiff_const)
    exact (h2.contDiffOn.sub h1).exp
  have cn := (db_contDiffOn (β := Q.beta1) Bo (w := G) Gs n).continuousOn
  have c' : ContinuousOn (fun x => db n G (b, x)) (ball (0 : EuclideanSpace ℝ ι) (d.L + 1)) :=
    cn.comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι => (b, x)).continuousOn
      fun x hx => ⟨hb, hx⟩
  have h := c'.aestronglyMeasurable (μ := μ) measurableSet_ball
  rw [Measure.restrict_eq_self_of_ae_mem inB] at h
  refine h.congr ?_
  filter_upwards [inB] with x hx
  exact (iteratedDeriv_db (β := Q.beta1) Bo (w := G) Gs hx n b hb).symm

end potential

/-- **The value of the variational problem has the formal expansion.** -/
theorem jet_value (q ν : PTwo (EuclideanSpace ℝ ι)) (hq : ∃ R, ∀ᵐ x ∂q.meas, ‖x‖ ≤ R)
    (hν : HasGaussianMoment ν.meas) (ε : ℝ → Coeff) (hε : ∀ b > 0, (ε b).1 = b⁻¹) :
    Jet (fun b => b * payoff (ε b) q ν) (Aval (rawMoment q.meas) (rawMoment ν.meas)) := by
  classical
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  have : IsProbabilityMeasure ν.meas := (ν : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  obtain ⟨R, hR⟩ := hq
  set L : ℝ := max R 1 with hL
  have L1 : (1 : ℝ) ≤ L := le_max_right _ _
  have hxL : ∀ᵐ x ∂q.meas, ‖x‖ ≤ L := hR.mono fun x hx => hx.trans (le_max_left _ _)
  have mid : MemLp (fun x : EuclideanSpace ℝ ι => x) ⊤ q.meas :=
    memLp_top_of_bound aestronglyMeasurable_id L hxL
  set Y : Lp (EuclideanSpace ℝ ι) ⊤ q.meas := mid.toLp _ with hYd
  have Yc : Y =ᵐ[q.meas] fun x => x := mid.coeFn_toLp
  have nY : ‖Y‖ ≤ L := by
    refine (Lp.norm_le_of_ae_bound (zero_le_one.trans L1) ?_).trans ?_
    · filter_upwards [Yc, hxL] with x h1 h2
      rw [h1]; exact h2
    · simp
  have law : q.meas = q.meas.map Y := by
    rw [Measure.map_congr Yc, Measure.map_id']
  let d : SGF.Pot.Data q.meas (EuclideanSpace ℝ ι) := ⟨L, L1, Y, nY⟩
  obtain ⟨a, ha, hi⟩ := hν
  set Q : Kern d := kerCross d ν.meas ha hi le_rfl with hQ
  have hY : Y ∈ ball d.X 1 := mem_ball_self one_pos
  have s : Setting Q Y ν.meas := setting_cross (d := d) ha hi le_rfl hY
  set β : ℝ := Q.beta1 with hβd
  have β0 : 0 < β := Q.beta1_pos
  have I : IsOpen (Ioo (-β) β) := isOpen_Ioo
  have Bo : IsOpen (ball (0 : EuclideanSpace ℝ ι) (L + 1)) := isOpen_ball
  have inB : ∀ᵐ x ∂q.meas, x ∈ ball (0 : EuclideanSpace ℝ ι) (L + 1) := by
    filter_upwards [hxL] with x hx
    rw [mem_ball_zero_iff]; linarith
  have res : q.meas.restrict (ball (0 : EuclideanSpace ℝ ι) (L + 1)) = q.meas :=
    Measure.restrict_eq_self_of_ae_mem inB
  set W := Wform q.meas Y ν.meas with hW
  have hWm : W = Wf (rawMoment q.meas) (rawMoment ν.meas) := by
    rw [hW, Wform, ← law]
  have S0 : Sf (rawMoment (q.meas.map Y)) (rawMoment ν.meas)
      = Sf (ι := ι) (rawMoment q.meas) (rawMoment ν.meas) := by rw [← law]
  have m1 : rawMoment q.meas (0 : ι →₀ ℕ) = 1 := Mom.rawMoment_zero q.meas
  have m2 : rawMoment ν.meas (0 : ι →₀ ℕ) = 1 := Mom.rawMoment_zero ν.meas
  -- the potential as a smooth function of `(b, x)`
  set w : ℝ → EuclideanSpace ℝ ι → ℝ := fun b x => Q.w (b, (Y, x)) with hw
  have wsm : ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) (L + 1), ContDiffOn ℝ ∞ (fun b => w b x) (Ioo (-β) β) :=
    fun x hx => w_smoothOn Q hY hx
  have wd : ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) (L + 1), ∀ b ∈ Ioo (-β) β, ∀ i,
      |iteratedDeriv i (fun b => w b x) b| ≤ d.M ^ Kw Q.K Q.m i :=
    fun x hx b hb i => w_deriv_le Q hY hx hb i
  set K0 : ℝ := d.M ^ Kw Q.K Q.m 0 with hK0
  have w0 : ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) (L + 1), ∀ b ∈ Ioo (-β) β, |w b x| ≤ K0 := by
    intro x hx b hb
    have h := wd x hx b hb 0
    rwa [iteratedDeriv_zero] at h
  set K5 : ℝ := d.M ^ Kw Q.K Q.m 50 with hK5
  have K50 : 0 ≤ K5 := pow_nonneg (by linarith [d.two_le_M]) _
  have wrem : ∀ x ∈ ball (0 : EuclideanSpace ℝ ι) (L + 1), ∀ b ∈ Ioo 0 β,
      |w b x - tv (PowerSeries.map (ev x) W) b| ≤ K5 * b ^ 50 :=
    fun x hx b hb => w_rem Q s (mem_ball_zero_iff.1 hx) hb
  have wmeas : ∀ b ∈ Ioo (-β) β, AEStronglyMeasurable (w b) q.meas := by
    intro b hb
    have c : ContinuousOn (w b) (ball (0 : EuclideanSpace ℝ ι) (L + 1)) :=
      Q.w_smooth.continuousOn.comp (by fun_prop : Continuous fun x => (b, (Y, x))).continuousOn
        fun x hx => ⟨hb, ⟨hY, hx⟩⟩
    have h := c.aestronglyMeasurable (μ := q.meas) measurableSet_ball
    rwa [res] at h
  have pos : ∀ b ∈ Ioo 0 β, b ∈ Ioo (-β) β := fun b hb => ⟨by linarith [hb.1], hb.2⟩
  have wint : ∀ b ∈ Ioo 0 β, Integrable (w b) q.meas := by
    intro b hb
    refine (integrable_const K0).mono' (wmeas b (pos b hb)) ?_
    filter_upwards [inB] with x hx
    exact w0 x hx b (pos b hb)
  have momq : ExpMom q.meas := by
    have h := law_expMom (d := d) (P := q.meas) hY
    rwa [← law] at h
  -- the first term
  have J1 : Jet (fun b => ∫ x, w b x ∂q.meas) (Eser (rawMoment q.meas) (Wf (rawMoment q.meas) (rawMoment ν.meas))) := by
    refine jet_integral (F := fun x => PowerSeries.map (ev x) W) (B := fun _ => K5) (β := β) β0 wint
      (fun n _ => ?_) (fun n _ => ?_) (integrable_const _) (fun b hb => ?_)
    · simp only [PowerSeries.coeff_map]
      exact int_ev momq _
    · simp only [PowerSeries.coeff_map]
      rw [coeff_Eser, ← hWm, Em_eq momq]
    · filter_upwards [inB] with x hx
      exact wrem x hx b hb
  -- the second term
  have φm : ∀ (y : EuclideanSpace ℝ ι) n, ∀ b ∈ Ioo (-β) β, AEStronglyMeasurable
      (fun x => iteratedDeriv n (fun b => Real.exp (b * ⟪x, y⟫ - w b x)) b) q.meas :=
    fun y n b hb => exp_deriv_meas Q hY inB y n hb
  have T' : ∀ y b, SGF.Pot.S (za (P := q.meas) s.Y_mem W b) y
      = ∫ x, Real.exp (b * ⟪x, y⟫ - tv (PowerSeries.map (ev x) W) b) ∂q.meas := by
    intro y b
    rw [S_eq]
    refine integral_congr_ae ?_
    filter_upwards [coe_vL (P := q.meas) s.Y_mem W b, Yc] with x h1 h2
    change Real.exp (b * ⟪Y x, y⟫ - vL (P := q.meas) s.Y_mem W b x) = _
    rw [h1, h2]
  have J2 : Jet (fun b => ∫ y, Real.log (∫ x, Real.exp (b * ⟪x, y⟫ - w b x) ∂q.meas) ∂ν.meas)
      (Eser (rawMoment ν.meas) (logS (Sf (rawMoment q.meas) (rawMoment ν.meas)))) := by
    refine jet_integral_log (μ := q.meas) (ν := ν.meas) (β := β) (R := L + 1) (w := w) (W := W)
      (G := Sf (rawMoment q.meas) (rawMoment ν.meas)) (N := fun i => d.M ^ Kw Q.K Q.m i) (K5 := K5)
      (by linarith) inB β0 wsm (fun i => pow_nonneg (by linarith [d.two_le_M]) _) wd K50 wrem wmeas φm
      (cc_Sf m1 m2) (fun y => ?_) s.mom
    have j := jet_S s y
    rw [S0] at j
    exact j.congr (Eventually.of_forall fun b => T' y b)
  -- the two terms make the value
  have J := J1.add J2
  refine J.congr ?_
  filter_upwards [Ioo_mem_nhdsGT β0] with b hb
  have eb : (ε b).1 = b⁻¹ := hε b hb.1
  have lp : ∀ᵐ x ∂q.meas, logPartition (ε b) q ν x = w b x := by
    filter_upwards [inB] with x hx
    exact logPartition_eq_w s (ε b) hb.1 hb.2 eb q ν law rfl (mem_ball_zero_iff.1 hx)
  have v := inv_mul_payoff_eq_integral_logPartition (ε b) q ν (Or.inl ⟨a, ha, hi⟩)
  rw [eb, inv_inv] at v
  have t1 : ∫ x, logPartition (ε b) q ν x ∂q.meas = ∫ x, w b x ∂q.meas := integral_congr_ae lp
  have t2 : ∫ y, Real.log (∫ x, Real.exp (b * ⟪x, y⟫ - logPartition (ε b) q ν x) ∂q.meas) ∂ν.meas
      = ∫ y, Real.log (∫ x, Real.exp (b * ⟪x, y⟫ - w b x) ∂q.meas) ∂ν.meas :=
    integral_congr_ae (Eventually.of_forall fun y =>
      congrArg Real.log (integral_congr_ae (lp.mono fun x hx => by simp only [hx])))
  rw [t1, t2] at v
  exact v.symm

/-- **l. 15718–15720**: `E_n` is the coefficient of `b^n` in `A_b(q,q)/2 - A_b(q,p)`, as an expansion at `b = 0` -/
theorem energy_coefficient {ι : Type} [Fintype ι] (q p : PTwo (EuclideanSpace ℝ ι))
    (hq : ∃ R, ∀ᵐ x ∂q.meas, ‖x‖ ≤ R) (hp : HasGaussianMoment p.meas) (ε : ℝ → Coeff)
    (hε : ∀ b > 0, (ε b).1 = b⁻¹) :
    (fun b : ℝ => b * payoff (ε b) q q / 2 - b * payoff (ε b) q p -
      ∑ n ∈ Finset.Icc 1 49, b ^ n * MvPolynomial.eval (momentPoint q.meas p.meas) (Mom.EnU ι n))
      =O[𝓝[>] 0] fun b => b ^ 50 := by
  classical
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  have : IsProbabilityMeasure p.meas := (p : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  have gq : HasGaussianMoment q.meas := by
    obtain ⟨R, hR⟩ := hq
    refine ⟨1, one_pos, (integrable_const (Real.exp (R ^ 2))).mono' (by fun_prop) ?_⟩
    filter_upwards [hR] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact Real.exp_le_exp.2 (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have J1 := jet_value q q hq gq ε hε
  have J2 := jet_value q p hq hp ε hε
  have J := (J1.mul (jet_C (1 / 2))).sub J2
  have mq : rawMoment q.meas (0 : ι →₀ ℕ) = 1 := Mom.rawMoment_zero q.meas
  have mp : rawMoment p.meas (0 : ι →₀ ℕ) = 1 := Mom.rawMoment_zero p.meas
  set F : PowerSeries ℝ := Aval (rawMoment q.meas) (rawMoment q.meas) * PowerSeries.C (1 / 2)
    - Aval (rawMoment q.meas) (rawMoment p.meas) with hF
  have F0 : PowerSeries.coeff 0 F = 0 := by
    rw [hF, map_sub, PowerSeries.coeff_mul_C, coeff_zero_Aval mq mq, coeff_zero_Aval mq mp, zero_mul, sub_zero]
  have Fn : ∀ n, MvPolynomial.eval (momentPoint q.meas p.meas) (Mom.EnU ι n) = PowerSeries.coeff n F := by
    intro n
    have key : ∀ m' : (ι →₀ ℕ) → MvPolynomial (MomentVar ι) ℝ, m' 0 = 1 →
        Mom.phi q.meas p.meas (PowerSeries.coeff n (Aval (Mom.mU ι) m'))
          = PowerSeries.coeff n (Aval (rawMoment q.meas) (Mom.phi q.meas p.meas ∘ m')) := by
      intro m' h'
      rw [← PowerSeries.coeff_map, map_Aval _ Mom.mU_zero h', Mom.phi_mU]
    have h : Mom.phi q.meas p.meas (Mom.En ι n) = PowerSeries.coeff n F := by
      rw [Mom.En, map_sub, map_mul, key _ Mom.mU_zero, key _ Mom.mU'_zero, Mom.phi_mU, Mom.phi_mU', hF,
        map_sub, PowerSeries.coeff_mul_C]
      congr 2
      exact MvPolynomial.eval_C _
    unfold Mom.EnU
    exact h
  have sum : ∀ b : ℝ, tv F b = ∑ n ∈ Finset.Icc 1 49,
      b ^ n * MvPolynomial.eval (momentPoint q.meas p.meas) (Mom.EnU ι n) := by
    intro b
    have e : Finset.range 50 = insert 0 (Finset.Icc 1 49) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [tv_eq_sum, e, Finset.sum_insert (by simp), F0, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun n _ => by rw [Fn, mul_comm]
  refine J.congr_left fun b => ?_
  rw [sum]
  ring

end SGF
