module
public import Mathlib
public import SinkhornGradientFlow.Independent.ExpansionIdent

/-!
# The Taylor coefficients of the potential are the formal coefficients
-/

@[expose] public section
open Set Metric Filter Topology MeasureTheory Asymptotics
open Finset (range sum_congr mem_range)
open scoped ContDiff Nat RealInnerProductSpace
noncomputable section
set_option maxSynthPendingDepth 3
namespace SGF.Ident
open SGF.Fml SGF.Jet SGF.Pot SGF.Bnd

variable {ι : Type} [Fintype ι]

lemma map_invS {R R' : Type*} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R']
    (g0 : R →+* R') {F : PowerSeries R} (hF : PowerSeries.constantCoeff F = 1) :
    PowerSeries.map g0 (invS F) = invS (PowerSeries.map g0 F) := by
  have c : PowerSeries.constantCoeff (-logS F) = 0 := by
    rw [map_neg, constantCoeff_logS hF, neg_zero]
  rw [invS, invS, map_expS g0 c, map_neg, map_logS g0 hF]

lemma logS_one {R : Type*} [CommRing R] [Algebra ℚ R] : logS (1 : PowerSeries R) = 0 := by
  have h := logS_expS (R := R) (f := 0) (map_zero _)
  rwa [expS_zero] at h

lemma cc_map {R R' : Type*} [CommRing R] [CommRing R'] (g0 : R →+* R') {F : PowerSeries R}
    {c : R} (h : PowerSeries.constantCoeff F = c) :
    PowerSeries.constantCoeff (PowerSeries.map g0 F) = g0 c := by
  rw [← h, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- jets can be integrated against an integrable bound -/
lemma jet_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℝ → α → ℝ}
    {F : α → PowerSeries ℝ} {G : PowerSeries ℝ} {B : α → ℝ} {β : ℝ} (hβ : 0 < β)
    (hf : ∀ b ∈ Ioo 0 β, Integrable (f b) μ)
    (hF : ∀ n < 50, Integrable (fun a => PowerSeries.coeff n (F a)) μ)
    (hG : ∀ n < 50, PowerSeries.coeff n G = ∫ a, PowerSeries.coeff n (F a) ∂μ)
    (hB : Integrable B μ)
    (h : ∀ b ∈ Ioo 0 β, ∀ᵐ a ∂μ, |f b a - tv (F a) b| ≤ B a * b ^ 50) :
    Jet (fun b => ∫ a, f b a ∂μ) G := by
  refine IsBigO.of_bound (∫ a, B a ∂μ) ?_
  filter_upwards [Ioo_mem_nhdsGT hβ] with b hb
  have i2 : Integrable (fun a => tv (F a) b) μ := by
    simp only [tv_eq_sum]
    exact integrable_finsetSum _ fun n hn => (hF n (mem_range.1 hn)).mul_const _
  have e : tv G b = ∫ a, tv (F a) b ∂μ := by
    simp only [tv_eq_sum]
    rw [integral_finsetSum _ fun n hn => (hF n (mem_range.1 hn)).mul_const _]
    refine sum_congr rfl fun n hn => ?_
    rw [integral_mul_const, hG n (mem_range.1 hn)]
  rw [e, ← integral_sub (hf b hb) i2, Real.norm_eq_abs (b ^ 50),
    abs_of_nonneg (pow_nonneg hb.1.le _), ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hB.mul_const _) (h b hb)

lemma ev_smooth (p : MvPolynomial ι ℝ) : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ ι => ev z p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : (fun z : EuclideanSpace ℝ ι => ev z (MvPolynomial.C a)) = fun _ => a := by
      funext z; simp [ev]
    rw [e]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have e : (fun z : EuclideanSpace ℝ ι => ev z (p * MvPolynomial.X i))
        = fun z => ev z p * z i := by
      funext z; simp [ev]
    rw [e]
    exact hp.mul (contDiff_piLp_apply 2)

/-- the variables of the one point integrand -/
lemma tv_smooth (W : PowerSeries (MvPolynomial ι ℝ)) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ ι => tv (PowerSeries.map (ev p.2) W) p.1 := by
  have e : (fun p : ℝ × EuclideanSpace ℝ ι => tv (PowerSeries.map (ev p.2) W) p.1)
      = fun p => ∑ n ∈ range 50, ev p.2 (PowerSeries.coeff n W) * p.1 ^ n := by
    funext p
    rw [tv_eq_sum]
    exact sum_congr rfl fun n _ => by rw [PowerSeries.coeff_map]
  rw [e]
  exact ContDiff.sum fun n _ => ((ev_smooth _).comp contDiff_snd).mul (contDiff_fst.pow n)

/-- the integrand of `S` at one point of the first marginal -/
def s1 (W : PowerSeries (MvPolynomial ι ℝ)) (y : EuclideanSpace ℝ ι) (b : ℝ)
    (z : EuclideanSpace ℝ ι) : ℝ := Real.exp (b * ⟪z, y⟫ - tv (PowerSeries.map (ev z) W) b)

/-- its expansion -/
def F1 (W : PowerSeries (MvPolynomial ι ℝ)) (y z : EuclideanSpace ℝ ι) : PowerSeries ℝ :=
  expS (PowerSeries.C ⟪z, y⟫ * PowerSeries.X) * PowerSeries.map (ev z) (expS (-W))

variable {W : PowerSeries (MvPolynomial ι ℝ)}

lemma jet_lin (c : ℝ) : Jet (fun b => b * c) (PowerSeries.C c * PowerSeries.X) := by
  have h := jet_X.mul (jet_C c)
  rwa [mul_comm] at h

lemma cc_lin (c : ℝ) :
    PowerSeries.constantCoeff (PowerSeries.C c * PowerSeries.X : PowerSeries ℝ) = 0 := by
  rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]

lemma jet_s1 (hW : PowerSeries.constantCoeff W = 0) (y z : EuclideanSpace ℝ ι) :
    Jet (fun b => s1 W y b z) (F1 W y z) := by
  have c0 : PowerSeries.constantCoeff (PowerSeries.map (ev z) W) = 0 := by
    rw [cc_map _ hW, map_zero]
  have jW : Jet (fun b => tv (PowerSeries.map (ev z) W) b) (PowerSeries.map (ev z) W) :=
    (isBigO_zero _ _).congr_left fun b => (sub_self _).symm
  have h1 := (jet_lin ⟪z, y⟫).exp (cc_lin _)
  have h2 := jW.neg.exp (by rw [map_neg, c0, neg_zero])
  have e : PowerSeries.map (ev z) (expS (-W)) = expS (-PowerSeries.map (ev z) W) := by
    rw [map_expS _ (by rw [map_neg, hW, neg_zero]), map_neg]
  rw [F1, e]
  refine (h1.mul h2).congr (Eventually.of_forall fun b => ?_)
  change Real.exp (b * ⟪z, y⟫) * Real.exp (-tv (PowerSeries.map (ev z) W) b) = s1 W y b z
  rw [s1, ← Real.exp_add, sub_eq_add_neg]

/-- the remainder of the integrand is uniform on bounded sets -/
lemma s1_bound (hW : PowerSeries.constantCoeff W = 0) (y : EuclideanSpace ℝ ι) (R : ℝ) :
    ∃ B, ∀ b ∈ Ioo (0 : ℝ) 1, ∀ z : EuclideanSpace ℝ ι, ‖z‖ ≤ R →
      |s1 W y b z - tv (F1 W y z) b| ≤ B * b ^ 50 := by
  have : ProperSpace (EuclideanSpace ℝ ι) := FiniteDimensional.proper ℝ _
  set w : ℝ × EuclideanSpace ℝ ι → ℝ := fun p => s1 W y p.1 p.2 with hw
  have cw : ContDiff ℝ ∞ w := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ ι => p.1 * ⟪p.2, y⟫ :=
      contDiff_fst.mul (contDiff_snd.inner ℝ contDiff_const)
    exact (h1.sub (tv_smooth W)).exp
  have o : IsOpen (univ : Set (EuclideanSpace ℝ ι)) := isOpen_univ
  have cdb := db_contDiffOn (β := 2) o (w := w) cw.contDiffOn 50
  have sub : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : EuclideanSpace ℝ ι) R ⊆ Ioo (-2) 2 ×ˢ univ :=
    fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    (cdb.continuousOn.mono sub)
  refine ⟨B, fun b hb z hz => ?_⟩
  have cf : ContDiffOn ℝ ∞ (fun b => s1 W y b z) (Ioo (-2) 2) :=
    (cw.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
  refine (jet_s1 hW y z).bound cf hb.1.le (by linarith [hb.2]) fun σ hσ => ?_
  have m : σ ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hσ.1], by linarith [hσ.2, hb.2]⟩
  have e := iteratedDeriv_db (β := 2) o (w := w) cw.contDiffOn (mem_univ z) 50 σ m
  have e' : iteratedDeriv 50 (fun b => s1 W y b z) σ = db 50 w (σ, z) := e
  rw [e']
  exact hB _ ⟨⟨hσ.1, hσ.2.trans hb.2.le⟩, mem_closedBall_zero_iff.2 hz⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : Data P (EuclideanSpace ℝ ι)} {Q : Kern d} {Y : Lp (EuclideanSpace ℝ ι) ⊤ P}
  {ν : Measure (EuclideanSpace ℝ ι)}

/-- the formal potential for the moments of the law of `Y` and of `ν` -/
def Wform (P : Measure Ω) (Y : Lp (EuclideanSpace ℝ ι) ⊤ P) (ν : Measure (EuclideanSpace ℝ ι)) :
    PowerSeries (MvPolynomial ι ℝ) := Wf (rawMoment (P.map Y)) (rawMoment ν)

lemma m0 (Y : Lp (EuclideanSpace ℝ ι) ⊤ P) : rawMoment (P.map Y) (0 : ι →₀ ℕ) = 1 := by
  have := law_prob (P := P) Y
  exact rawMoment_zero'

lemma m0' (s : Setting Q Y ν) : rawMoment ν (0 : ι →₀ ℕ) = 1 := by
  have := s.prob
  exact rawMoment_zero'

lemma cc_W (s : Setting Q Y ν) : PowerSeries.constantCoeff (Wform P Y ν) = 0 :=
  cc_Wf (m0 Y) (m0' s)

/-- the expansion of `S` -/
lemma jet_S (s : Setting Q Y ν) (y : EuclideanSpace ℝ ι) :
    Jet (fun b => S (za (P := P) s.Y_mem (Wform P Y ν) b) y)
      (PowerSeries.map (ev y) (Sf (rawMoment (P.map Y)) (rawMoment ν))) := by
  set h := s.Y_mem
  set W := Wform P Y ν with hWd
  have hW : PowerSeries.constantCoeff W = 0 := cc_W s
  have := law_prob (P := P) Y
  have m := (Lp.aestronglyMeasurable Y).aemeasurable
  have mom := law_expMom (P := P) h
  obtain ⟨B, hB⟩ := s1_bound hW y (d.L + 1)
  have e : (fun b => S (za (P := P) h W b) y) = fun b => ∫ w, s1 W y b (Y w) ∂P := by
    funext b
    rw [S_eq]
    refine integral_congr_ae ?_
    filter_upwards [coe_vL h W b] with w hw
    change Real.exp (b * ⟪Y w, y⟫ - vL h W b w) = _
    rw [hw, s1]
  rw [e]
  have key : ∀ n : ℕ, Integrable (fun z => PowerSeries.coeff n (F1 W y z)) (P.map Y) ∧
      ev y (PowerSeries.coeff n (Sf (rawMoment (P.map Y)) (rawMoment ν)))
        = ∫ z, PowerSeries.coeff n (F1 W y z) ∂(P.map Y) := fun n =>
    ev_Kop mom (expS (-W)) y n
  have comp : ∀ n : ℕ, Integrable (fun w => PowerSeries.coeff n (F1 W y (Y w))) P := fun n =>
    (integrable_map_measure (key n).1.aestronglyMeasurable m).1 (key n).1
  refine jet_integral (F := fun w => F1 W y (Y w)) (B := fun _ => B) (β := 1) one_pos
    (fun b _ => ?_) (fun n _ => comp n) (fun n _ => ?_) (integrable_const _) (fun b hb => ?_)
  · refine (integrable_S (za (P := P) h W b) y).congr ?_
    filter_upwards [coe_vL h W b] with w hw
    change Real.exp (b * ⟪Y w, y⟫ - vL h W b w) = _
    rw [hw, s1]
  · rw [PowerSeries.coeff_map, (key n).2, integral_map m (key n).1.aestronglyMeasurable]
  · filter_upwards [ae_le_norm Y] with w hw
    exact hB b hb _ (hw.trans (norm_Y h).le)

/-- the expansion of the integrand of `U` -/
def HF (P : Measure Ω) (Y : Lp (EuclideanSpace ℝ ι) ⊤ P) (ν : Measure (EuclideanSpace ℝ ι))
    (x y : EuclideanSpace ℝ ι) : PowerSeries ℝ :=
  expS (PowerSeries.C ⟪y, x⟫ * PowerSeries.X)
    * PowerSeries.map (ev y) (invS (Sf (rawMoment (P.map Y)) (rawMoment ν)))

lemma cc_S' (s : Setting Q Y ν) :
    PowerSeries.constantCoeff (Sf (rawMoment (P.map Y)) (rawMoment ν)) = 1 :=
  cc_Sf (m0 Y) (m0' s)

lemma jet_h (s : Setting Q Y ν) (x y : EuclideanSpace ℝ ι) :
    Jet (fun b => Gf (((za (P := P) s.Y_mem (Wform P Y ν) b, x), y) : Wv P (EuclideanSpace ℝ ι)))
      (HF P Y ν x y) := by
  have cS := cc_S' s
  have j1 := (jet_lin ⟪x, y⟫).exp (cc_lin _)
  have j2 := (jet_S s y).inv (by rw [cc_map _ cS, map_one])
    (Eventually.of_forall fun b => S_pos _ _)
  rw [HF, map_invS _ cS, real_inner_comm x y]
  exact j1.mul j2

/-- the expansion of `U` -/
lemma jet_U (s : Setting Q Y ν) {x : EuclideanSpace ℝ ι} (hx : ‖x‖ < d.L + 1) :
    Jet (fun b => Q.U (za (P := P) s.Y_mem (Wform P Y ν) b, x))
      (PowerSeries.map (ev x) (Uf (rawMoment (P.map Y)) (rawMoment ν))) := by
  set h := s.Y_mem
  set W := Wform P Y ν with hWd
  have hW : PowerSeries.constantCoeff W = 0 := cc_W s
  have := s.prob
  obtain ⟨β, β0, β1, hv⟩ := exists_beta Q h hW
  set β' := β / 2 with hβ'
  have β'0 : 0 < β' := by positivity
  have β'lt : β' < β := by rw [hβ']; linarith
  obtain ⟨D, D1, hD⟩ := za_bound h W β' x (0 : EuclideanSpace ℝ ι)
  have L1 := d.one_le
  set K := Ks KG 50 with hK
  set C : EuclideanSpace ℝ ι → ℝ := fun y => (50 ! : ℝ) * (d.L + 3) ^ K * D ^ 50
    * Real.exp ‖y‖ ^ K with hC
  have dom : ∀ b ∈ Ioo (-β) β, (za (P := P) h W b, x) ∈ d.dom := fun b hb =>
    za_dom β1 hv hb hx
  have csm : ∀ y : EuclideanSpace ℝ ι,
      ContDiff ℝ ∞ fun b => Gf (((za (P := P) h W b, x), y) : Wv P (EuclideanSpace ℝ ι)) := fun y =>
    Gf_smooth.comp (((za_smooth h W).prodMk contDiff_const).prodMk contDiff_const)
  have bound : ∀ b ∈ Ioo 0 β', ∀ y : EuclideanSpace ℝ ι,
      |Gf (((za (P := P) h W b, x), y) : Wv P (EuclideanSpace ℝ ι)) - tv (HF P Y ν x y) b|
        ≤ C y * b ^ 50 := by
    intro b hb y
    refine (jet_h s x y).bound (β := β) (csm y).contDiffOn hb.1.le (hb.2.trans β'lt)
      fun σ hσ => ?_
    have σm : σ ∈ Ioo (-β) β :=
      ⟨by linarith [hσ.1], lt_of_le_of_lt hσ.2 (hb.2.trans β'lt)⟩
    have σm' : σ ∈ Icc (-β') β' := ⟨by linarith [hσ.1], hσ.2.trans hb.2.le⟩
    have adm := d.adm_cross (dom σ σm) y
    have M1 : 1 ≤ (d.L + 3) * Real.exp ‖y‖ := by linarith [adm.two]
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have cf : ContDiff ℝ ∞
        fun b => (((za (P := P) h W b, x), y) : Wv P (EuclideanSpace ℝ ι)) :=
      ((za_smooth h W).prodMk contDiff_const).prodMk contDiff_const
    have := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := Gf)
      (f := fun b => (((za (P := P) h W b, x), y) : Wv P (EuclideanSpace ℝ ι)))
      (n := 50) (N := ∞) Gf_smooth cf (WithTop.coe_le_coe.2 le_top) σ
      (C := ((d.L + 3) * Real.exp ‖y‖) ^ K) (D := D)
      (fun i hi => (Gf_Bd adm i).trans (pow_le_pow_right₀ M1 (le_Ks KG hi)))
      (fun i i1 i50 => hD σ σm' i i1 i50 x y)
    refine this.trans_eq ?_
    simp only [hC, mul_pow]
    ring
  have iC : Integrable C ν := (s.mom K).const_mul _
  have key : ∀ n : ℕ, Integrable (fun y => PowerSeries.coeff n (HF P Y ν x y)) ν ∧
      ev x (PowerSeries.coeff n (Uf (rawMoment (P.map Y)) (rawMoment ν)))
        = ∫ y, PowerSeries.coeff n (HF P Y ν x y) ∂ν := fun n =>
    ev_Kop s.mom (invS (Sf (rawMoment (P.map Y)) (rawMoment ν))) x n
  have iG : ∀ b ∈ Ioo 0 β',
      Integrable (fun y => Gf (((za (P := P) h W b, x), y) : Wv P (EuclideanSpace ℝ ι))) ν := by
    intro b hb
    have bm : b ∈ Ioo (-β) β := ⟨by linarith [hb.1], hb.2.trans β'lt⟩
    refine ((s.mom (KG 0)).const_mul ((d.L + 3) ^ KG 0)).mono'
      ((Gf_smooth (P := P) (V := EuclideanSpace ℝ ι)).continuous.comp
        (by fun_prop : Continuous fun y : EuclideanSpace ℝ ι =>
          (((za (P := P) h W b, x), y) : Wv P (EuclideanSpace ℝ ι)))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have h0 := Gf_Bd (d.adm_cross (dom b bm) y) 0
    rwa [norm_iteratedFDeriv_zero, mul_pow] at h0
  have j := jet_integral (F := fun y => HF P Y ν x y) (B := C) (β := β') (μ := ν)
    (f := fun b y => Gf (((za (P := P) h W b, x), y) : Wv P (EuclideanSpace ℝ ι)))
    (G := PowerSeries.map (ev x) (Uf (rawMoment (P.map Y)) (rawMoment ν))) β'0 iG
    (fun n _ => (key n).1) (fun n _ => by rw [PowerSeries.coeff_map, (key n).2]) iC
    (fun b hb => Eventually.of_forall fun y => bound b hb y)
  refine j.congr ?_
  filter_upwards [Ioo_mem_nhdsGT β'0] with b hb
  have bm : b ∈ Ioo (-β) β := ⟨by linarith [hb.1], hb.2.trans β'lt⟩
  exact (s.hU _ (dom b bm) rfl).symm

/-- the expansion of `W` along the truncated potential -/
lemma jet_W (s : Setting Q Y ν) {x : EuclideanSpace ℝ ι} (hx : ‖x‖ < d.L + 1) :
    Jet (fun b => Q.W (za (P := P) s.Y_mem (Wform P Y ν) b, x))
      (PowerSeries.map (ev x) (Wform P Y ν)) := by
  set h := s.Y_mem
  set m := rawMoment (P.map Y) with hm
  set m' := rawMoment ν with hm'
  have c1 : m 0 = 1 := m0 Y
  have c2 : m' 0 = 1 := m0' s
  have cU := cc_Uf (ι := ι) c1 c2
  have x0 : ‖(0 : EuclideanSpace ℝ ι)‖ < d.L + 1 := by
    rw [norm_zero]; linarith [d.one_le]
  have jx := (jet_U s hx).log (by rw [cc_map _ cU, map_one])
  have j0 := (jet_U s x0).log (by rw [cc_map _ cU, map_one])
  have j := jx.sub j0
  have e0 : PowerSeries.map (ev (0 : EuclideanSpace ℝ ι)) (Uf m m') = 1 := by
    have z : ev (0 : EuclideanSpace ℝ ι)
        = (MvPolynomial.constantCoeff : MvPolynomial ι ℝ →+* ℝ) := by
      unfold ev
      exact MvPolynomial.eval_zero'
    have a := (Wf_log (ι := ι) c1 c2).1
    unfold atZero at a
    have b := congrArg
      (PowerSeries.map (MvPolynomial.constantCoeff : MvPolynomial ι ℝ →+* ℝ)) a
    rw [map_constantCoeff_cst, map_one] at b
    rw [z]
    exact b
  have e : logS (PowerSeries.map (ev x) (Uf m m'))
      - logS (PowerSeries.map (ev (0 : EuclideanSpace ℝ ι)) (Uf m m'))
      = PowerSeries.map (ev x) (Wform P Y ν) := by
    rw [e0, logS_one, sub_zero, ← map_logS _ cU, ← (Wf_log (ι := ι) c1 c2).2]
    rfl
  rw [e] at j
  exact j

end SGF.Ident
