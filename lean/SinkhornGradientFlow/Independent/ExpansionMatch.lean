module
public import Mathlib
public import SinkhornGradientFlow.Independent.ExpansionCoeff

/-!
# The Taylor coefficients of the fixed point are the formal coefficients
-/

public section
open Set Metric Filter Topology MeasureTheory Asymptotics
open scoped ContDiff Nat RealInnerProductSpace
noncomputable section
set_option maxSynthPendingDepth 3
namespace SGF.Ident
open SGF.Fml SGF.Jet SGF.Pot SGF.Bnd

variable {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {d : Data P (EuclideanSpace ℝ ι)} {Q : Kern d}
  {Y : Lp (EuclideanSpace ℝ ι) ⊤ P} {ν : Measure (EuclideanSpace ℝ ι)}

/-- the expansion of `W` along the truncated potential, uniformly in the second variable -/
lemma W_uniform (s : Setting Q Y ν) {r : ℝ} (hr : r < d.L + 1) :
    ∃ β B : ℝ, 0 < β ∧ β ≤ Q.beta1 ∧
      (∀ b ∈ Ioo (-β) β, ‖vL (P := P) s.Y_mem (Wform P Y ν) b‖ < 1) ∧
      ∀ b ∈ Ioo 0 β, ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ r →
        |Q.W (za (P := P) s.Y_mem (Wform P Y ν) b, x)
          - tv (PowerSeries.map (ev x) (Wform P Y ν)) b| ≤ B * b ^ 50 := by
  set h := s.Y_mem
  set W := Wform P Y ν with hWd
  have hW : PowerSeries.constantCoeff W = 0 := cc_W s
  obtain ⟨β, β0, β1, hv⟩ := exists_beta Q h hW
  set β' := β / 2 with hβ'
  have β'0 : 0 < β' := by positivity
  have β'lt : β' < β := by rw [hβ']; linarith
  obtain ⟨D, D1, hD⟩ := za_bound h W β' (0 : EuclideanSpace ℝ ι) (0 : EuclideanSpace ℝ ι)
  have M1 : 1 ≤ d.M := by linarith [d.two_le_M]
  refine ⟨β', (50 ! : ℝ) * d.M ^ Ks (KW Q.K Q.m) 50 * D ^ 50, β'0, β'lt.le.trans β1,
    fun b hb => hv b ⟨by linarith [hb.1], hb.2.trans β'lt⟩, fun b hb x hx => ?_⟩
  have hx' : ‖x‖ < d.L + 1 := hx.trans_lt hr
  have dom : ∀ b ∈ Ioo (-β) β, (za (P := P) h W b, x) ∈ d.dom := fun b hb =>
    za_dom β1 hv hb hx'
  set path : ℝ → Z P (EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι := fun b => (za (P := P) h W b, x)
    with hpath
  have cp : ContDiff ℝ ∞ path := (za_smooth h W).prodMk contDiff_const
  have cf : ContDiffOn ℝ ∞ (fun b => Q.W (path b)) (Ioo (-β) β) :=
    Q.W_smooth.comp cp.contDiffOn dom
  refine (jet_W s hx').bound (β := β) cf hb.1.le (hb.2.trans β'lt) fun σ hσ => ?_
  have σm : σ ∈ Ioo (-β) β :=
    ⟨by linarith [hσ.1], lt_of_le_of_lt hσ.2 (hb.2.trans β'lt)⟩
  have σm' : σ ∈ Icc (-β') β' := ⟨by linarith [hσ.1], hσ.2.trans hb.2.le⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have pb : ∀ i, 1 ≤ i → i ≤ 50 → ‖iteratedFDeriv ℝ i path σ‖ ≤ D ^ i := by
    intro i i1 i50
    have e : path = (ContinuousLinearMap.fst ℝ (Z P (EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι)
          (EuclideanSpace ℝ ι))
        ∘ fun b => (((za (P := P) h W b, x), (0 : EuclideanSpace ℝ ι)) :
          Wv P (EuclideanSpace ℝ ι)) := rfl
    have c2 : ContDiff ℝ ∞ fun b => (((za (P := P) h W b, x), (0 : EuclideanSpace ℝ ι)) :
        Wv P (EuclideanSpace ℝ ι)) := cp.prodMk contDiff_const
    rw [e]
    refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ c2.contDiffAt
      (WithTop.coe_le_coe.2 le_top)).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans ?_
    exact hD σ σm' i i1 i50 x 0
  have O : IsOpen (Ioo (-β) β) := isOpen_Ioo
  have := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := Q.W) (f := path) (n := 50) (N := ∞)
    (s := Ioo (-β) β) (t := d.dom) Q.W_smooth cp.contDiffOn (WithTop.coe_le_coe.2 le_top)
    d.isOpen_dom.uniqueDiffOn O.uniqueDiffOn dom σm
    (C := d.M ^ Ks (KW Q.K Q.m) 50) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i d.isOpen_dom (dom σ σm)]
      exact (Q.W_Bd _ (dom σ σm) i).trans (pow_le_pow_right₀ M1 (le_Ks _ hi)))
    (fun i i1 i50 => by
      rw [iteratedFDerivWithin_of_isOpen i O σm]
      exact pb i i1 i50)
  rw [iteratedFDerivWithin_of_isOpen 50 O σm] at this
  exact this

/-- the fixed point has the formal expansion -/
lemma jet_w (s : Setting Q Y ν) {x : EuclideanSpace ℝ ι} (hx : ‖x‖ < d.L + 1) :
    Jet (fun b => Q.w (b, (Y, x))) (PowerSeries.map (ev x) (Wform P Y ν)) := by
  set h := s.Y_mem with hh
  set W := Wform P Y ν with hWd
  have hW : PowerSeries.constantCoeff W = 0 := cc_W s
  obtain ⟨β, B, β0, β1, hv, hB⟩ := W_uniform s (r := max ‖Y‖ ‖x‖)
    (max_lt (norm_Y s.Y_mem) hx)
  have pS : ∀ b ∈ Ioo 0 β, ((b, Y) : ℝ × Lp (EuclideanSpace ℝ ι) ⊤ P) ∈ Q.S1 := fun b hb =>
    ⟨⟨by linarith [hb.1, Q.beta1_pos], hb.2.trans_le β1⟩, s.Y_mem⟩
  have B0 : ∀ b ∈ Ioo 0 β, 0 ≤ B := fun b hb => by
    have h1 := (abs_nonneg _).trans (hB b hb x (le_max_right _ _))
    exact nonneg_of_mul_nonneg_left h1 (pow_pos hb.1 _)
  have close : ∀ b ∈ Ioo 0 β, ‖Q.v (b, Y) - vL (P := P) h W b‖ ≤ 2 * (B * b ^ 50) := by
    intro b hb
    have bm : b ∈ Ioo (-β) β := ⟨by linarith [hb.1], hb.2⟩
    have hp := pS b hb
    have v1 := hv b bm
    have vs := Q.v_spec hp
    have m1 : Q.v (b, Y) ∈ closedBall (0 : Lp ℝ ⊤ P) 1 := by
      rw [mem_closedBall_zero_iff]; linarith [vs.1]
    have m2 : vL (P := P) h W b ∈ closedBall (0 : Lp ℝ ⊤ P) 1 := by
      rw [mem_closedBall_zero_iff]; exact v1.le
    have T : ‖Q.Tm ((b, Y), vL (P := P) h W b) - vL (P := P) h W b‖ ≤ B * b ^ 50 := by
      have dz : za (P := P) h W b ∈ d.domZ :=
        Q.mem_domZ hp (v1.trans (by norm_num))
      have ae := (comp_pack (d := d) Q.W_smooth Q.W_Bd).2.2 _ dz
      refine norm_le_of_ae (mul_nonneg (B0 b hb) (pow_nonneg hb.1.le _)) ?_
      filter_upwards [Lp.coeFn_sub (Q.Tm ((b, Y), vL (P := P) h W b)) (vL (P := P) h W b), ae,
        coe_vL h W b, ae_le_norm Y] with w h1 h2 h3 h4
      have h2' : Q.Tm ((b, Y), vL (P := P) h W b) w = Q.W (za (P := P) h W b, Y w) := h2
      rw [h1, Pi.sub_apply, h2', h3, Real.norm_eq_abs]
      exact hB b hb (Y w) (h4.trans (le_max_left _ _))
    have L := Q.lip hp m2 m1
    have e : Q.v (b, Y) - vL (P := P) h W b
        = (Q.Tm ((b, Y), Q.v (b, Y)) - Q.Tm ((b, Y), vL (P := P) h W b))
          + (Q.Tm ((b, Y), vL (P := P) h W b) - vL (P := P) h W b) := by
      rw [← vs.2]; abel
    have t := norm_add_le (Q.Tm ((b, Y), Q.v (b, Y)) - Q.Tm ((b, Y), vL (P := P) h W b))
      (Q.Tm ((b, Y), vL (P := P) h W b) - vL (P := P) h W b)
    rw [← e] at t
    linarith
  have M1 : 1 ≤ d.M := by linarith [d.two_le_M]
  set C := d.M ^ KW Q.K Q.m 1 with hC
  have C0 : 0 ≤ C := pow_nonneg (by linarith) _
  have diff : ∀ b ∈ Ioo 0 β,
      |Q.w (b, (Y, x)) - Q.W (za (P := P) h W b, x)| ≤ C * (2 * (B * b ^ 50)) := by
    intro b hb
    have bm : b ∈ Ioo (-β) β := ⟨by linarith [hb.1], hb.2⟩
    have d2 : (za (P := P) h W b, x) ∈ d.dom := za_dom β1 hv bm hx
    have d1 : (Q.zp (b, Y), x) ∈ d.dom := d.mem_dom_of_domZ (Q.zp_mem (pS b hb)) hx
    have lip := d.convex_dom.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Q.W) (C := C)
      (fun u hu => (Q.W_smooth.contDiffAt (d.isOpen_dom.mem_nhds hu)).differentiableAt (by simp))
      (fun u hu => by
        have h1 := Q.W_Bd u hu 1
        rwa [norm_iteratedFDeriv_one] at h1) d2 d1
    have e : (Q.zp (b, Y), x) - (za (P := P) h W b, x)
        = (((0, (0, Q.v (b, Y) - vL (P := P) h W b)), 0) :
          Z P (EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) := by
      refine Prod.ext (Prod.ext (sub_self b) (Prod.ext (sub_self Y) rfl)) (sub_self x)
    have n : ‖(((0, (0, Q.v (b, Y) - vL (P := P) h W b)), 0) :
        Z P (EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι)‖ = ‖Q.v (b, Y) - vL (P := P) h W b‖ := by
      simp [Prod.norm_def]
    rw [e, n, Real.norm_eq_abs] at lip
    exact lip.trans (mul_le_mul_of_nonneg_left (close b hb) C0)
  have j := jet_W s hx
  have j2 : (fun b => Q.w (b, (Y, x)) - Q.W (za (P := P) h W b, x))
      =O[𝓝[>] (0 : ℝ)] fun b => b ^ 50 := by
    refine IsBigO.of_bound (C * (2 * B)) ?_
    filter_upwards [Ioo_mem_nhdsGT β0] with b hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hb.1.le 50)]
    refine (diff b hb).trans_eq ?_
    ring
  refine (j2.add j).congr_left fun b => ?_
  ring

/-- **The Taylor coefficients of the potential.** -/
lemma db_w (s : Setting Q Y ν) {x : EuclideanSpace ℝ ι} (hx : ‖x‖ < d.L + 1) {n : ℕ}
    (hn : n < 50) :
    db n Q.w (0, (Y, x)) = n ! * ev x (PowerSeries.coeff n (Wform P Y ν)) := by
  have O : IsOpen (ball d.X 1 ×ˢ ball (0 : EuclideanSpace ℝ ι) (d.L + 1)) :=
    isOpen_ball.prod isOpen_ball
  have z : (Y, x) ∈ ball d.X 1 ×ˢ ball (0 : EuclideanSpace ℝ ι) (d.L + 1) :=
    ⟨s.Y_mem, mem_ball_zero_iff.2 hx⟩
  have z0 : (0 : ℝ) ∈ Ioo (-Q.beta1) Q.beta1 := ⟨by linarith [Q.beta1_pos], Q.beta1_pos⟩
  have e := iteratedDeriv_db (β := Q.beta1) O (w := Q.w) Q.w_smooth z n 0 z0
  have cf : ContDiffOn ℝ ∞ (fun b => Q.w (b, (Y, x))) (Ioo (-Q.beta1) Q.beta1) :=
    Q.w_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun b hb => ⟨hb, z⟩
  rw [← e, (jet_w s hx).deriv Q.beta1_pos cf hn, PowerSeries.coeff_map]

end SGF.Ident
