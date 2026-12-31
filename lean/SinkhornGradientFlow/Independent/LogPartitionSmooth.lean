module
public import Mathlib
public import SinkhornGradientFlow.Independent.LogPartitionFix

/-!
# The potential `w(b, Y, x)` and the `L²` form of its derivative in `Y`
-/

@[expose] public section
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff Nat RealInnerProductSpace
noncomputable section
set_option maxSynthPendingDepth 3
namespace SGF.Pot
open SGF.Bnd

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {d : Data P V} (Q : Kern d)

/-! ### the parameter `z(b, Y) = (b, Y, v(b, Y))` -/

def Kern.zp (p : ℝ × Lp V ⊤ P) : Z P V := assoc (p, Q.v p)

lemma Kern.zp_mem {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) : Q.zp p ∈ d.domZ :=
  Q.mem_domZ hp (Q.v_mem hp)

lemma Kern.zp_maps : MapsTo Q.zp Q.S1 d.domZ := fun _ h => Q.zp_mem h

lemma Kern.zp_smooth : ContDiffOn ℝ ∞ Q.zp Q.S1 := by
  have h : ContDiffOn ℝ ∞ (fun p => (p, Q.v p)) Q.S1 := contDiffOn_id.prodMk Q.v_smooth
  exact (assoc (P := P) (V := V)).contDiff.comp_contDiffOn h

lemma Kern.norm_p {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) : ‖p‖ ≤ d.M := by
  have h1 : |p.1| < 1 := (Q.abs_b hp).trans_le (Q.beta1_le.trans d.beta_le_one)
  have h2 : ‖p.2‖ < d.L + 1 := by
    have h : dist p.2 d.X < 1 := hp.2
    rw [dist_eq_norm] at h
    have := norm_le_norm_add_norm_sub' p.2 d.X
    linarith [d.norm_X]
  have L1 := d.one_le
  rw [Prod.norm_def, Real.norm_eq_abs]
  unfold Data.M
  exact max_le (by linarith) (by linarith)

def Kz (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun n => 1 + (Kv K m n + 1) + 1

lemma Kern.zp_Bd : ∀ p ∈ Q.S1, Bd (Kz Q.K Q.m) d.M Q.zp p := by
  intro p hp
  have M2 := d.two_le_M
  have M1 : 1 ≤ d.M := by linarith
  set l : ℝ × Lp V ⊤ P →L[ℝ] Z P V := (assoc (P := P) (V := V)).comp
    (ContinuousLinearMap.inl ℝ _ (Lp ℝ ⊤ P)) with hl
  set r : Lp ℝ ⊤ P →L[ℝ] Z P V := (assoc (P := P) (V := V)).comp
    (ContinuousLinearMap.inr ℝ (ℝ × Lp V ⊤ P) _) with hr
  have nl : ‖l‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ norm_assoc (norm_nonneg _) inl_norm)
  have nr : ‖r‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ norm_assoc (norm_nonneg _) inr_norm)
  have e : Q.zp = fun p => l p + r (Q.v p) := by
    funext p
    have s : (p, Q.v p) = ContinuousLinearMap.inl ℝ _ (Lp ℝ ⊤ P) p
        + ContinuousLinearMap.inr ℝ (ℝ × Lp V ⊤ P) _ (Q.v p) := by
      refine Prod.ext ?_ ?_
      · change p = p + 0
        rw [add_zero]
      · change Q.v p = 0 + Q.v p
        rw [zero_add]
    rw [Kern.zp, s, map_add, hl, hr]
    rfl
  rw [e]
  have b1 : Bd (fun _ => 1) d.M (l : ℝ × Lp V ⊤ P → Z P V) p :=
    Bd_clm l M1 (nl.trans M1) (((l.le_opNorm p).trans
      (mul_le_of_le_one_left (norm_nonneg _) nl)).trans (Q.norm_p hp))
  have b2 := Bd_clm_comp r Q.isOpen_S1 hp Q.v_smooth M2 (nr.trans M1) (Q.v_Bd p hp)
  exact Bd_add Q.isOpen_S1 hp l.contDiff.contDiffOn (r.contDiff.comp_contDiffOn Q.v_smooth) M2
    b1 b2

/-! ### the linear equation for the derivative -/

def Kern.ae (z : Z P V) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := Phi P _ (Q.Bn z)

def Kern.re (z : Z P V) : Lp V 2 P →L[ℝ] Lp ℝ 2 P :=
  Phi P _ (Q.Cn z) + Psi P V (Q.Xn z)

lemma Kern.ae_smooth : ContDiffOn ℝ ∞ Q.ae d.domZ :=
  (Phi P (Lp ℝ 2 P)).contDiff.comp_contDiffOn (comp_pack (P := P) Q.BW_smooth Q.BW_Bd).1

lemma Kern.re_smooth : ContDiffOn ℝ ∞ Q.re d.domZ :=
  ((Phi P (Lp V 2 P)).contDiff.comp_contDiffOn (comp_pack (P := P) Q.CW_smooth Q.CW_Bd).1).add
    ((Psi P V).contDiff.comp_contDiffOn (comp_pack (P := P) Q.Wx_smooth Q.Wx_Bd).1)

def Kae (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun n => KB K m n + 1

def Kre (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun n => (KB K m n + 1) + (Kx K m n + 1) + 1

lemma Kern.ae_Bd : ∀ z ∈ d.domZ, Bd (Kae Q.K Q.m) d.M Q.ae z := fun z hz =>
  Bd_clm_comp (Phi P (Lp ℝ 2 P)) d.isOpen_domZ hz (comp_pack (P := P) Q.BW_smooth Q.BW_Bd).1
    d.two_le_M (norm_Phi.trans (by linarith [d.two_le_M]))
    ((comp_pack (P := P) Q.BW_smooth Q.BW_Bd).2.1 z hz)

lemma Kern.re_Bd : ∀ z ∈ d.domZ, Bd (Kre Q.K Q.m) d.M Q.re z := by
  intro z hz
  have M2 := d.two_le_M
  have M1 : 1 ≤ d.M := by linarith
  have b1 := Bd_clm_comp (Phi P (Lp V 2 P)) d.isOpen_domZ hz
    (comp_pack (P := P) Q.CW_smooth Q.CW_Bd).1 M2 (norm_Phi.trans M1)
    ((comp_pack (P := P) Q.CW_smooth Q.CW_Bd).2.1 z hz)
  have b2 := Bd_clm_comp (Psi P V) d.isOpen_domZ hz
    (comp_pack (P := P) Q.Wx_smooth Q.Wx_Bd).1 M2 (norm_Psi.trans M1)
    ((comp_pack (P := P) Q.Wx_smooth Q.Wx_Bd).2.1 z hz)
  exact Bd_add d.isOpen_domZ hz
    ((Phi P (Lp V 2 P)).contDiff.comp_contDiffOn (comp_pack (P := P) Q.CW_smooth Q.CW_Bd).1)
    ((Psi P V).contDiff.comp_contDiffOn (comp_pack (P := P) Q.Wx_smooth Q.Wx_Bd).1) M2 b1 b2

def Kern.a1 (p : ℝ × Lp V ⊤ P) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := Q.ae (Q.zp p)
def Kern.r1 (p : ℝ × Lp V ⊤ P) : Lp V 2 P →L[ℝ] Lp ℝ 2 P := Q.re (Q.zp p)

lemma Kern.a1_smooth : ContDiffOn ℝ ∞ Q.a1 Q.S1 := Q.ae_smooth.comp Q.zp_smooth Q.zp_maps
lemma Kern.r1_smooth : ContDiffOn ℝ ∞ Q.r1 Q.S1 := Q.re_smooth.comp Q.zp_smooth Q.zp_maps

lemma Kern.a1_small {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) : ‖Q.a1 p‖ ≤ 1 / 2 :=
  (norm_Phi_apply _).trans (Q.Bn_small hp (Q.v_mem hp))

def Ka1 (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := Kcomp (Kae K m) (Kz K m)
def Kr1 (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := Kcomp (Kre K m) (Kz K m)

lemma Kern.a1_Bd : ∀ p ∈ Q.S1, Bd (Ka1 Q.K Q.m) d.M Q.a1 p := fun p hp =>
  Bd_comp (g := Q.ae) (f := Q.zp) (t := d.domZ) (s := Q.S1) d.isOpen_domZ Q.isOpen_S1 hp
    Q.ae_smooth Q.zp_smooth Q.zp_maps d.two_le_M (Q.ae_Bd _ (Q.zp_mem hp)) (Q.zp_Bd p hp)

lemma Kern.r1_Bd : ∀ p ∈ Q.S1, Bd (Kr1 Q.K Q.m) d.M Q.r1 p := fun p hp =>
  Bd_comp (g := Q.re) (f := Q.zp) (t := d.domZ) (s := Q.S1) d.isOpen_domZ Q.isOpen_S1 hp
    Q.re_smooth Q.zp_smooth Q.zp_maps d.two_le_M (Q.re_Bd _ (Q.zp_mem hp)) (Q.zp_Bd p hp)

def Kern.q (p : ℝ × Lp V ⊤ P) : Lp V 2 P →L[ℝ] Lp ℝ 2 P := solve Q.a1 Q.r1 p

lemma Kern.q_smooth : ContDiffOn ℝ ∞ Q.q Q.S1 :=
  solve_smooth Q.a1_smooth Q.r1_smooth fun _ hp => Q.a1_small hp

def Kq (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := Klin (Kr1 K m) (Ka1 K m)

lemma Kern.q_Bd : ∀ p ∈ Q.S1, Bd (Kq Q.K Q.m) d.M Q.q p := fun p hp =>
  solve_Bd Q.isOpen_S1 hp Q.a1_smooth Q.r1_smooth (fun _ h => Q.a1_small h) d.two_le_M
    (Q.r1_Bd p hp) (Q.a1_Bd p hp)

/-- the derivative of the fixed point in `Y` -/
lemma Kern.dv {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) (h : Lp V ⊤ P) :
    incl P ℝ (fderiv ℝ Q.v p (0, h)) = Q.q p (incl P V h) := by
  set k := fderiv ℝ Q.v p (0, h) with hk
  have dvp : HasFDerivAt Q.v (fderiv ℝ Q.v p) p :=
    ((Q.v_smooth.contDiffAt (Q.isOpen_S1.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have dT := (Q.hasFDerivAt_Tm (Q.mem_domZ hp (Q.v_mem hp))).comp p
    ((hasFDerivAt_id p).prodMk dvp)
  have ev : Q.v =ᶠ[𝓝 p] Q.Tm ∘ fun p => (p, Q.v p) := by
    filter_upwards [Q.isOpen_S1.mem_nhds hp] with x hx using (Q.v_spec hx).2
  have u := (dvp.congr_of_eventuallyEq ev.symm).unique dT
  have e : k = fderiv ℝ Q.T (Q.zp p) (0, h, k) := by
    have := congrArg (fun A : ℝ × Lp V ⊤ P →L[ℝ] Lp ℝ ⊤ P => A (0, h)) u
    exact this
  rw [Q.dT (Q.zp_mem hp)] at e
  have eq1 : incl P ℝ k = Q.r1 p (incl P V h) + Q.a1 p (incl P ℝ k) := by
    have c := congrArg (incl P ℝ) e
    rw [map_add, map_add] at c
    have x : incl P ℝ ((ContinuousLinearMap.id ℝ (cov V)).holder ⊤ (Q.Xn (Q.zp p)) h)
        = Psi P V (Q.Xn (Q.zp p)) (incl P V h) := by
      refine Lp.ext ?_
      have r3 : (ContinuousLinearMap.id ℝ (cov V)).holder ⊤ (Q.Xn (Q.zp p)) h
          =ᵐ[P] fun w => Q.Xn (Q.zp p) w (h w) :=
        (ContinuousLinearMap.id ℝ (cov V)).coeFn_holder (r := ⊤) (Q.Xn (Q.zp p)) h
      have r2 : Psi P V (Q.Xn (Q.zp p)) (incl P V h)
          =ᵐ[P] fun w => Q.Xn (Q.zp p) w (incl P V h w) :=
        (ContinuousLinearMap.id ℝ (cov V)).coeFn_holder (r := 2) (Q.Xn (Q.zp p)) (incl P V h)
      filter_upwards [coe_incl ((ContinuousLinearMap.id ℝ (cov V)).holder ⊤ (Q.Xn (Q.zp p)) h),
        r3, r2, coe_incl h] with w a b c e
      rw [a, b, c, e]
    rw [x] at c
    refine c.trans ?_
    change Q.a1 p (incl P ℝ k) + Phi P _ (Q.Cn (Q.zp p)) (incl P V h)
      + Psi P V (Q.Xn (Q.zp p)) (incl P V h) = _
    rw [Kern.r1, Kern.re, add_apply]
    abel
  have eq2 : Q.q p (incl P V h) = Q.r1 p (incl P V h) + Q.a1 p (Q.q p (incl P V h)) := by
    have s := solve_eq (a := Q.a1) (r := Q.r1) (x := p) (Q.a1_small hp)
    have c := congrArg (fun A : Lp V 2 P →L[ℝ] Lp ℝ 2 P => A (incl P V h)) s
    exact c
  set D := incl P ℝ k - Q.q p (incl P V h) with hD
  have dd : D = Q.a1 p D := by
    rw [hD, map_sub]
    conv_lhs => rw [eq1, eq2]
    abel
  have small : ‖D‖ ≤ 1 / 2 * ‖D‖ := by
    conv_lhs => rw [dd]
    exact ((Q.a1 p).le_opNorm D).trans
      (mul_le_mul_of_nonneg_right (Q.a1_small hp) (norm_nonneg _))
  have z : ‖D‖ = 0 := by linarith [norm_nonneg D]
  exact sub_eq_zero.1 (norm_eq_zero.1 z)

/-! ### the potential -/

/-- `(b, (Y, x))` -/
abbrev Yx (P : Measure Ω) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ℝ × Lp V ⊤ P × V

def pr (P : Measure Ω) [IsProbabilityMeasure P] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Yx P V →L[ℝ] ℝ × Lp V ⊤ P :=
  (ContinuousLinearMap.fst ℝ ℝ (Lp V ⊤ P × V)).prod
    ((ContinuousLinearMap.fst ℝ (Lp V ⊤ P) V).comp (ContinuousLinearMap.snd ℝ ℝ (Lp V ⊤ P × V)))

lemma norm_pr : ‖pr P V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]
    change max ‖y.1‖ ‖y.2.1‖ ≤ max ‖y.1‖ (max ‖y.2.1‖ ‖y.2.2‖)
    exact max_le_max le_rfl (le_max_left _ _)

def Kern.S : Set (Yx P V) := Ioo (-Q.beta1) Q.beta1 ×ˢ (ball d.X 1 ×ˢ ball (0 : V) (d.L + 1))

lemma Kern.isOpen_S : IsOpen Q.S := isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)

lemma Kern.pr_mem {y : Yx P V} (hy : y ∈ Q.S) : pr P V y ∈ Q.S1 := ⟨hy.1, hy.2.1⟩

lemma Kern.pr_maps : MapsTo (pr P V) Q.S Q.S1 := fun _ h => Q.pr_mem h

def Kern.zm (y : Yx P V) : Z P V × V := (Q.zp (pr P V y), y.2.2)

lemma Kern.zm_mem {y : Yx P V} (hy : y ∈ Q.S) : Q.zm y ∈ d.dom :=
  d.mem_dom_of_domZ (Q.zp_mem (Q.pr_mem hy)) (mem_ball_zero_iff.1 hy.2.2)

lemma Kern.zm_maps : MapsTo Q.zm Q.S d.dom := fun _ h => Q.zm_mem h

lemma Kern.zm_smooth : ContDiffOn ℝ ∞ Q.zm Q.S :=
  (Q.zp_smooth.comp (pr P V).contDiff.contDiffOn Q.pr_maps).prodMk
    (contDiff_snd.comp contDiff_snd).contDiffOn

def Kzm (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun n => (Kz K m n + 1) + 1 + 1

lemma Kern.zm_Bd : ∀ y ∈ Q.S, Bd (Kzm Q.K Q.m) d.M Q.zm y := by
  intro y hy
  have M2 := d.two_le_M
  have M1 : 1 ≤ d.M := by linarith
  set i1 : Z P V →L[ℝ] Z P V × V := ContinuousLinearMap.inl ℝ (Z P V) V with hi1
  set x1 : Yx P V →L[ℝ] Z P V × V := (ContinuousLinearMap.inr ℝ (Z P V) V).comp
    ((ContinuousLinearMap.snd ℝ (Lp V ⊤ P) V).comp
      (ContinuousLinearMap.snd ℝ ℝ (Lp V ⊤ P × V))) with hx1
  have e : Q.zm = fun y => i1 (Q.zp (pr P V y)) + x1 y := by
    funext y
    refine Prod.ext ?_ ?_
    · change Q.zp (pr P V y) = Q.zp (pr P V y) + 0
      rw [add_zero]
    · change y.2.2 = 0 + y.2.2
      rw [zero_add]
  rw [e]
  have c1 : ContDiffOn ℝ ∞ (fun y => Q.zp (pr P V y)) Q.S :=
    Q.zp_smooth.comp (pr P V).contDiff.contDiffOn Q.pr_maps
  have b0 : Bd (Kz Q.K Q.m) d.M (fun y => Q.zp (pr P V y)) y := by
    intro n
    have h := norm_iFD_affine (pr P V) norm_pr 0 (f := Q.zp) (s := Q.S1) Q.isOpen_S1 Q.zp_smooth
      (a := y) (by rw [add_zero]; exact Q.pr_mem hy) n
    simp only [add_zero] at h
    exact h.trans (Q.zp_Bd _ (Q.pr_mem hy) n)
  have b1 := Bd_clm_comp i1 Q.isOpen_S hy c1 M2 (inl_norm.trans M1) b0
  have nx : ∀ w : Yx P V, ‖x1 w‖ ≤ ‖w‖ := by
    intro w
    change max ‖(0 : Z P V)‖ ‖w.2.2‖ ≤ ‖w‖
    rw [norm_zero]
    exact max_le (norm_nonneg _) ((norm_snd_le w.2).trans (norm_snd_le w))
  have yx : ‖x1 y‖ ≤ d.M := by
    change max ‖(0 : Z P V)‖ ‖y.2.2‖ ≤ d.M
    rw [norm_zero]
    have h : ‖y.2.2‖ < d.L + 1 := mem_ball_zero_iff.1 hy.2.2
    have L1 := d.one_le
    unfold Data.M
    exact max_le (by linarith) (by linarith)
  have b2 : Bd (fun _ => 1) d.M (x1 : Yx P V → Z P V × V) y :=
    Bd_clm x1 M1 ((norm_le_one_of _ nx).trans M1) yx
  exact Bd_add (K₁ := fun n => Kz Q.K Q.m n + 1) (K₂ := fun _ => 1) Q.isOpen_S hy
    (i1.contDiff.comp_contDiffOn c1) x1.contDiff.contDiffOn M2 b1 b2

def Kern.w (y : Yx P V) : ℝ := Q.W (Q.zm y)

lemma Kern.w_smooth : ContDiffOn ℝ ∞ Q.w Q.S := Q.W_smooth.comp Q.zm_smooth Q.zm_maps

def Kw (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := Kcomp (KW K m) (Kzm K m)

lemma Kern.w_Bd : ∀ y ∈ Q.S, Bd (Kw Q.K Q.m) d.M Q.w y := fun y hy =>
  Bd_comp (g := Q.W) (f := Q.zm) (t := d.dom) (s := Q.S) d.isOpen_dom Q.isOpen_S hy Q.W_smooth
    Q.zm_smooth Q.zm_maps d.two_le_M (Q.W_Bd _ (Q.zm_mem hy)) (Q.zm_Bd y hy)

def Kern.Gam (y : Yx P V) : Lp V 2 P →L[ℝ] ℝ :=
  Q.CW (Q.zm y) + (Q.BW (Q.zm y)).comp (Q.q (pr P V y))

lemma Kern.q_comp_smooth : ContDiffOn ℝ ∞ (fun y => Q.q (pr P V y)) Q.S :=
  Q.q_smooth.comp (pr P V).contDiff.contDiffOn Q.pr_maps

lemma Kern.Gam_smooth : ContDiffOn ℝ ∞ Q.Gam Q.S :=
  (Q.CW_smooth.comp Q.zm_smooth Q.zm_maps).add
    ((Q.BW_smooth.comp Q.zm_smooth Q.zm_maps).clm_comp Q.q_comp_smooth)

def KGam (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun n =>
  Kcomp (KB K m) (Kzm K m) n + Kmul (Kcomp (KB K m) (Kzm K m)) (Kq K m) n + 1

lemma Kern.Gam_Bd : ∀ y ∈ Q.S, Bd (KGam Q.K Q.m) d.M Q.Gam y := by
  intro y hy
  have M2 := d.two_le_M
  have cC : ContDiffOn ℝ ∞ (fun y => Q.CW (Q.zm y)) Q.S :=
    Q.CW_smooth.comp Q.zm_smooth Q.zm_maps
  have cB : ContDiffOn ℝ ∞ (fun y => Q.BW (Q.zm y)) Q.S :=
    Q.BW_smooth.comp Q.zm_smooth Q.zm_maps
  have bC := Bd_comp (g := Q.CW) (f := Q.zm) (t := d.dom) (s := Q.S) d.isOpen_dom Q.isOpen_S hy
    Q.CW_smooth Q.zm_smooth Q.zm_maps M2 (Q.CW_Bd _ (Q.zm_mem hy)) (Q.zm_Bd y hy)
  have bB := Bd_comp (g := Q.BW) (f := Q.zm) (t := d.dom) (s := Q.S) d.isOpen_dom Q.isOpen_S hy
    Q.BW_smooth Q.zm_smooth Q.zm_maps M2 (Q.BW_Bd _ (Q.zm_mem hy)) (Q.zm_Bd y hy)
  have bq : Bd (Kq Q.K Q.m) d.M (fun y => Q.q (pr P V y)) y := by
    intro n
    have h := norm_iFD_affine (pr P V) norm_pr 0 (f := Q.q) (s := Q.S1) Q.isOpen_S1 Q.q_smooth
      (a := y) (by rw [add_zero]; exact Q.pr_mem hy) n
    simp only [add_zero] at h
    exact h.trans (Q.q_Bd _ (Q.pr_mem hy) n)
  have bm := Bd_bilin (ContinuousLinearMap.compL ℝ (Lp V 2 P) (Lp ℝ 2 P) ℝ)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) Q.isOpen_S hy cB Q.q_comp_smooth M2 bB bq
  exact Bd_add Q.isOpen_S hy cC (cB.clm_comp Q.q_comp_smooth) M2 bC bm

/-- the derivative of the potential in `Y` -/
lemma Kern.dw {y : Yx P V} (hy : y ∈ Q.S) (h : Lp V ⊤ P) :
    fderiv ℝ Q.w y (0, h, 0) = Q.Gam y (incl P V h) := by
  have dW : HasFDerivAt Q.W (fderiv ℝ Q.W (Q.zm y)) (Q.zm y) :=
    ((Q.W_smooth.contDiffAt (d.isOpen_dom.mem_nhds (Q.zm_mem hy))).differentiableAt
      (by simp)).hasFDerivAt
  have hp := Q.pr_mem hy
  have dv : HasFDerivAt Q.v (fderiv ℝ Q.v (pr P V y)) (pr P V y) :=
    ((Q.v_smooth.contDiffAt (Q.isOpen_S1.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have dzp : HasFDerivAt Q.zp ((assoc (P := P) (V := V)).comp
      ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ Q.v (pr P V y)))) (pr P V y) := by
    exact (assoc (P := P) (V := V)).hasFDerivAt.comp (pr P V y) ((hasFDerivAt_id _).prodMk dv)
  have dzm := (dzp.comp y (pr P V).hasFDerivAt).prodMk
    ((ContinuousLinearMap.snd ℝ (Lp V ⊤ P) V).hasFDerivAt.comp y
      (ContinuousLinearMap.snd ℝ ℝ (Lp V ⊤ P × V)).hasFDerivAt)
  have dw := dW.comp y dzm
  have e : fderiv ℝ Q.w y (0, h, 0)
      = fderiv ℝ Q.W (Q.zm y) ((0, h, fderiv ℝ Q.v (pr P V y) (0, h)), 0) := by
    have f : fderiv ℝ Q.w y = _ := dw.fderiv
    rw [f]
    rfl
  rw [e, Q.dW (Q.zm_mem hy), Q.dv hp, Kern.Gam]
  rfl

/-- `w` solves the fixed point equation -/
lemma Kern.v_eq_w {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) :
    Q.v p =ᵐ[P] fun w => Q.w (p.1, p.2, p.2 w) := by
  have hz := Q.zp_mem hp
  have h1 := (comp_pack (P := P) Q.W_smooth Q.W_Bd).2.2 _ hz
  have e : Q.v p = Nem P Q.W (packD P V (Q.zp p)) := (Q.v_spec hp).2
  rw [e]
  refine h1.trans (Eventually.of_forall fun w => ?_)
  rfl

end SGF.Pot
