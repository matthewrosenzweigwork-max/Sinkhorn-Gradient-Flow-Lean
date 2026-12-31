module
public import Mathlib
public import SinkhornGradientFlow.Independent.PotentialKern

/-!
# The map `W = log U(x) - log U(0)` and its derivatives
-/

@[expose] public section
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff Nat RealInnerProductSpace
noncomputable section
set_option maxSynthPendingDepth 3
namespace SGF.Pot
open SGF.Bnd

/-! ### exponents for `log` and `inv` -/

def Kinv' (a : ℕ) : ℕ → ℕ := fun n => n ! + a * (n + 1)

lemma inv_Bd' {M s : ℝ} (hM : 2 ≤ M) {a : ℕ} (hs : (M ^ a)⁻¹ ≤ s) :
    Bd (Kinv' a) M (fun x : ℝ => x⁻¹) s := by
  intro n
  have M0 : 0 < M := by linarith
  have s0 : 0 < s := (inv_pos.2 (pow_pos M0 a)).trans_le hs
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv,
    norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_natCast]
  have e : (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_natCast, norm_inv, norm_pow, Real.norm_of_nonneg s0.le, ← inv_pow]
  have e2 : M ^ Kinv' a n = M ^ n ! * M ^ (a * (n + 1)) := by rw [← pow_add]; rfl
  rw [e2]
  refine mul_le_mul (nat_le_pow hM (n !)) ?_ (pow_nonneg (inv_nonneg.2 s0.le) _)
    (pow_nonneg M0.le _)
  rw [pow_mul]
  exact pow_le_pow_left₀ (inv_nonneg.2 s0.le) (inv_le_of_inv_le₀ (pow_pos M0 a) hs) _

def Klog (a b : ℕ) : ℕ → ℕ := fun n => n ! + a * n + a + b

lemma log_Bd {M s : ℝ} (hM : 2 ≤ M) {a b : ℕ} (hs : (M ^ a)⁻¹ ≤ s) (hs' : s ≤ M ^ b) :
    Bd (Klog a b) M Real.log s := by
  intro n
  have M0 : 0 < M := by linarith
  have M1 : 1 ≤ M := by linarith
  have s0 : 0 < s := (inv_pos.2 (pow_pos M0 a)).trans_le hs
  have si : s⁻¹ ≤ M ^ a := inv_le_of_inv_le₀ (pow_pos M0 a) hs
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_le]
    have up : Real.log s ≤ M ^ b := (Real.log_le_self s0.le).trans hs'
    have lo : -(M ^ a) ≤ Real.log s := by
      have h := Real.log_le_self (inv_nonneg.2 s0.le)
      rw [Real.log_inv] at h
      linarith
    have ea : M ^ a ≤ M ^ Klog a b 0 := pow_le_pow_right₀ M1 (by unfold Klog; omega)
    have eb : M ^ b ≤ M ^ Klog a b 0 := pow_le_pow_right₀ M1 (by unfold Klog; omega)
    exact ⟨(neg_le_neg ea).trans lo, up.trans eb⟩
  | succ n =>
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', Real.deriv_log',
      iteratedDeriv_eq_iterate, iter_deriv_inv,
      norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_natCast]
    have e : (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, zpow_neg, zpow_natCast, norm_inv, norm_pow, Real.norm_of_nonneg s0.le, ← inv_pow]
    have h1 : (n ! : ℝ) ≤ M ^ (n !) := nat_le_pow hM _
    have h2 : (s⁻¹) ^ (n + 1) ≤ M ^ (a * (n + 1)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (inv_nonneg.2 s0.le) si _
    refine (mul_le_mul h1 h2 (pow_nonneg (inv_nonneg.2 s0.le) _) (pow_nonneg M0.le _)).trans ?_
    rw [← pow_add]
    refine pow_le_pow_right₀ M1 ?_
    have : n ! ≤ (n + 1)! := Nat.factorial_le (by omega)
    unfold Klog
    omega

/-! ### the field -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {d : Data P V} (Q : Kern d)

/-- replace `x` by `0` -/
def zX : Z P V × V →L[ℝ] Z P V × V :=
  (ContinuousLinearMap.inl ℝ (Z P V) V).comp (ContinuousLinearMap.fst ℝ (Z P V) V)

lemma zX_apply (u : Z P V × V) : zX u = (u.1, (0 : V)) := rfl

lemma norm_zX : ‖(zX : Z P V × V →L[ℝ] Z P V × V)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul, zX_apply, Prod.norm_def, norm_zero]
    exact max_le (norm_fst_le u) (norm_nonneg _)

lemma zX_maps : MapsTo (zX : Z P V × V →L[ℝ] Z P V × V) d.dom d.dom :=
  fun _ h => d.mem_dom_zero h

lemma Kern.U_pos {u : Z P V × V} (hu : u ∈ d.dom) : 0 < Q.U u :=
  (inv_pos.2 (pow_pos (by linarith [d.two_le_M]) _)).trans_le (Q.low u hu)

/-- smoothness and bounds are preserved by forgetting `x` -/
lemma comp_zX {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Z P V × V → X}
    {K : ℕ → ℕ} (hF : ContDiffOn ℝ ∞ F d.dom) (hb : ∀ u ∈ d.dom, Bd K d.M F u) :
    ContDiffOn ℝ ∞ (fun u => F (zX u)) d.dom ∧ ∀ u ∈ d.dom, Bd K d.M (fun u => F (zX u)) u := by
  refine ⟨hF.comp (zX (P := P) (V := V)).contDiff.contDiffOn zX_maps, fun u hu n => ?_⟩
  have h := norm_iFD_affine (zX : Z P V × V →L[ℝ] Z P V × V) norm_zX 0 (f := F) (s := d.dom)
    d.isOpen_dom hF (a := u) (by rw [add_zero]; exact zX_maps hu) n
  simp only [add_zero] at h
  exact h.trans (hb _ (zX_maps hu) n)

def Kern.lU (u : Z P V × V) : ℝ := Real.log (Q.U u)

def Kern.W (u : Z P V × V) : ℝ := Q.lU u - Q.lU (zX u)

def KlU (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := Kcomp (Klog m (K 0)) K

def KW (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun n => KlU K m n + KlU K m n + 1

lemma Kern.lU_smooth : ContDiffOn ℝ ∞ Q.lU d.dom :=
  Q.U_smooth.log fun _ hu => (Q.U_pos hu).ne'

lemma Kern.lU_Bd : ∀ u ∈ d.dom, Bd (KlU Q.K Q.m) d.M Q.lU u := by
  intro u hu
  have M2 := d.two_le_M
  have up : Q.U u ≤ d.M ^ Q.K 0 := by
    have h := Q.U_bd u hu 0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have o : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  exact Bd_comp (g := Real.log) (f := Q.U) (t := Ioi 0) (s := d.dom) o d.isOpen_dom hu
    (Real.contDiffOn_log.mono fun x (hx : 0 < x) => hx.ne') Q.U_smooth (fun w hw => Q.U_pos hw)
    M2 (log_Bd M2 (Q.low u hu) up) (Q.U_bd u hu)

lemma Kern.W_smooth : ContDiffOn ℝ ∞ Q.W d.dom :=
  Q.lU_smooth.sub (comp_zX Q.lU_smooth Q.lU_Bd).1

lemma Kern.W_Bd : ∀ u ∈ d.dom, Bd (KW Q.K Q.m) d.M Q.W u := by
  intro u hu
  have c := comp_zX Q.lU_smooth Q.lU_Bd
  have h := Bd_add (M := d.M) (K₁ := KlU Q.K Q.m) (K₂ := KlU Q.K Q.m) (f := Q.lU)
    (g := fun u => -Q.lU (zX u)) d.isOpen_dom hu Q.lU_smooth c.1.neg d.two_le_M
    (Q.lU_Bd u hu) (Bd_neg (c.2 u hu))
  have e : (fun x => Q.lU x + -Q.lU (zX x)) = Q.W := by
    funext x; rw [Kern.W, sub_eq_add_neg]
  rw [e] at h
  refine h.mono (by linarith [d.two_le_M]) fun n => ?_
  unfold KW
  omega

lemma Kern.W_zero {u : Z P V × V} (hu : u ∈ d.dom) (h0 : u.1.1 = 0) : Q.W u = 0 := by
  rw [Kern.W, Kern.lU, Kern.lU, Q.U0 u hu h0, zX_apply, sub_self]

/-! ### the derivative in the labels as operators on `L²` -/

def Kern.iU (u : Z P V × V) : ℝ := (Q.U u)⁻¹

lemma Kern.iU_smooth : ContDiffOn ℝ ∞ Q.iU d.dom :=
  Q.U_smooth.inv fun _ hu => (Q.U_pos hu).ne'

def KiU (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := Kcomp (Kinv' m) K

lemma Kern.iU_Bd : ∀ u ∈ d.dom, Bd (KiU Q.K Q.m) d.M Q.iU u := by
  intro u hu
  have M2 := d.two_le_M
  have o : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  exact Bd_comp (g := fun x : ℝ => x⁻¹) (f := Q.U) (t := Ioi 0) (s := d.dom) o d.isOpen_dom hu
    (contDiffOn_inv ℝ |>.mono fun x (hx : 0 < x) => hx.ne') Q.U_smooth (fun w hw => Q.U_pos hw)
    M2 (inv_Bd' M2 (Q.low u hu)) (Q.U_bd u hu)

def KB (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun n => Kmul (KiU K m) K n + Kmul (KiU K m) K n + 1

/-- `u ↦ (U u)⁻¹ • A u - (U u₀)⁻¹ • A u₀` -/
lemma Kern.quot {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Z P V × V → X}
    (hA : ContDiffOn ℝ ∞ A d.dom) (hb : ∀ u ∈ d.dom, Bd Q.K d.M A u) :
    ContDiffOn ℝ ∞ (fun u => Q.iU u • A u - Q.iU (zX u) • A (zX u)) d.dom ∧
      ∀ u ∈ d.dom, Bd (KB Q.K Q.m) d.M (fun u => Q.iU u • A u - Q.iU (zX u) • A (zX u)) u := by
  have M2 := d.two_le_M
  set F : Z P V × V → X := fun u => Q.iU u • A u with hF
  have cF : ContDiffOn ℝ ∞ F d.dom := Q.iU_smooth.smul hA
  have bF : ∀ u ∈ d.dom, Bd (Kmul (KiU Q.K Q.m) Q.K) d.M F u := fun u hu =>
    Bd_bilin (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] X →L[ℝ] X)
      ContinuousLinearMap.opNorm_lsmul_le d.isOpen_dom hu Q.iU_smooth hA M2 (Q.iU_Bd u hu)
      (hb u hu)
  have c := comp_zX cF bF
  refine ⟨cF.sub c.1, fun u hu => ?_⟩
  have h := Bd_add (M := d.M) (f := F) (g := fun u => -F (zX u))
    (K₁ := Kmul (KiU Q.K Q.m) Q.K) (K₂ := Kmul (KiU Q.K Q.m) Q.K) d.isOpen_dom hu cF c.1.neg M2
    (bF u hu) (Bd_neg (c.2 u hu))
  have e : (fun x => F x + -F (zX x)) = fun u => Q.iU u • A u - Q.iU (zX u) • A (zX u) := by
    funext x; rw [sub_eq_add_neg]
  rw [e] at h
  refine h.mono (by linarith) fun n => ?_
  unfold KB
  omega

def Kern.BW (u : Z P V × V) : Lp ℝ 2 P →L[ℝ] ℝ :=
  Q.iU u • Q.BU u - Q.iU (zX u) • Q.BU (zX u)

def Kern.CW (u : Z P V × V) : Lp V 2 P →L[ℝ] ℝ :=
  Q.iU u • Q.CU u - Q.iU (zX u) • Q.CU (zX u)

lemma Kern.BW_smooth : ContDiffOn ℝ ∞ Q.BW d.dom := (Q.quot Q.BU_smooth Q.BU_bd).1
lemma Kern.CW_smooth : ContDiffOn ℝ ∞ Q.CW d.dom := (Q.quot Q.CU_smooth Q.CU_bd).1
lemma Kern.BW_Bd : ∀ u ∈ d.dom, Bd (KB Q.K Q.m) d.M Q.BW u := (Q.quot Q.BU_smooth Q.BU_bd).2
lemma Kern.CW_Bd : ∀ u ∈ d.dom, Bd (KB Q.K Q.m) d.M Q.CW u := (Q.quot Q.CU_smooth Q.CU_bd).2

lemma Kern.BW_zero {u : Z P V × V} (hu : u ∈ d.dom) (h0 : u.1.1 = 0) : Q.BW u = 0 := by
  have e : Q.iU u = Q.iU (zX u) := by rw [Kern.iU, Kern.iU, Q.U0 u hu h0, zX_apply]
  rw [Kern.BW, e, Q.BU0 u hu h0, zX_apply, sub_self]

lemma Kern.dlU {u : Z P V × V} (hu : u ∈ d.dom) (h : Lp V ⊤ P) (k : Lp ℝ ⊤ P) :
    fderiv ℝ Q.lU u ((0, h, k), 0)
      = Q.iU u * (Q.CU u (incl P V h) + Q.BU u (incl P ℝ k)) := by
  have c := (Q.U_smooth.contDiffAt (d.isOpen_dom.mem_nhds hu)).differentiableAt (by simp)
  have e : fderiv ℝ Q.lU u = (Q.U u)⁻¹ • fderiv ℝ Q.U u :=
    (c.hasFDerivAt.log (Q.U_pos hu).ne').fderiv
  rw [e, smul_apply, Q.dU u hu, smul_eq_mul, Kern.iU]

lemma Kern.dW {u : Z P V × V} (hu : u ∈ d.dom) (h : Lp V ⊤ P) (k : Lp ℝ ⊤ P) :
    fderiv ℝ Q.W u ((0, h, k), 0) = Q.CW u (incl P V h) + Q.BW u (incl P ℝ k) := by
  have c1 := (Q.lU_smooth.contDiffAt (d.isOpen_dom.mem_nhds hu)).differentiableAt (by simp)
  have c2 := (Q.lU_smooth.contDiffAt (d.isOpen_dom.mem_nhds (zX_maps hu))).differentiableAt
    (by simp)
  have c3 := c2.hasFDerivAt.comp u (zX (P := P) (V := V)).hasFDerivAt
  have e : fderiv ℝ Q.W u = fderiv ℝ Q.lU u - (fderiv ℝ Q.lU (zX u)).comp zX :=
    (c1.hasFDerivAt.sub c3).fderiv
  have z : (zX : Z P V × V →L[ℝ] Z P V × V) ((0, h, k), 0) = ((0, h, k), 0) := rfl
  rw [e, sub_apply, ContinuousLinearMap.comp_apply, z, Q.dlU hu, Q.dlU (zX_maps hu), Kern.CW,
    Kern.BW]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  ring

/-! ### the derivative in `x` -/

def Kern.Wx (u : Z P V × V) : cov V :=
  (fderiv ℝ Q.W u).comp (ContinuousLinearMap.inr ℝ (Z P V) V)

def preX (P : Measure Ω) [IsProbabilityMeasure P] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : (Z P V × V →L[ℝ] ℝ) →L[ℝ] cov V :=
  (ContinuousLinearMap.compL ℝ V (Z P V × V) ℝ).flip (ContinuousLinearMap.inr ℝ (Z P V) V)

lemma norm_preX : ‖preX P V‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  rw [one_mul]
  change ‖A.comp (ContinuousLinearMap.inr ℝ (Z P V) V)‖ ≤ ‖A‖
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) inr_norm)

lemma Kern.Wx_eq : Q.Wx = fun u => preX P V (fderiv ℝ Q.W u) := rfl

def Kx (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun n => KW K m (n + 1) + 1

lemma Kern.Wx_smooth : ContDiffOn ℝ ∞ Q.Wx d.dom := by
  rw [Q.Wx_eq]
  exact (preX P V).contDiff.comp_contDiffOn
    (Q.W_smooth.fderiv_of_isOpen d.isOpen_dom (by norm_num))

lemma Kern.Wx_Bd : ∀ u ∈ d.dom, Bd (Kx Q.K Q.m) d.M Q.Wx u := by
  intro u hu
  rw [Q.Wx_eq]
  exact Bd_clm_comp (preX P V) d.isOpen_dom hu
    (Q.W_smooth.fderiv_of_isOpen d.isOpen_dom (by norm_num)) d.two_le_M
    (norm_preX.trans (by linarith [d.two_le_M])) (Bd_fderiv (Q.W_Bd u hu))

/-! ### the range of `b` in which the fixed point problem is a contraction -/

def N1 (K : ℕ → ℕ) (m : ℕ) : ℕ := KW K m 1 + KB K m 1

def Kern.beta1 : ℝ := min d.beta ((d.M ^ (N1 Q.K Q.m + 1))⁻¹)

lemma Kern.beta1_pos : 0 < Q.beta1 :=
  lt_min d.beta_pos (inv_pos.2 (pow_pos (by linarith [d.two_le_M]) _))

lemma Kern.beta1_le : Q.beta1 ≤ d.beta := min_le_left _ _

lemma Kern.beta1_mul {a : ℕ} (ha : a ≤ N1 Q.K Q.m) {b : ℝ} (hb : |b| < Q.beta1) :
    |b| * d.M ^ a ≤ 1 / 2 := by
  have M2 := d.two_le_M
  have M0 : 0 < d.M := by linarith
  have h1 : |b| ≤ (d.M ^ (N1 Q.K Q.m + 1))⁻¹ := hb.le.trans (min_le_right _ _)
  refine (mul_le_mul h1 (pow_le_pow_right₀ (by linarith) ha) (pow_nonneg M0.le _)
    (inv_nonneg.2 (pow_nonneg M0.le _))).trans ?_
  rw [pow_succ, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_pos M0 _).ne', one_mul,
    one_div]
  exact inv_anti₀ two_pos M2

/-- the point with the same `(Y, v, x)` and `b = 0` -/
def b0 (u : Z P V × V) : Z P V × V := ((0, u.1.2), u.2)

lemma b0_mem {u : Z P V × V} (hu : u ∈ d.dom) : b0 u ∈ d.dom :=
  ⟨mem_ball_self d.beta_pos, hu.2.1, hu.2.2.1, hu.2.2.2⟩

lemma b0_dist (u : Z P V × V) : ‖u - b0 u‖ = |u.1.1| := by
  have e : u - b0 u = ((u.1.1, 0), 0) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change u.1.1 - 0 = u.1.1
      rw [sub_zero]
    · change u.1.2 - u.1.2 = 0
      rw [sub_self]
    · change u.2 - u.2 = 0
      rw [sub_self]
  rw [e, Prod.norm_def, Prod.norm_def]
  simp [Real.norm_eq_abs]

/-- a smooth function on the domain which vanishes at `b = 0` is small for small `b` -/
lemma Kern.small {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Z P V × V → X}
    (hF : ContDiffOn ℝ ∞ F d.dom) {a : ℕ} (ha : a ≤ N1 Q.K Q.m)
    (hb : ∀ u ∈ d.dom, ‖iteratedFDeriv ℝ 1 F u‖ ≤ d.M ^ a)
    (h0 : ∀ u ∈ d.dom, u.1.1 = 0 → F u = 0) {u : Z P V × V} (hu : u ∈ d.dom)
    (hs : |u.1.1| < Q.beta1) : ‖F u‖ ≤ 1 / 2 := by
  have h := d.convex_dom.norm_image_sub_le_of_norm_fderiv_le (f := F) (C := d.M ^ a)
    (x := b0 u) (y := u)
    (fun w hw => (hF.contDiffAt (d.isOpen_dom.mem_nhds hw)).differentiableAt (by simp))
    (fun w hw => by
      have h1 := hb w hw
      rwa [norm_iteratedFDeriv_one] at h1) (b0_mem hu) hu
  rw [h0 _ (b0_mem hu) rfl, sub_zero, b0_dist, mul_comm] at h
  exact h.trans (Q.beta1_mul ha hs)

lemma Kern.W_small {u : Z P V × V} (hu : u ∈ d.dom) (hs : |u.1.1| < Q.beta1) :
    ‖Q.W u‖ ≤ 1 / 2 :=
  Q.small Q.W_smooth (a := KW Q.K Q.m 1) (by unfold N1; omega)
    (fun w hw => Q.W_Bd w hw 1) (fun _ hw h => Q.W_zero hw h) hu hs

lemma Kern.BW_small {u : Z P V × V} (hu : u ∈ d.dom) (hs : |u.1.1| < Q.beta1) :
    ‖Q.BW u‖ ≤ 1 / 2 :=
  Q.small Q.BW_smooth (a := KB Q.K Q.m 1) (by unfold N1; omega)
    (fun w hw => Q.BW_Bd w hw 1) (fun _ hw h => Q.BW_zero hw h) hu hs

end SGF.Pot
