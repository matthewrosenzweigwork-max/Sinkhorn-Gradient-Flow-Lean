module
public import Mathlib
public import SinkhornGradientFlow.Independent.DerivImplicit

/-!
# The partition functions of the forward problem as functions of the labels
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

/-- `(b, Y, v)` -/
abbrev Z (P : Measure Ω) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ℝ × Lp V ⊤ P × Lp ℝ ⊤ P

/-- the inner product on `V` as a real bilinear map -/
def ip (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : V →L[ℝ] V →L[ℝ] ℝ :=
  innerSL ℝ

lemma ip_apply (a b : V) : ip V a b = ⟪a, b⟫ := rfl

lemma norm_ip : ‖ip V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    rw [one_mul]; exact (innerSL_apply_norm ℝ a).le

/-- `L^∞ ⊆ L²` -/
def incl (P : Measure Ω) [IsProbabilityMeasure P] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] : Lp F ⊤ P →L[ℝ] Lp F 2 P :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).holderL P 2 ⊤ 2)
    (Lp.const 2 P (1 : ℝ))

lemma coe_incl {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Lp F ⊤ P) :
    incl P F f =ᵐ[P] f := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).coeFn_holder (r := 2)
    (Lp.const 2 P (1 : ℝ)) f
  refine h.trans ?_
  filter_upwards [Lp.coeFn_const (p := 2) (μ := P) (1 : ℝ)] with w hw
  rw [hw]
  simp

/-- the pairing `(f, k) ↦ ∫ f k` -/
def Lam (P : Measure Ω) [IsProbabilityMeasure P] : Lp ℝ ⊤ P →L[ℝ] Lp ℝ 2 P →L[ℝ] ℝ :=
  (ip (Lp ℝ 2 P)).comp (incl P ℝ)

lemma Lam_apply (f : Lp ℝ ⊤ P) (k : Lp ℝ 2 P) : Lam P f k = ∫ w, f w * k w ∂P := by
  change ⟪incl P ℝ f, k⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_incl f] with w hw
  rw [hw]
  simp [mul_comm]

/-- the integral on `L^∞` -/
def intL (P : Measure Ω) [IsProbabilityMeasure P] : Lp ℝ ⊤ P →L[ℝ] ℝ :=
  (Lam P).flip (Lp.const 2 P (1 : ℝ))

lemma intL_apply (f : Lp ℝ ⊤ P) : intL P f = ∫ w, f w ∂P := by
  change Lam P f (Lp.const 2 P (1 : ℝ)) = _
  rw [Lam_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (p := 2) (μ := P) (1 : ℝ)] with w hw
  rw [hw]
  simp

/-- pointwise inner product of bounded labels -/
def Hm (P : Measure Ω) [IsProbabilityMeasure P] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Lp V ⊤ P →L[ℝ] Lp V ⊤ P →L[ℝ] Lp ℝ ⊤ P :=
  (ip V).holderL P ⊤ ⊤ ⊤

lemma coe_Hm (f g : Lp V ⊤ P) : Hm P V f g =ᵐ[P] fun w => ⟪f w, g w⟫ := by
  exact (ip V).coeFn_holder (r := ⊤) f g

lemma norm_Hm : ‖Hm P V‖ ≤ 1 := ((ip V).norm_holderL_le).trans norm_ip

def constV (P : Measure Ω) [IsProbabilityMeasure P] (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] : V →L[ℝ] Lp V ⊤ P := Lp.constL ⊤ P ℝ

lemma coe_constV {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (y : F) :
    constV P F y =ᵐ[P] fun _ => y := Lp.coeFn_const (p := ⊤) (μ := P) y

lemma norm_constV_le (y : V) : ‖constV P V y‖ ≤ ‖y‖ := by
  refine norm_le_of_ae (norm_nonneg _) ?_
  filter_upwards [coe_constV (P := P) y] with w hw
  rw [hw]

/-- the exponent `b Y·y - v` -/
def ex (z : Z P V) (y : V) : Lp ℝ ⊤ P := z.1 • Hm P V z.2.1 (constV P V y) - z.2.2

lemma coe_ex (z : Z P V) (y : V) : ex z y =ᵐ[P] fun w => z.1 * ⟪z.2.1 w, y⟫ - z.2.2 w := by
  filter_upwards [Lp.coeFn_sub (z.1 • Hm P V z.2.1 (constV P V y)) z.2.2,
    Lp.coeFn_smul z.1 (Hm P V z.2.1 (constV P V y)), coe_Hm z.2.1 (constV P V y),
    coe_constV (P := P) y] with w a b c d
  rw [ex, a, Pi.sub_apply, b, Pi.smul_apply, c, d, smul_eq_mul]

/-- composition with `exp` -/
def expL (P : Measure Ω) [IsProbabilityMeasure P] (f : Lp ℝ ⊤ P) : Lp ℝ ⊤ P := Nem P Real.exp f

lemma bd_exp_ball (R : ℝ) : ∀ i, ∀ x ∈ ball (0 : ℝ) R,
    ‖iteratedFDeriv ℝ i Real.exp x‖ ≤ Real.exp R := by
  intro i x hx
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx
  exact (le_abs_self x).trans hx.le

lemma ae_mem_ball0 {R : ℝ} {f : Lp ℝ ⊤ P} (hf : f ∈ ball (0 : Lp ℝ ⊤ P) R) :
    ∀ᵐ w ∂P, f w ∈ ball (0 : ℝ) R := by
  rw [mem_ball_zero_iff] at hf
  filter_upwards [ae_le_norm f] with w hw
  rw [mem_ball_zero_iff]
  exact hw.trans_lt hf

lemma expL_smooth_ball (R : ℝ) : ContDiffOn ℝ ∞ (expL P) (ball 0 R) ∧
    ∀ f ∈ ball (0 : Lp ℝ ⊤ P) R, ∀ n, ‖iteratedFDeriv ℝ n (expL P) f‖ ≤ Real.exp R := by
  have h := fun n => Nem_contDiffOn (P := P) (s := ball (0 : ℝ) R) isOpen_ball (convex_ball 0 R)
    (O := ball (0 : Lp ℝ ⊤ P) R) isOpen_ball (fun f hf => ae_mem_ball0 hf) (fun _ => Real.exp R)
    (fun _ => (Real.exp_pos _).le) n ℝ Real.exp Real.contDiff_exp.contDiffOn (bd_exp_ball R)
    _ (fun _ => rfl)
  exact ⟨contDiffOn_infty.2 fun n => (h n).1, fun f hf n => (h n).2 f hf⟩

lemma expL_smooth : ContDiff ℝ ∞ (expL P) := by
  refine contDiff_iff_contDiffAt.2 fun f => ?_
  refine (expL_smooth_ball (P := P) (‖f‖ + 1)).1.contDiffAt (isOpen_ball.mem_nhds ?_)
  rw [mem_ball_zero_iff]
  linarith

lemma coe_expL (f : Lp ℝ ⊤ P) : expL P f =ᵐ[P] fun w => Real.exp (f w) := by
  refine coe_Nem (s := ball (0 : ℝ) (‖f‖ + 1)) (O := ball (0 : Lp ℝ ⊤ P) (‖f‖ + 1))
    Real.continuous_exp.continuousOn isOpen_ball (fun f hf => ae_mem_ball0 hf)
    (C := Real.exp (‖f‖ + 1)) (fun x hx => ?_) (by rw [mem_ball_zero_iff]; linarith)
  have h := bd_exp_ball (‖f‖ + 1) 0 x hx
  rwa [norm_iteratedFDeriv_zero] at h

/-- the partition function `S(y)` -/
def S (z : Z P V) (y : V) : ℝ := intL P (expL P (ex z y))

lemma S_eq (z : Z P V) (y : V) : S z y = ∫ w, Real.exp (z.1 * ⟪z.2.1 w, y⟫ - z.2.2 w) ∂P := by
  rw [S, intL_apply]
  refine integral_congr_ae ?_
  filter_upwards [coe_expL (ex z y), coe_ex z y] with w a b
  rw [a, b]

lemma integrable_S (z : Z P V) (y : V) :
    Integrable (fun w => Real.exp (z.1 * ⟪z.2.1 w, y⟫ - z.2.2 w)) P := by
  refine ((Lp.memLp (expL P (ex z y))).integrable le_top).congr ?_
  filter_upwards [coe_expL (ex z y), coe_ex z y] with w a b
  rw [a, b]

lemma S_pos (z : Z P V) (y : V) : 0 < S z y := by
  rw [S_eq]
  exact integral_exp_pos (integrable_S z y)

/-- the variables `((z, x), y)` -/
abbrev Wv (P : Measure Ω) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := (Z P V × V) × V

def Gf (w : Wv P V) : ℝ := Real.exp (w.1.1.1 * ⟪w.1.2, w.2⟫) * (S w.1.1 w.2)⁻¹

def pb : Wv P V →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Lp V ⊤ P × Lp ℝ ⊤ P)).comp
    ((ContinuousLinearMap.fst ℝ (Z P V) V).comp (ContinuousLinearMap.fst ℝ (Z P V × V) V))
def pY : Wv P V →L[ℝ] Lp V ⊤ P :=
  (ContinuousLinearMap.fst ℝ (Lp V ⊤ P) (Lp ℝ ⊤ P)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Lp V ⊤ P × Lp ℝ ⊤ P)).comp
      ((ContinuousLinearMap.fst ℝ (Z P V) V).comp (ContinuousLinearMap.fst ℝ (Z P V × V) V)))
def pv : Wv P V →L[ℝ] Lp ℝ ⊤ P :=
  (ContinuousLinearMap.snd ℝ (Lp V ⊤ P) (Lp ℝ ⊤ P)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Lp V ⊤ P × Lp ℝ ⊤ P)).comp
      ((ContinuousLinearMap.fst ℝ (Z P V) V).comp (ContinuousLinearMap.fst ℝ (Z P V × V) V)))
def px : Wv P V →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ (Z P V) V).comp (ContinuousLinearMap.fst ℝ (Z P V × V) V)
def py : Wv P V →L[ℝ] V := ContinuousLinearMap.snd ℝ (Z P V × V) V

lemma norm_pb (w : Wv P V) : ‖pb w‖ ≤ ‖w‖ :=
  (norm_fst_le w.1.1).trans ((norm_fst_le w.1).trans (norm_fst_le w))
lemma norm_pY (w : Wv P V) : ‖pY w‖ ≤ ‖w‖ :=
  (norm_fst_le w.1.1.2).trans ((norm_snd_le w.1.1).trans ((norm_fst_le w.1).trans (norm_fst_le w)))
lemma norm_pv (w : Wv P V) : ‖pv w‖ ≤ ‖w‖ :=
  (norm_snd_le w.1.1.2).trans ((norm_snd_le w.1.1).trans ((norm_fst_le w.1).trans (norm_fst_le w)))
lemma norm_px (w : Wv P V) : ‖px w‖ ≤ ‖w‖ := (norm_snd_le w.1).trans (norm_fst_le w)
lemma norm_py (w : Wv P V) : ‖py w‖ ≤ ‖w‖ := norm_snd_le w

lemma norm_le_one_of {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) (h : ∀ x, ‖L x‖ ≤ ‖x‖) : ‖L‖ ≤ 1 :=
  L.opNorm_le_bound zero_le_one fun x => (h x).trans_eq (one_mul _).symm

/-! ### generic trilinear terms -/

section tri

variable {A B C D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup D]
  [NormedSpace ℝ D]

/-- `b(w) H(Y(w), y(w))` -/
def tri (b : A →L[ℝ] ℝ) (Y : A →L[ℝ] B) (y : A →L[ℝ] C) (H : B →L[ℝ] C →L[ℝ] D) (w : A) : D :=
  b w • H (Y w) (y w)

variable (b : A →L[ℝ] ℝ) (Y : A →L[ℝ] B) (y : A →L[ℝ] C) (H : B →L[ℝ] C →L[ℝ] D)

lemma tri_smooth : ContDiff ℝ ∞ (tri b Y y H) :=
  b.contDiff.smul ((H.contDiff.comp Y.contDiff).clm_apply y.contDiff)

def Ktri : ℕ → ℕ := fun n => Kmul (fun _ => 1) (Kmul (fun _ => 1) (fun _ => 1)) n

lemma tri_Bd {M : ℝ} {w : A} (hM : 2 ≤ M) (hH : ‖H‖ ≤ 1) (nb : ‖b‖ ≤ M) (nY : ‖Y‖ ≤ M)
    (ny : ‖y‖ ≤ M) (vb : ‖b w‖ ≤ M) (vY : ‖Y w‖ ≤ M) (vy : ‖y w‖ ≤ M) :
    Bd Ktri M (tri b Y y H) w := by
  have hM1 : 1 ≤ M := by linarith
  have c1 : ContDiffOn ℝ ∞ (fun w => H (Y w) (y w)) univ :=
    ((H.contDiff.comp Y.contDiff).clm_apply y.contDiff).contDiffOn
  have b1 := Bd_bilin H hH isOpen_univ (mem_univ w) Y.contDiff.contDiffOn y.contDiff.contDiffOn hM
    (Bd_clm Y hM1 nY vY) (Bd_clm y hM1 ny vy)
  exact Bd_bilin (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] D →L[ℝ] D)
    ContinuousLinearMap.opNorm_lsmul_le isOpen_univ (mem_univ w) b.contDiff.contDiffOn c1 hM
    (Bd_clm b hM1 nb vb) b1

end tri

/-- the exponent as a function of all the variables -/
def pcy : Wv P V →L[ℝ] Lp V ⊤ P := (constV P V).comp py

def exw (w : Wv P V) : Lp ℝ ⊤ P := tri pb pY pcy (Hm P V) w - pv w

lemma exw_eq (w : Wv P V) : exw w = ex w.1.1 w.2 := rfl

lemma exw_smooth : ContDiff ℝ ∞ (exw : Wv P V → Lp ℝ ⊤ P) :=
  (tri_smooth (pb (P := P) (V := V)) pY pcy (Hm P V)).sub (pv (P := P) (V := V)).contDiff

lemma S_exw : (fun w : Wv P V => S w.1.1 w.2) = fun w => intL P (expL P (exw w)) := by
  funext w; rw [S, exw_eq]

lemma S_smooth : ContDiff ℝ ∞ fun w : Wv P V => S w.1.1 w.2 := by
  rw [S_exw]
  exact (intL P).contDiff.comp (expL_smooth.comp exw_smooth)

lemma e_smooth : ContDiff ℝ ∞ fun w : Wv P V => w.1.1.1 * ⟪w.1.2, w.2⟫ := by
  exact tri_smooth (pb (P := P) (V := V)) px py (ip V)

lemma Gf_smooth : ContDiff ℝ ∞ (Gf : Wv P V → ℝ) := by
  exact (Real.contDiff_exp.comp e_smooth).mul (S_smooth.inv fun w => (S_pos _ _).ne')

/-- the region where the bounds hold -/
structure Adm (M : ℝ) (w : Wv P V) : Prop where
  two : 2 ≤ M
  b : ‖w.1.1.1‖ ≤ M
  Y : ‖w.1.1.2.1‖ ≤ M
  v : ‖w.1.1.2.2‖ ≤ 2
  x : ‖w.1.2‖ ≤ M
  y : ‖w.2‖ ≤ M
  bY : ‖w.1.1.1‖ * ‖w.1.1.2.1‖ * ‖w.2‖ ≤ Real.log M
  bx : ‖w.1.1.1‖ * ‖w.1.2‖ * ‖w.2‖ ≤ Real.log M

lemma norm_ex_le (z : Z P V) (y : V) : ‖ex z y‖ ≤ ‖z.1‖ * ‖z.2.1‖ * ‖y‖ + ‖z.2.2‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ((Hm P V).le_opNorm₂ _ _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right norm_Hm (norm_nonneg _)) (norm_constV_le y)
    (norm_nonneg _) (by positivity)).trans_eq (by rw [one_mul])

lemma exp_two_le : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith [Real.exp_pos 1]

lemma exp_three_le : Real.exp 3 ≤ 32 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [h2]
  have h1 := Real.exp_pos 1
  have : Real.exp 1 ≤ 3 := by linarith
  calc Real.exp 1 * Real.exp 1 * Real.exp 1 ≤ 3 * 3 * 3 := by gcongr
    _ ≤ 32 := by norm_num

lemma exp_logM_two {M : ℝ} (hM : 2 ≤ M) : Real.exp (Real.log M + 2) ≤ M ^ 4 := by
  rw [Real.exp_add, Real.exp_log (by linarith), pow_succ' M 3]
  refine mul_le_mul_of_nonneg_left (exp_two_le.trans ?_) (by linarith)
  calc (8 : ℝ) = 2 ^ 3 := by norm_num
    _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM 3

lemma S_bounds {M : ℝ} {w : Wv P V} (h : Adm M w) :
    (M ^ 4)⁻¹ ≤ S w.1.1 w.2 ∧ S w.1.1 w.2 ≤ M ^ 4 := by
  have hb : ∀ᵐ a ∂P, |w.1.1.1 * ⟪w.1.1.2.1 a, w.2⟫ - w.1.1.2.2 a| ≤ Real.log M + 2 := by
    filter_upwards [coe_ex w.1.1 w.2, ae_le_norm (ex w.1.1 w.2)] with a h1 h2
    rw [h1, Real.norm_eq_abs] at h2
    exact h2.trans ((norm_ex_le _ _).trans (add_le_add h.bY h.v))
  have i := integrable_S w.1.1 w.2
  have e := exp_logM_two h.two
  rw [S_eq]
  constructor
  · have : ∫ _, Real.exp (-(Real.log M + 2)) ∂P ≤
        ∫ a, Real.exp (w.1.1.1 * ⟪w.1.1.2.1 a, w.2⟫ - w.1.1.2.2 a) ∂P := by
      refine integral_mono_ae (integrable_const _) i ?_
      filter_upwards [hb] with a ha
      exact Real.exp_le_exp.2 (abs_le.1 ha).1
    rw [integral_const, probReal_univ, one_smul, Real.exp_neg] at this
    exact (inv_anti₀ (Real.exp_pos _) e).trans this
  · have : ∫ a, Real.exp (w.1.1.1 * ⟪w.1.1.2.1 a, w.2⟫ - w.1.1.2.2 a) ∂P
        ≤ ∫ _, Real.exp (Real.log M + 2) ∂P := by
      refine integral_mono_ae i (integrable_const _) ?_
      filter_upwards [hb] with a ha
      exact Real.exp_le_exp.2 (abs_le.1 ha).2
    rw [integral_const, probReal_univ, one_smul] at this
    exact this.trans e

/-! ### derivative bounds -/

/-- exponents for the exponent `b Y·y - v` -/
def Kex : ℕ → ℕ := fun n => Ktri n + 1 + 1

lemma exw_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) : Bd Kex M exw w := by
  have hM : 2 ≤ M := h.two
  have hM1 : 1 ≤ M := by linarith
  have ncy : ∀ x : Wv P V, ‖pcy x‖ ≤ ‖x‖ := fun x => (norm_constV_le _).trans (norm_py x)
  have b1 : Bd Ktri M (tri (pb (P := P) (V := V)) (pY (P := P) (V := V)) (pcy (P := P) (V := V)) (Hm P V)) w :=
    tri_Bd (pb (P := P) (V := V)) (pY (P := P) (V := V)) (pcy (P := P) (V := V)) (Hm P V) hM norm_Hm ((norm_le_one_of _ norm_pb).trans hM1)
      ((norm_le_one_of _ norm_pY).trans hM1) ((norm_le_one_of _ ncy).trans hM1) h.b h.Y
      ((norm_constV_le _).trans h.y)
  have bv : Bd (fun _ => 1) M (pv (P := P) (V := V)) w :=
    Bd_clm (pv (P := P) (V := V)) hM1 ((norm_le_one_of _ norm_pv).trans hM1) (h.v.trans hM)
  exact Bd_sub isOpen_univ (mem_univ w) (tri_smooth (pb (P := P) (V := V)) (pY (P := P) (V := V)) (pcy (P := P) (V := V)) (Hm P V)).contDiffOn
    (pv (P := P) (V := V)).contDiff.contDiffOn hM b1 bv

def Kexp : ℕ → ℕ := fun _ => 6

lemma exp_bound_M {M : ℝ} (hM : 2 ≤ M) : Real.exp (Real.log M + 3) ≤ M ^ 6 := by
  rw [Real.exp_add, Real.exp_log (by linarith), pow_succ' M 5]
  refine mul_le_mul_of_nonneg_left (exp_three_le.trans ?_) (by linarith)
  calc (32 : ℝ) = 2 ^ 5 := by norm_num
    _ ≤ M ^ 5 := pow_le_pow_left₀ (by norm_num) hM 5

/-- exponents for `S` -/
def KS : ℕ → ℕ := fun n => Kcomp Kexp Kex n + 1

lemma exw_mem {M : ℝ} {w : Wv P V} (h : Adm M w) :
    exw w ∈ ball (0 : Lp ℝ ⊤ P) (Real.log M + 3) := by
  rw [mem_ball_zero_iff, exw_eq]
  have := (norm_ex_le w.1.1 w.2).trans (add_le_add h.bY h.v)
  linarith

lemma S_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) : Bd KS M (fun w => S w.1.1 w.2) w := by
  have hM : 2 ≤ M := h.two
  have hM1 : 1 ≤ M := by linarith
  set R := Real.log M + 3 with hR
  set s : Set (Wv P V) := exw ⁻¹' ball 0 R with hs
  have os : IsOpen s := isOpen_ball.preimage exw_smooth.continuous
  have ws : w ∈ s := exw_mem h
  have c := expL_smooth_ball (P := P) R
  have bexp : Bd Kexp M (expL P) (exw w) := fun n =>
    (c.2 _ ws n).trans (exp_bound_M hM)
  have b1 := Bd_comp (g := expL P) (f := exw) (t := ball 0 R) (s := s) isOpen_ball os ws c.1
    exw_smooth.contDiffOn (fun _ h => h) hM bexp (exw_Bd h)
  have c1 : ContDiffOn ℝ ∞ (fun w : Wv P V => expL P (exw w)) s :=
    (expL_smooth.comp exw_smooth).contDiffOn
  have n1 : ‖intL P‖ ≤ M := by
    refine le_trans ?_ hM1
    refine (intL P).opNorm_le_bound zero_le_one fun f => ?_
    rw [one_mul, intL_apply]
    refine (norm_integral_le_of_norm_le_const (ae_le_norm f)).trans_eq ?_
    rw [probReal_univ, mul_one]
  rw [S_exw]
  exact Bd_clm_comp (intL P) os ws c1 hM n1 b1

def Kinv : ℕ → ℕ := fun n => n ! + 4 * (n + 1)

lemma inv_Bd {M s : ℝ} (hM : 2 ≤ M) (hs : (M ^ 4)⁻¹ ≤ s) : Bd Kinv M (fun x : ℝ => x⁻¹) s := by
  intro n
  have M0 : 0 < M := by linarith
  have s0 : 0 < s := (inv_pos.2 (pow_pos M0 4)).trans_le hs
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv,
    norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_natCast]
  have e : (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_natCast, norm_inv, norm_pow, Real.norm_of_nonneg s0.le, ← inv_pow]
  have e2 : M ^ Kinv n = M ^ n ! * M ^ (4 * (n + 1)) := by rw [← pow_add]; rfl
  rw [e2]
  refine mul_le_mul (nat_le_pow hM (n !)) ?_ (pow_nonneg (inv_nonneg.2 s0.le) _)
    (pow_nonneg M0.le _)
  rw [pow_mul]
  refine pow_le_pow_left₀ (inv_nonneg.2 s0.le) ?_ _
  exact inv_le_of_inv_le₀ (pow_pos M0 4) hs

/-- exponents for `b x·y` -/
def Ke : ℕ → ℕ := Ktri

lemma e_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) :
    Bd Ke M (fun w : Wv P V => w.1.1.1 * ⟪w.1.2, w.2⟫) w := by
  have hM : 2 ≤ M := h.two
  have hM1 : 1 ≤ M := by linarith
  exact tri_Bd (pb (P := P) (V := V)) (px (P := P) (V := V)) (py (P := P) (V := V)) (ip V) hM norm_ip ((norm_le_one_of _ norm_pb).trans hM1)
    ((norm_le_one_of _ norm_px).trans hM1) ((norm_le_one_of _ norm_py).trans hM1) h.b h.x h.y

/-- exponents for `G` -/
def KG : ℕ → ℕ := Kmul (Kcomp Kexp Ke) (Kcomp Kinv KS)

lemma exp_e_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) :
    Bd (Kcomp Kexp Ke) M (fun w : Wv P V => Real.exp (w.1.1.1 * ⟪w.1.2, w.2⟫)) w := by
  have hM : 2 ≤ M := h.two
  have eb : ‖w.1.1.1 * ⟪w.1.2, w.2⟫‖ ≤ Real.log M := by
    rw [norm_mul]
    refine le_trans ?_ h.bx
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  have c : ContDiff ℝ ∞ fun w : Wv P V => w.1.1.1 * ⟪w.1.2, w.2⟫ := e_smooth
  set R := Real.log M + 3 with hR
  set s : Set (Wv P V) := (fun w => w.1.1.1 * ⟪w.1.2, w.2⟫) ⁻¹' ball 0 R with hs
  have os : IsOpen s := isOpen_ball.preimage c.continuous
  have ws : w ∈ s := by
    change w.1.1.1 * ⟪w.1.2, w.2⟫ ∈ ball 0 R
    rw [mem_ball_zero_iff]
    linarith
  have bexp : Bd Kexp M Real.exp (w.1.1.1 * ⟪w.1.2, w.2⟫) := fun n =>
    (bd_exp_ball R n _ ws).trans (exp_bound_M hM)
  exact Bd_comp (g := Real.exp) (t := ball 0 R) (s := s) isOpen_ball os ws
    Real.contDiff_exp.contDiffOn c.contDiffOn (fun _ h => h) hM bexp (e_Bd h)

lemma inv_S_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) :
    Bd (Kcomp Kinv KS) M (fun w : Wv P V => (S w.1.1 w.2)⁻¹) w := by
  have hM : 2 ≤ M := h.two
  have o : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  exact Bd_comp (g := fun x : ℝ => x⁻¹) (f := fun w : Wv P V => S w.1.1 w.2) (t := Ioi 0)
    (s := univ) o isOpen_univ (mem_univ w) (contDiffOn_inv ℝ |>.mono fun x (hx : 0 < x) => hx.ne')
    S_smooth.contDiffOn (fun w _ => S_pos _ _) hM (inv_Bd hM (S_bounds h).1) (S_Bd h)

lemma Gf_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) : Bd KG M Gf w := by
  have c : ContDiff ℝ ∞ fun w : Wv P V => w.1.1.1 * ⟪w.1.2, w.2⟫ := e_smooth
  exact Bd_bilin (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
    isOpen_univ (mem_univ w) (Real.contDiff_exp.comp c).contDiffOn
    (S_smooth.inv fun w => (S_pos _ _).ne').contDiffOn h.two (exp_e_Bd h) (inv_S_Bd h)

lemma Gf_lower {M : ℝ} {w : Wv P V} (h : Adm M w) : (M ^ 5)⁻¹ ≤ Gf w := by
  have hM : 2 ≤ M := h.two
  have M0 : 0 < M := by linarith
  have eb : ‖w.1.1.1 * ⟪w.1.2, w.2⟫‖ ≤ Real.log M := by
    rw [norm_mul]
    refine le_trans ?_ h.bx
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  have e1 : M⁻¹ ≤ Real.exp (w.1.1.1 * ⟪w.1.2, w.2⟫) := by
    rw [← Real.exp_log M0, ← Real.exp_neg, Real.exp_le_exp]
    rw [Real.norm_eq_abs] at eb
    exact (abs_le.1 eb).1
  have e2 : (M ^ 4)⁻¹ ≤ (S w.1.1 w.2)⁻¹ := inv_anti₀ (S_pos _ _) (S_bounds h).2
  rw [pow_succ' M 4, mul_inv]
  exact mul_le_mul e1 e2 (inv_nonneg.2 (pow_nonneg M0.le _)) (Real.exp_pos _).le

/-! ### the derivatives in the labels, as operators on `L²` -/

/-- `h ↦ ⟨h(·), y⟩` -/
def Mh (P : Measure Ω) [IsProbabilityMeasure P] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Lp V ⊤ P →L[ℝ] Lp V 2 P →L[ℝ] Lp ℝ 2 P :=
  ((ip V).flip).holderL P ⊤ 2 2

lemma norm_Mh : ‖Mh P V‖ ≤ 1 :=
  (((ip V).flip).norm_holderL_le).trans (by rw [ContinuousLinearMap.opNorm_flip]; exact norm_ip)

lemma coe_Mh (y : V) (h : Lp V 2 P) : Mh P V (constV P V y) h =ᵐ[P] fun w => ⟪h w, y⟫ := by
  have c := ((ip V).flip).coeFn_holder (r := 2) (constV P V y) h
  refine c.trans ?_
  filter_upwards [coe_constV (P := P) y] with w hw
  rw [hw]
  rfl

def BS (w : Wv P V) : Lp ℝ 2 P →L[ℝ] ℝ := -(Lam P (expL P (exw w)))

def CS (w : Wv P V) : Lp V 2 P →L[ℝ] ℝ :=
  (Lam P (expL P (exw w))).comp (pb w • Mh P V (constV P V (py w)))

def BG (w : Wv P V) : Lp ℝ 2 P →L[ℝ] ℝ := -((Gf w * (S w.1.1 w.2)⁻¹) • BS w)

def CG (w : Wv P V) : Lp V 2 P →L[ℝ] ℝ := -((Gf w * (S w.1.1 w.2)⁻¹) • CS w)

/-- a direction in the labels -/
def dirv (h : Lp V ⊤ P) (k : Lp ℝ ⊤ P) : Wv P V := (((0, h, k), 0), 0)

lemma dS (w : Wv P V) (h : Lp V ⊤ P) (k : Lp ℝ ⊤ P) :
    fderiv ℝ (fun w => S w.1.1 w.2) w (dirv h k)
      = CS w (incl P V h) + BS w (incl P ℝ k) := by
  have line : HasDerivAt (fun s : ℝ => w + s • dirv h k) (dirv h k) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (dirv h k)).const_add w
    rwa [one_smul] at this
  have d1 : HasDerivAt (fun s : ℝ => S (w + s • dirv h k).1.1 (w + s • dirv h k).2)
      (fderiv ℝ (fun w => S w.1.1 w.2) w (dirv h k)) 0 := by
    have c : HasFDerivAt (fun w : Wv P V => S w.1.1 w.2)
        (fderiv ℝ (fun w : Wv P V => S w.1.1 w.2) w) (w + (0 : ℝ) • dirv h k) := by
      rw [zero_smul, add_zero]
      exact (S_smooth.differentiable (by simp) w).hasFDerivAt
    exact c.comp_hasDerivAt 0 line
  set k' : Lp ℝ ⊤ P := pb w • Hm P V h (constV P V (py w)) - k with hk'
  have ex_line : ∀ s : ℝ, exw (w + s • dirv h k) = exw w + s • k' := by
    intro s
    have b1 : pb (w + s • dirv h k) = pb w := by
      rw [map_add, map_smul]
      change pb w + s • (0 : ℝ) = pb w
      rw [smul_zero, add_zero]
    have y1 : py (w + s • dirv h k) = py w := by
      rw [map_add, map_smul]
      change py w + s • (0 : V) = py w
      rw [smul_zero, add_zero]
    have y2 : pcy (w + s • dirv h k) = pcy w := by
      change constV P V (py (w + s • dirv h k)) = constV P V (py w)
      rw [y1]
    have Y1 : pY (w + s • dirv h k) = pY w + s • h := by rw [map_add, map_smul]; rfl
    have v1 : pv (w + s • dirv h k) = pv w + s • k := by rw [map_add, map_smul]; rfl
    have y3 : pcy w = constV P V (py w) := rfl
    rw [exw, exw, tri, tri, b1, y2, Y1, v1, y3, hk', map_add, map_smul, add_apply, smul_apply,
      smul_add, smul_comm (pb w) s, smul_sub]
    abel
  have d2 : HasDerivAt (fun s : ℝ => intL P (expL P (exw w + s • k')))
      (intL P (evB P (Nem P (fderiv ℝ Real.exp) (exw w)) k')) 0 := by
    set R := ‖exw w‖ + 1 with hR
    have mem : exw w ∈ ball (0 : Lp ℝ ⊤ P) R := by rw [mem_ball_zero_iff]; linarith
    have b0 : ∀ x ∈ ball (0 : ℝ) R, ‖Real.exp x‖ ≤ Real.exp R := fun x hx => by
      have h := bd_exp_ball R 0 x hx
      rwa [norm_iteratedFDeriv_zero] at h
    have b1 : ∀ x ∈ ball (0 : ℝ) R, ‖fderiv ℝ Real.exp x‖ ≤ Real.exp R := fun x hx => by
      have h := bd_exp_ball R 1 x hx
      rwa [norm_iteratedFDeriv_one] at h
    have b2 : ∀ x ∈ ball (0 : ℝ) R, ‖fderiv ℝ (fderiv ℝ Real.exp) x‖ ≤ Real.exp R := fun x hx => by
      have h := bd_exp_ball R 2 x hx
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
    have d := hasFDerivAt_Nem (P := P) (fi := Real.exp) (s := ball (0 : ℝ) R)
      (O := ball (0 : Lp ℝ ⊤ P) R) Real.contDiff_exp.contDiffOn isOpen_ball (convex_ball 0 R)
      isOpen_ball (fun f hf => ae_mem_ball0 hf) b0 b1 b2 mem
    have l : HasDerivAt (fun s : ℝ => exw w + s • k') k' 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const k').const_add (exw w)
      rwa [one_smul] at this
    have d' : HasFDerivAt (expL P) (evB P (Nem P (fderiv ℝ Real.exp) (exw w)))
        (exw w + (0 : ℝ) • k') := by
      rw [zero_smul, add_zero]; exact d
    exact (intL P).hasFDerivAt.comp_hasDerivAt 0 (d'.comp_hasDerivAt 0 l)
  have e : (fun s : ℝ => S (w + s • dirv h k).1.1 (w + s • dirv h k).2)
      = fun s : ℝ => intL P (expL P (exw w + s • k')) := by
    funext s
    change intL P (expL P (exw (w + s • dirv h k))) = _
    rw [ex_line]
  rw [e] at d1
  rw [d1.unique d2]
  have val : intL P (evB P (Nem P (fderiv ℝ Real.exp) (exw w)) k')
      = Lam P (expL P (exw w)) (incl P ℝ k') := by
    rw [intL_apply, Lam_apply]
    refine integral_congr_ae ?_
    set R := ‖exw w‖ + 1 with hR
    have mem : exw w ∈ ball (0 : Lp ℝ ⊤ P) R := by rw [mem_ball_zero_iff]; linarith
    have b1 : ∀ x ∈ ball (0 : ℝ) R, ‖fderiv ℝ Real.exp x‖ ≤ Real.exp R := fun x hx => by
      have h := bd_exp_ball R 1 x hx
      rwa [norm_iteratedFDeriv_one] at h
    have cN := coe_Nem (P := P) (fi := fderiv ℝ Real.exp) (s := ball (0 : ℝ) R)
      (O := ball (0 : Lp ℝ ⊤ P) R)
      (Real.contDiff_exp.continuous_fderiv (n := ∞) (by simp)).continuousOn isOpen_ball
      (fun f hf => ae_mem_ball0 hf) b1 mem
    filter_upwards [coe_evB (Nem P (fderiv ℝ Real.exp) (exw w)) k', cN, coe_expL (exw w),
      coe_incl k'] with a h1 h2 h3 h4
    rw [h1, h2, h3, h4, (Real.hasDerivAt_exp _).hasFDerivAt.fderiv]
    simp [mul_comm]
  have inc : incl P ℝ k' = pb w • Mh P V (constV P V (py w)) (incl P V h) - incl P ℝ k := by
    rw [hk', map_sub, map_smul]
    congr 2
    refine Lp.ext ?_
    filter_upwards [coe_incl (Hm P V h (constV P V (py w))), coe_Hm h (constV P V (py w)),
      coe_constV (P := P) (py w), coe_Mh (P := P) (py w) (incl P V h), coe_incl h]
      with a h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
  rw [val, inc, map_sub, CS, BS, ContinuousLinearMap.comp_apply, neg_apply,
    smul_apply, sub_eq_add_neg]

lemma dG (w : Wv P V) (h : Lp V ⊤ P) (k : Lp ℝ ⊤ P) :
    fderiv ℝ Gf w (dirv h k) = CG w (incl P V h) + BG w (incl P ℝ k) := by
  have line : HasDerivAt (fun s : ℝ => w + s • dirv h k) (dirv h k) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (dirv h k)).const_add w
    rwa [one_smul] at this
  have d1 : HasDerivAt (fun s : ℝ => Gf (w + s • dirv h k)) (fderiv ℝ Gf w (dirv h k)) 0 := by
    have c : HasFDerivAt (Gf : Wv P V → ℝ) (fderiv ℝ Gf w) (w + (0 : ℝ) • dirv h k) := by
      rw [zero_smul, add_zero]
      exact (Gf_smooth.differentiable (by simp) w).hasFDerivAt
    exact c.comp_hasDerivAt 0 line
  have dS' : HasDerivAt (fun s : ℝ => S (w + s • dirv h k).1.1 (w + s • dirv h k).2)
      (CS w (incl P V h) + BS w (incl P ℝ k)) 0 := by
    have c : HasFDerivAt (fun w : Wv P V => S w.1.1 w.2)
        (fderiv ℝ (fun w : Wv P V => S w.1.1 w.2) w) (w + (0 : ℝ) • dirv h k) := by
      rw [zero_smul, add_zero]
      exact (S_smooth.differentiable (by simp) w).hasFDerivAt
    have := c.comp_hasDerivAt 0 line
    rwa [dS] at this
  have S0 : S (w + (0 : ℝ) • dirv h k).1.1 (w + (0 : ℝ) • dirv h k).2 = S w.1.1 w.2 := by
    rw [zero_smul, add_zero]
  have inv := dS'.inv (S0 ▸ (S_pos _ _).ne')
  have e : (fun s : ℝ => Gf (w + s • dirv h k)) = fun s : ℝ =>
      Real.exp (w.1.1.1 * ⟪w.1.2, w.2⟫) * (S (w + s • dirv h k).1.1 (w + s • dirv h k).2)⁻¹ := by
    funext s
    have f1 : (w + s • dirv h k).1.1.1 = w.1.1.1 := by
      change w.1.1.1 + s • (0 : ℝ) = w.1.1.1
      rw [smul_zero, add_zero]
    have f2 : (w + s • dirv h k).1.2 = w.1.2 := by
      change w.1.2 + s • (0 : V) = w.1.2
      rw [smul_zero, add_zero]
    have f3 : (w + s • dirv h k).2 = w.2 := by
      change w.2 + s • (0 : V) = w.2
      rw [smul_zero, add_zero]
    unfold Gf
    rw [f1, f2, f3]
  rw [e] at d1
  have d2 := inv.const_mul (Real.exp (w.1.1.1 * ⟪w.1.2, w.2⟫))
  rw [d1.unique d2, S0, CG, BG, neg_apply, neg_apply,
    smul_apply, smul_apply, Gf, smul_eq_mul, smul_eq_mul]
  have s0 := (S_pos w.1.1 w.2).ne'
  field_simp
  ring

/-! ### smoothness and bounds of the operator-valued functions -/

lemma LamE_smooth : ContDiff ℝ ∞ fun w : Wv P V => Lam P (expL P (exw w)) :=
  (Lam P).contDiff.comp (expL_smooth.comp exw_smooth)

lemma BS_smooth : ContDiff ℝ ∞ (BS : Wv P V → _) := LamE_smooth.neg

lemma CS_smooth : ContDiff ℝ ∞ (CS : Wv P V → _) := by
  have h : ContDiff ℝ ∞ fun w : Wv P V => pb w • Mh P V (constV P V (py w)) :=
    (pb (P := P) (V := V)).contDiff.smul ((Mh P V).contDiff.comp ((constV P V).contDiff.comp (py (P := P) (V := V)).contDiff))
  exact LamE_smooth.clm_comp h

lemma coefG_smooth : ContDiff ℝ ∞ fun w : Wv P V => Gf w * (S w.1.1 w.2)⁻¹ :=
  Gf_smooth.mul (S_smooth.inv fun w => (S_pos _ _).ne')

lemma BG_smooth : ContDiff ℝ ∞ (BG : Wv P V → _) :=
  ((coefG_smooth (P := P) (V := V)).smul (BS_smooth (P := P) (V := V))).neg

lemma CG_smooth : ContDiff ℝ ∞ (CG : Wv P V → _) :=
  ((coefG_smooth (P := P) (V := V)).smul (CS_smooth (P := P) (V := V))).neg

def KLam : ℕ → ℕ := fun n => Kcomp Kexp Kex n + 1

lemma norm_incl_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Lp F ⊤ P) :
    ‖incl P F f‖ ≤ ‖f‖ := by
  have h : ∀ᵐ a ∂P, ‖incl P F f a‖ ≤ ‖f‖ := by
    filter_upwards [coe_incl f, ae_le_norm f] with a h1 h2
    rw [h1]; exact h2
  have := Lp.norm_le_of_ae_bound (f := incl P F f) (norm_nonneg f) h
  have one : measureUnivNNReal P = 1 := by simp [measureUnivNNReal]
  rw [one] at this
  simpa using this

lemma norm_Lam : ‖Lam P‖ ≤ 1 := by
  refine (Lam P).opNorm_le_bound zero_le_one fun f => ?_
  rw [one_mul]
  refine le_trans ?_ (norm_incl_le f)
  exact (innerSL_apply_norm ℝ (incl P ℝ f)).le

lemma LamE_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) :
    Bd KLam M (fun w : Wv P V => Lam P (expL P (exw w))) w := by
  have hM : 2 ≤ M := h.two
  set R := Real.log M + 3 with hR
  set s : Set (Wv P V) := exw ⁻¹' ball 0 R with hs
  have os : IsOpen s := isOpen_ball.preimage exw_smooth.continuous
  have ws : w ∈ s := exw_mem h
  have c := expL_smooth_ball (P := P) R
  have bexp : Bd Kexp M (expL P) (exw w) := fun n => (c.2 _ ws n).trans (exp_bound_M hM)
  have b1 := Bd_comp (g := expL P) (f := exw) (t := ball 0 R) (s := s) isOpen_ball os ws c.1
    exw_smooth.contDiffOn (fun _ h => h) hM bexp (exw_Bd h)
  have c1 : ContDiffOn ℝ ∞ (fun w : Wv P V => expL P (exw w)) s :=
    (expL_smooth.comp exw_smooth).contDiffOn
  exact Bd_clm_comp (Lam P) os ws c1 hM (norm_Lam.trans (by linarith)) b1

def KBS : ℕ → ℕ := KLam

def KMhy : ℕ → ℕ := Kmul (fun _ => 1) (fun _ => 1)

def KCS : ℕ → ℕ := Kmul KLam KMhy

lemma BS_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) : Bd KBS M BS w := Bd_neg (LamE_Bd h)

lemma CS_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) : Bd KCS M CS w := by
  have hM : 2 ≤ M := h.two
  have hM1 : 1 ≤ M := by linarith
  have bb : Bd (fun _ => 1) M (pb (P := P) (V := V)) w :=
    Bd_clm (pb (P := P) (V := V)) hM1 ((norm_le_one_of _ norm_pb).trans hM1) h.b
  set my : Wv P V →L[ℝ] (Lp V 2 P →L[ℝ] Lp ℝ 2 P) := (Mh P V).comp ((constV P V).comp (py (P := P) (V := V)))
    with hmy
  have nmy : ∀ x, ‖my x‖ ≤ ‖x‖ := by
    intro x
    refine ((Mh P V).le_opNorm _).trans ?_
    refine (mul_le_mul norm_Mh ((norm_constV_le _).trans (norm_py x)) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have bmy : Bd (fun _ => 1) M (my : Wv P V → _) w := by
    refine Bd_clm my hM1 ((norm_le_one_of _ nmy).trans hM1) ?_
    refine ((Mh P V).le_opNorm _).trans ?_
    exact (mul_le_mul norm_Mh ((norm_constV_le _).trans h.y) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have b1 := Bd_bilin (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] (Lp V 2 P →L[ℝ] Lp ℝ 2 P) →L[ℝ] (Lp V 2 P →L[ℝ] Lp ℝ 2 P))
    ContinuousLinearMap.opNorm_lsmul_le isOpen_univ (mem_univ w) (pb (P := P) (V := V)).contDiff.contDiffOn
    my.contDiff.contDiffOn hM bb bmy
  have c1 : ContDiffOn ℝ ∞ (fun w : Wv P V => pb w • my w) univ :=
    (pb (P := P) (V := V)).contDiff.contDiffOn.smul my.contDiff.contDiffOn
  exact Bd_bilin (ContinuousLinearMap.compL ℝ (Lp V 2 P) (Lp ℝ 2 P) ℝ)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) isOpen_univ (mem_univ w) LamE_smooth.contDiffOn c1
    hM (LamE_Bd h) b1

def Kco : ℕ → ℕ := Kmul KG (Kcomp Kinv KS)

lemma coefG_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) :
    Bd Kco M (fun w : Wv P V => Gf w * (S w.1.1 w.2)⁻¹) w :=
  Bd_bilin (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) isOpen_univ
    (mem_univ w) Gf_smooth.contDiffOn (S_smooth.inv fun w => (S_pos _ _).ne').contDiffOn h.two
    (Gf_Bd h) (inv_S_Bd h)

def KBG : ℕ → ℕ := Kmul Kco KBS
def KCG : ℕ → ℕ := Kmul Kco KCS

lemma BG_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) : Bd KBG M BG w :=
  Bd_neg (Bd_bilin (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le
    isOpen_univ (mem_univ w) coefG_smooth.contDiffOn BS_smooth.contDiffOn h.two (coefG_Bd h)
    (BS_Bd h))

lemma CG_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) : Bd KCG M CG w :=
  Bd_neg (Bd_bilin (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le
    isOpen_univ (mem_univ w) coefG_smooth.contDiffOn CS_smooth.contDiffOn h.two (coefG_Bd h)
    (CS_Bd h))

end SGF.Pot
