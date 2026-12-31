module
public import Mathlib
public import SinkhornGradientFlow.Independent.PotentialOps

/-!
# The two partition functions `U` of the forward problem and of the self problem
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
  [MeasurableSpace V] [BorelSpace V]

/-- everything the fixed point needs to know about a partition function `U(b, Y, v, x)` -/
structure Kern (d : Data P V) where
  U : Z P V × V → ℝ
  BU : Z P V × V → Lp ℝ 2 P →L[ℝ] ℝ
  CU : Z P V × V → Lp V 2 P →L[ℝ] ℝ
  U_smooth : ContDiffOn ℝ ∞ U d.dom
  BU_smooth : ContDiffOn ℝ ∞ BU d.dom
  CU_smooth : ContDiffOn ℝ ∞ CU d.dom
  K : ℕ → ℕ
  m : ℕ
  U_bd : ∀ u ∈ d.dom, Bd K d.M U u
  BU_bd : ∀ u ∈ d.dom, Bd K d.M BU u
  CU_bd : ∀ u ∈ d.dom, Bd K d.M CU u
  low : ∀ u ∈ d.dom, (d.M ^ m)⁻¹ ≤ U u
  dU : ∀ u ∈ d.dom, ∀ (h : Lp V ⊤ P) (k : Lp ℝ ⊤ P),
    fderiv ℝ U u ((0, h, k), 0) = CU u (incl P V h) + BU u (incl P ℝ k)
  U0 : ∀ u ∈ d.dom, u.1.1 = 0 → U u = U (u.1, 0)
  BU0 : ∀ u ∈ d.dom, u.1.1 = 0 → BU u = BU (u.1, 0)

/-! ### the pairing of a bounded covector field with a square integrable field -/

def intL2 (P : Measure Ω) [IsProbabilityMeasure P] : Lp ℝ 2 P →L[ℝ] ℝ :=
  ip (Lp ℝ 2 P) (Lp.const 2 P (1 : ℝ))

lemma intL2_apply (f : Lp ℝ 2 P) : intL2 P f = ∫ w, f w ∂P := by
  change ⟪Lp.const 2 P (1 : ℝ), f⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (p := 2) (μ := P) (1 : ℝ)] with w hw
  rw [hw]
  simp

lemma norm_intL2 : ‖intL2 P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  change ‖⟪Lp.const 2 P (1 : ℝ), f⟫‖ ≤ 1 * ‖f‖
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 : ‖Lp.const 2 P (1 : ℝ)‖ ≤ 1 := by
    have h := Lp.norm_le_of_ae_bound (p := 2) (μ := P) (f := Lp.const 2 P (1 : ℝ)) zero_le_one (by
      filter_upwards [Lp.coeFn_const (p := 2) (μ := P) (1 : ℝ)] with w hw
      rw [hw]; simp)
    have one : measureUnivNNReal P = 1 := by simp [measureUnivNNReal]
    rw [one] at h
    simpa using h
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

abbrev cov (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

def Pair (P : Measure Ω) [IsProbabilityMeasure P] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Lp (cov V) ⊤ P →L[ℝ] Lp V 2 P →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (Lp V 2 P) (Lp ℝ 2 P) ℝ (intL2 P)).comp
    ((ContinuousLinearMap.id ℝ (cov V)).holderL P ⊤ 2 2)

lemma Pair_apply (A : Lp (cov V) ⊤ P) (h : Lp V 2 P) : Pair P V A h = ∫ w, A w (h w) ∂P := by
  change intL2 P ((ContinuousLinearMap.id ℝ (cov V)).holder 2 A h) = _
  rw [intL2_apply]
  exact integral_congr_ae ((ContinuousLinearMap.id ℝ (cov V)).coeFn_holder (r := 2) A h)

lemma norm_Pair : ‖Pair P V‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  change ‖intL2 P ((ContinuousLinearMap.id ℝ (cov V)).holderL P ⊤ 2 2 A h)‖ ≤ _
  refine ((intL2 P).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    norm_intL2).trans ?_)
  refine (((ContinuousLinearMap.id ℝ (cov V)).holderL P ⊤ 2 2).le_opNorm₂ _ _).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ?_) (norm_nonneg _)
  exact ((ContinuousLinearMap.id ℝ (cov V)).norm_holderL_le).trans ContinuousLinearMap.norm_id_le

lemma coe_Nem_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {O : Set (Lp E ⊤ P)} {fi : E → ℝ} (hfi : ContDiff ℝ ∞ fi) (os : IsOpen s)
    (hm : ∀ f ∈ O, ∀ᵐ w ∂P, f w ∈ s) {C : ℝ} (hC : ∀ x ∈ s, ‖fderiv ℝ fi x‖ ≤ C)
    {f : Lp E ⊤ P} (hf : f ∈ O) : Nem P (fderiv ℝ fi) f =ᵐ[P] fun w => fderiv ℝ fi (f w) :=
  coe_Nem (hfi.continuous_fderiv (by simp)).continuousOn os hm hC hf

lemma BG_zero (u : Z P V × V) (y : V) (h0 : u.1.1 = 0) :
    BG ((u, y) : Wv P V) = BG (((u.1, 0), y) : Wv P V) := by
  have g : Gf ((u, y) : Wv P V) = Gf (((u.1, 0), y) : Wv P V) := by
    simp only [Gf, h0, zero_mul]
  unfold BG
  rw [g]
  rfl

/-! ### forward problem -/

section cross

variable (d : Data P V) (p : Measure V) [IsProbabilityMeasure p] {a C₁ : ℝ}

def Mo (a C₁ : ℝ) : ℝ := Real.exp (((5 : ℕ) : ℝ) ^ 2 / (4 * a)) * C₁

lemma Mo_pos (ha : 0 < a) (hp : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p)
    (hC : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p ≤ C₁) : 0 < Mo a C₁ := by
  refine mul_pos (Real.exp_pos _) (lt_of_lt_of_le ?_ hC)
  exact integral_exp_pos hp

/-- a lower bound for a negative exponential moment -/
lemma neg_moment (ha : 0 < a) (hp : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p)
    (hC : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p ≤ C₁) :
    Integrable (fun y => (Real.exp ‖y‖ ^ 5)⁻¹) p ∧
      (Mo a C₁)⁻¹ ≤ ∫ y, (Real.exp ‖y‖ ^ 5)⁻¹ ∂p := by
  have i : Integrable (fun y => (Real.exp ‖y‖ ^ 5)⁻¹) p := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_exp (norm_nonneg _)))
  refine ⟨i, ?_⟩
  have m5 := exp_moment ha hp hC 5
  have M0 := Mo_pos p ha hp hC
  have m2 : ∫ y, Real.exp ‖y‖ ^ 5 ∂p ≤ Mo a C₁ := m5.2
  set t := (Mo a C₁)⁻¹ with ht
  have pt : ∀ y : V, 2 * t - t ^ 2 * Real.exp ‖y‖ ^ 5 ≤ (Real.exp ‖y‖ ^ 5)⁻¹ := by
    intro y
    set e := Real.exp ‖y‖ ^ 5 with he
    have e0 : 0 < e := by positivity
    have : 0 ≤ (1 - t * e) ^ 2 / e := by positivity
    have eq : (1 - t * e) ^ 2 / e = e⁻¹ - (2 * t - t ^ 2 * e) := by
      field_simp
      ring
    linarith
  have h := integral_mono ((integrable_const (2 * t)).sub (m5.1.const_mul (t ^ 2))) i pt
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const (2 * t)) (m5.1.const_mul (t ^ 2)), integral_const,
    probReal_univ, one_smul, integral_const_mul] at h
  refine le_trans ?_ h
  have t0 : 0 ≤ t := (inv_pos.2 M0).le
  have : t ^ 2 * ∫ y, Real.exp ‖y‖ ^ 5 ∂p ≤ t := by
    refine (mul_le_mul_of_nonneg_left m2 (sq_nonneg _)).trans_eq ?_
    rw [ht]
    field_simp
  linarith

/-- the forward partition function `∫ G dp` -/
def kerCross (ha : 0 < a) (hp : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p)
    (hC : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p ≤ C₁) : Kern d :=
  have hG : ∀ u ∈ d.dom, ∀ y, Bd KG ((d.L + 3) * Real.exp ‖y‖) Gf ((u, y) : Wv P V) :=
    fun _ h y => Gf_Bd (d.adm_cross h y)
  have hB : ∀ u ∈ d.dom, ∀ y, Bd KBG ((d.L + 3) * Real.exp ‖y‖) BG ((u, y) : Wv P V) :=
    fun _ h y => BG_Bd (d.adm_cross h y)
  have hCC : ∀ u ∈ d.dom, ∀ y, Bd KCG ((d.L + 3) * Real.exp ‖y‖) CG ((u, y) : Wv P V) :=
    fun _ h y => CG_Bd (d.adm_cross h y)
  have iG := Icross_bound (p := p) d ha hp hC (Gf_smooth (P := P) (V := V)) hG
  have iB := Icross_bound (p := p) d ha hp hC (BG_smooth (P := P) (V := V)) hB
  have iC := Icross_bound (p := p) d ha hp hC (CG_smooth (P := P) (V := V)) hCC
  have one : ∀ n, d.M ^ Kint a C₁ KG n ≤ d.M ^ (Kint a C₁ KG n + Kint a C₁ KBG n
      + Kint a C₁ KCG n) := fun n =>
    pow_le_pow_right₀ (by linarith [d.two_le_M]) (by omega)
  have two : ∀ n, d.M ^ Kint a C₁ KBG n ≤ d.M ^ (Kint a C₁ KG n + Kint a C₁ KBG n
      + Kint a C₁ KCG n) := fun n =>
    pow_le_pow_right₀ (by linarith [d.two_le_M]) (by omega)
  have three : ∀ n, d.M ^ Kint a C₁ KCG n ≤ d.M ^ (Kint a C₁ KG n + Kint a C₁ KBG n
      + Kint a C₁ KCG n) := fun n =>
    pow_le_pow_right₀ (by linarith [d.two_le_M]) (by omega)
  { U := Icross p Gf
    BU := Icross p BG
    CU := Icross p CG
    U_smooth := iG.1
    BU_smooth := iB.1
    CU_smooth := iC.1
    K := fun n => Kint a C₁ KG n + Kint a C₁ KBG n + Kint a C₁ KCG n
    m := 5 + ⌈Mo a C₁⌉₊
    U_bd := fun u h n => (iG.2 u h n).trans (one n)
    BU_bd := fun u h n => (iB.2 u h n).trans (two n)
    CU_bd := fun u h n => (iC.2 u h n).trans (three n)
    low := fun u h => by
      have L1 := d.one_le
      have M2 := d.two_le_M
      have M0 : 0 < d.M := by linarith
      have nm := neg_moment p ha hp hC
      have iU : Integrable (fun y => Gf ((u, y) : Wv P V)) p := by
        refine (((exp_moment ha hp hC (KG 0)).1).const_mul ((d.L + 3) ^ KG 0)).mono'
          ((Gf_smooth (P := P) (V := V)).continuous.comp
            (by fun_prop : Continuous fun y : V => (u, y))).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        have h0 := hG u h y 0
        rwa [norm_iteratedFDeriv_zero, mul_pow] at h0
      have pt : ∀ y : V, (d.M ^ 5)⁻¹ * (Real.exp ‖y‖ ^ 5)⁻¹ ≤ Gf ((u, y) : Wv P V) := by
        intro y
        refine le_trans ?_ (Gf_lower (d.adm_cross h y))
        rw [mul_pow, mul_inv]
        refine mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos (by linarith) _)
          (pow_le_pow_left₀ (by linarith) (by unfold Data.M; linarith) _)) (by positivity)
      have le := integral_mono (nm.1.const_mul ((d.M ^ 5)⁻¹)) iU pt
      rw [integral_const_mul] at le
      refine le_trans ?_ le
      rw [pow_add, mul_inv]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ nm.2) (inv_nonneg.2 (pow_nonneg M0.le _))
      exact inv_anti₀ (Mo_pos p ha hp hC) ((Nat.le_ceil _).trans (nat_le_pow M2 _))
    dU := fun u h g k => by
      have f := Icross_fderiv (p := p) d ha hp hC (Gf_smooth (P := P) (V := V)) hG h g k
      have intg : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : Wv P V → X)
          (K : ℕ → ℕ), Continuous F → (∀ u ∈ d.dom, ∀ y, Bd K ((d.L + 3) * Real.exp ‖y‖) F (u, y))
          → Integrable (fun y => F (u, y)) p := by
        intro X _ _ F K cF bF
        have : ProperSpace V := FiniteDimensional.proper ℝ V
        have : SecondCountableTopology V := secondCountable_of_proper
        have : SecondCountableTopologyEither V X := secondCountableTopologyEither_of_left _ _
        refine (((exp_moment ha hp hC (K 0)).1).const_mul ((d.L + 3) ^ K 0)).mono'
          (cF.comp (by fun_prop : Continuous fun y : V => (u, y))).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        have h0 := bF u h y 0
        rwa [norm_iteratedFDeriv_zero, mul_pow] at h0
      have iB' := intg BG KBG (BG_smooth (P := P) (V := V)).continuous hB
      have iC' := intg CG KCG (CG_smooth (P := P) (V := V)).continuous hCC
      change fderiv ℝ (Icross p Gf) u ((0, g, k), 0)
        = (∫ y, CG (u, y) ∂p) (incl P V g) + (∫ y, BG (u, y) ∂p) (incl P ℝ k)
      rw [f.2, ContinuousLinearMap.integral_apply iC', ContinuousLinearMap.integral_apply iB',
        ← integral_add (iC'.apply_continuousLinearMap _) (iB'.apply_continuousLinearMap _)]
      exact integral_congr_ae (Eventually.of_forall fun y => dG _ g k)
    U0 := fun u _ h0 => by
      unfold Icross
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [Gf, h0, zero_mul]
    BU0 := fun u _ h0 => by
      unfold Icross
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact BG_zero u y h0 }

end cross

/-! ### self problem -/

section self

variable (d : Data P V)

/-- the derivative of `G` in the integration variable -/
def Gy (w : Wv P V) : cov V :=
  (fderiv ℝ (Gf : Wv P V → ℝ) w).comp (ContinuousLinearMap.inr ℝ (Z P V × V) V)

def preL (P : Measure Ω) [IsProbabilityMeasure P] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : (Wv P V →L[ℝ] ℝ) →L[ℝ] cov V :=
  (ContinuousLinearMap.compL ℝ V (Wv P V) ℝ).flip (ContinuousLinearMap.inr ℝ (Z P V × V) V)

lemma Gy_eq : (Gy : Wv P V → cov V) = fun w => preL P V (fderiv ℝ Gf w) := rfl

lemma norm_preL : ‖preL P V‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  rw [one_mul]
  change ‖A.comp (ContinuousLinearMap.inr ℝ (Z P V × V) V)‖ ≤ ‖A‖
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact inr_norm

lemma Gy_smooth : ContDiff ℝ ∞ (Gy : Wv P V → cov V) := by
  rw [Gy_eq]
  exact (preL P V).contDiff.comp (contDiff_infty_iff_fderiv.1 Gf_smooth).2

def KGy : ℕ → ℕ := fun n => KG (n + 1) + 1

lemma Gy_Bd {M : ℝ} {w : Wv P V} (h : Adm M w) : Bd KGy M Gy w := by
  have hM : 2 ≤ M := h.two
  rw [Gy_eq]
  have b := Bd_fderiv (Gf_Bd h)
  exact Bd_clm_comp (preL P V) isOpen_univ (mem_univ w)
    (contDiff_infty_iff_fderiv.1 Gf_smooth).2.contDiffOn hM (norm_preL.trans (by linarith)) b

/-- smoothness and bounds after composing with the labels and integrating -/
lemma self_int {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Wv P V → X} {K : ℕ → ℕ} (hF : ContDiff ℝ ∞ F)
    (hb : ∀ {M : ℝ} {w : Wv P V}, Adm M w → Bd K M F w) :
    ContDiffOn ℝ ∞ (fun u => Nem P F (packL P AY u)) d.dom ∧
      (∀ u ∈ d.dom, Bd K d.M (fun u => Nem P F (packL P AY u)) u) ∧
      ContDiffOn ℝ ∞ (fun u => intX P X (Nem P F (packL P AY u))) d.dom ∧
      (∀ u ∈ d.dom, Bd (fun n => K n + 1) d.M (fun u => intX P X (Nem P F (packL P AY u))) u) ∧
      ∀ u ∈ d.dom, Nem P F (packL P AY u) =ᵐ[P] fun w => F (u, u.1.2.1 w) := by
  have M2 := d.two_le_M
  have M0 : 0 < d.M := by linarith
  have bd : ∀ w ∈ d.domW, Bd K d.M F w := by
    intro w hw
    have h := hb (d.adm_self hw.1 (y := w.2) (by rw [← mem_ball_zero_iff]; exact hw.2))
    rwa [pow_one] at h
  have N := Nem_Bd (P := P) (s := d.domW) d.isOpen_domW d.convex_domW (O := d.labW) d.isOpen_labW
    (fun f hf => d.mem_of_labW hf) (fi := F) (K := K) (M := d.M) hF.contDiffOn M0.le bd
  have mt : MapsTo (packL P AY) d.dom d.labW := fun u hu => d.pack_mem hu
  have c1 : ContDiffOn ℝ ∞ (fun u => Nem P F (packL P AY u)) d.dom :=
    N.1.comp (packL P (AY (P := P) (V := V))).contDiff.contDiffOn mt
  have b1 : ∀ u ∈ d.dom, Bd K d.M (fun u => Nem P F (packL P AY u)) u := by
    intro u hu n
    have h := norm_iFD_affine (packL P (AY : Z P V × V →L[ℝ] Lp V ⊤ P))
      (norm_packL_le _ norm_AY) 0 (f := Nem P F) (s := d.labW) d.isOpen_labW N.1 (a := u)
      (by rw [add_zero]; exact mt hu) n
    simp only [add_zero] at h
    exact h.trans (N.2 _ (mt hu) n)
  refine ⟨c1, b1, (intX P X).contDiff.comp_contDiffOn c1, fun u hu => ?_, fun u hu => ?_⟩
  · exact Bd_clm_comp (intX P X) d.isOpen_dom hu c1 M2 (norm_intX.trans (by linarith)) (b1 u hu)
  · have h0 : ∀ x ∈ d.domW, ‖F x‖ ≤ d.M ^ K 0 := fun x hx => by
      have h := bd x hx 0
      rwa [norm_iteratedFDeriv_zero] at h
    have c := coe_Nem (P := P) (fi := F) (s := d.domW) (O := d.labW) hF.continuous.continuousOn
      d.isOpen_domW (fun f hf => d.mem_of_labW hf) h0 (mt hu)
    filter_upwards [c, coe_packL (P := P) AY u] with w h1 h2
    rw [h1, h2]
    rfl

/-- the self partition function `E G(·, Y)` -/
def kerSelf : Kern d :=
  have iG := self_int (X := ℝ) d (F := Gf) (K := KG) Gf_smooth Gf_Bd
  have iB := self_int d (F := BG) (K := KBG) BG_smooth BG_Bd
  have iC := self_int d (F := CG) (K := KCG) CG_smooth CG_Bd
  have iY := self_int d (F := Gy) (K := KGy) Gy_smooth Gy_Bd
  have M2 : 2 ≤ d.M := d.two_le_M
  have PY : ContDiffOn ℝ ∞ (fun u => Pair P V (Nem P Gy (packL P AY u))) d.dom :=
    (Pair P V).contDiff.comp_contDiffOn iY.1
  have BY : ∀ u ∈ d.dom, Bd (fun n => KGy n + 1) d.M
      (fun u => Pair P V (Nem P Gy (packL P AY u))) u := fun u hu =>
    Bd_clm_comp (Pair P V) d.isOpen_dom hu iY.1 M2 (norm_Pair.trans (by linarith)) (iY.2.1 u hu)
  have le : ∀ n a, a ≤ (KG n + 1) + (KBG n + 1) + ((KCG n + 1) + (KGy n + 1) + 1) →
      d.M ^ a ≤ d.M ^ ((KG n + 1) + (KBG n + 1) + ((KCG n + 1) + (KGy n + 1) + 1)) :=
    fun _ _ h => pow_le_pow_right₀ (by linarith) h
  { U := fun u => intX P ℝ (Nem P Gf (packL P AY u))
    BU := fun u => intX P _ (Nem P BG (packL P AY u))
    CU := fun u => intX P _ (Nem P CG (packL P AY u)) + Pair P V (Nem P Gy (packL P AY u))
    U_smooth := iG.2.2.1
    BU_smooth := iB.2.2.1
    CU_smooth := iC.2.2.1.add PY
    K := fun n => (KG n + 1) + (KBG n + 1) + ((KCG n + 1) + (KGy n + 1) + 1)
    m := 5
    U_bd := fun u hu n => (iG.2.2.2.1 u hu n).trans (le n _ (by dsimp only; omega))
    BU_bd := fun u hu n => (iB.2.2.2.1 u hu n).trans (le n _ (by dsimp only; omega))
    CU_bd := fun u hu => by
      have h := Bd_add (M := d.M) d.isOpen_dom hu iC.2.2.1 PY M2 (iC.2.2.2.1 u hu) (BY u hu)
      intro n
      exact (h n).trans (le n _ (by dsimp only; omega))
    low := fun u hu => by
      have M0 : 0 < d.M := by linarith
      have ae := iG.2.2.2.2 u hu
      change (d.M ^ 5)⁻¹ ≤ ∫ w, Nem P Gf (packL P AY u) w ∂P
      have : ∫ _, (d.M ^ 5)⁻¹ ∂P ≤ ∫ w, Nem P Gf (packL P AY u) w ∂P := by
        refine integral_mono_ae (integrable_const _) (integrable_top _) ?_
        filter_upwards [ae, ae_le_norm u.1.2.1] with w h1 h2
        rw [h1]
        have y : ‖u.1.2.1 w‖ < d.L + 2 := by
          have := d.norm_Y hu
          linarith
        have h := Gf_lower (d.adm_self hu y)
        rwa [pow_one] at h
      rwa [integral_const, probReal_univ, one_smul] at this
    dU := fun u hu g k => by
      have M0 : 0 < d.M := by linarith
      have mt : packL P AY u ∈ d.labW := d.pack_mem hu
      have bd : ∀ w ∈ d.domW, Bd KG d.M (Gf : Wv P V → ℝ) w := by
        intro w hw
        have h := Gf_Bd (d.adm_self hw.1 (y := w.2) (by rw [← mem_ball_zero_iff]; exact hw.2))
        rwa [pow_one] at h
      have h0 : ∀ x ∈ d.domW, ‖(Gf : Wv P V → ℝ) x‖ ≤ d.M ^ KG 0 := fun x hx => by
        have h := bd x hx 0
        rwa [norm_iteratedFDeriv_zero] at h
      have h1 : ∀ x ∈ d.domW, ‖fderiv ℝ (Gf : Wv P V → ℝ) x‖ ≤ d.M ^ KG 1 := fun x hx => by
        have h := bd x hx 1
        rwa [norm_iteratedFDeriv_one] at h
      have h2 : ∀ x ∈ d.domW, ‖fderiv ℝ (fderiv ℝ (Gf : Wv P V → ℝ)) x‖ ≤ d.M ^ KG 2 :=
        fun x hx => by
          have h := bd x hx 2
          rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
      have dN := hasFDerivAt_Nem (P := P) (fi := (Gf : Wv P V → ℝ)) (s := d.domW) (O := d.labW)
        Gf_smooth.contDiffOn d.isOpen_domW d.convex_domW d.isOpen_labW
        (fun f hf => d.mem_of_labW hf) h0 h1 h2 mt
      have dU := (intX P ℝ).hasFDerivAt.comp u (dN.comp u (packL P (AY (P := P) (V := V))).hasFDerivAt)
      change fderiv ℝ ((intX P ℝ) ∘ Nem P Gf ∘ packL P AY) u ((0, g, k), 0) = _
      rw [dU.fderiv]
      set dir : Z P V × V := ((0, g, k), 0) with hdir
      set N' := Nem P (fderiv ℝ (Gf : Wv P V → ℝ)) (packL P AY u) with hN'
      change (∫ w, evB P N' (packL P AY dir) w ∂P)
        = (intX P _ (Nem P CG (packL P AY u)) + Pair P V (Nem P Gy (packL P AY u))) (incl P V g)
          + intX P _ (Nem P BG (packL P AY u)) (incl P ℝ k)
      have cN : N' =ᵐ[P] fun w => fderiv ℝ Gf (u, u.1.2.1 w) := by
        have c := coe_Nem_fderiv (P := P) (s := d.domW) (O := d.labW) (fi := (Gf : Wv P V → ℝ))
          Gf_smooth d.isOpen_domW (fun f hf => d.mem_of_labW hf) h1 mt
        filter_upwards [c, coe_packL (P := P) AY u] with w a b
        rw [hN', a, b]
        rfl
      have aC := iC.2.2.2.2 u hu
      have aB := iB.2.2.2.2 u hu
      have aY := iY.2.2.2.2 u hu
      have iCi : Integrable (fun w => Nem P CG (packL P AY u) w) P := integrable_top _
      have iBi : Integrable (fun w => Nem P BG (packL P AY u) w) P := integrable_top _
      rw [add_apply, intX_apply, intX_apply, ContinuousLinearMap.integral_apply iCi,
        ContinuousLinearMap.integral_apply iBi, Pair_apply]
      have i1 : Integrable (fun w => Nem P CG (packL P AY u) w (incl P V g)) P :=
        iCi.apply_continuousLinearMap _
      have i2 : Integrable (fun w => Nem P BG (packL P AY u) w (incl P ℝ k)) P :=
        iBi.apply_continuousLinearMap _
      have i3 : Integrable (fun w => Nem P Gy (packL P AY u) w (incl P V g w)) P := by
        refine (Lp.memLp ((ContinuousLinearMap.id ℝ (cov V)).holder 2 (Nem P Gy (packL P AY u))
          (incl P V g))).integrable one_le_two |>.congr ?_
        exact (ContinuousLinearMap.id ℝ (cov V)).coeFn_holder (r := 2) _ _
      have i13 : Integrable (fun w => Nem P CG (packL P AY u) w (incl P V g)
          + Nem P Gy (packL P AY u) w (incl P V g w)) P := i1.add i3
      rw [← integral_add i1 i3, ← integral_add i13 i2]
      refine integral_congr_ae ?_
      filter_upwards [coe_evB N' (packL P AY dir), cN, coe_packL (P := P) AY dir, aC, aB, aY,
        coe_incl g] with w e1 e2 e3 e4 e5 e6 e7
      rw [e1, e2, e3, e4, e5, e6, e7]
      have split : ((dir, AY dir w) : Wv P V) = dirv g k
          + ContinuousLinearMap.inr ℝ (Z P V × V) V (g w) := by
        rw [hdir]
        refine Prod.ext ?_ ?_
        · change (((0 : ℝ), g, k), (0 : V)) = (((0 : ℝ), g, k), (0 : V)) + 0
          rw [add_zero]
        · change g w = 0 + g w
          rw [zero_add]
      rw [split, map_add, dG]
      change _ = _ + (fderiv ℝ Gf (u, u.1.2.1 w)) (ContinuousLinearMap.inr ℝ (Z P V × V) V (g w)) + _
      abel
    U0 := fun u hu h0 => by
      have hu0 := d.mem_dom_zero hu
      have a1 := iG.2.2.2.2 u hu
      have a2 := iG.2.2.2.2 _ hu0
      rw [intX_apply, intX_apply]
      refine integral_congr_ae ?_
      filter_upwards [a1, a2] with w e1 e2
      rw [e1, e2]
      simp only [Gf, h0, zero_mul]
    BU0 := fun u hu h0 => by
      have hu0 := d.mem_dom_zero hu
      have a1 := iB.2.2.2.2 u hu
      have a2 := iB.2.2.2.2 _ hu0
      rw [intX_apply, intX_apply]
      refine integral_congr_ae ?_
      filter_upwards [a1, a2] with w e1 e2
      rw [e1, e2]
      exact BG_zero u _ h0 }

end self

end SGF.Pot
