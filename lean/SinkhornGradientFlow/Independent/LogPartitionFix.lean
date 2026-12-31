module
public import Mathlib
public import SinkhornGradientFlow.Independent.LogPartitionField

/-!
# The potential as the fixed point `v = W(b, Y, v, Y)`
-/

@[expose] public section
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff Nat RealInnerProductSpace
noncomputable section
set_option maxSynthPendingDepth 3
namespace SGF.Pot
open SGF.Bnd

/-! ### the linear equation `q = r + a ∘ q` -/

section solve

variable {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  (a : E → B →L[ℝ] B) (r : E → A →L[ℝ] B)

def solve (x : E) : A →L[ℝ] B :=
  Ring.inverse (1 - ContinuousLinearMap.compL ℝ A B B (a x)) (r x)

variable {a r}

lemma norm_compL_le' {x : B →L[ℝ] B} (h : ‖x‖ ≤ 1 / 2) :
    ‖ContinuousLinearMap.compL ℝ A B B x‖ ≤ 1 / 2 := by
  refine ((ContinuousLinearMap.compL ℝ A B B).le_opNorm x).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (ContinuousLinearMap.norm_compL_le _ _ _ _)).trans h

lemma solve_eq {x : E} (h : ‖a x‖ ≤ 1 / 2) : solve a r x = r x + (a x).comp (solve a r x) := by
  set T := ContinuousLinearMap.compL ℝ A B B (a x) with hT
  have unit : IsUnit (1 - T) :=
    isUnit_one_sub_of_norm_lt_one ((norm_compL_le' h).trans_lt (by norm_num))
  have e : (1 - T) (solve a r x) = r x := by
    have k : ((1 - T) * Ring.inverse (1 - T)) (r x) = r x := by
      rw [Ring.mul_inverse_cancel _ unit]; rfl
    exact k
  have e' : solve a r x - (a x).comp (solve a r x) = r x := e
  rw [← e']
  abel

variable {s : Set E} {M : ℝ}

lemma solve_smooth (ha : ContDiffOn ℝ ∞ a s) (hr : ContDiffOn ℝ ∞ r s)
    (hs : ∀ x ∈ s, ‖a x‖ ≤ 1 / 2) : ContDiffOn ℝ ∞ (solve a r) s :=
  lin_contDiffOn (B := ContinuousLinearMap.compL ℝ A B B) ha hr
    (fun x hx => norm_compL_le' (hs x hx)) (fun x hx => solve_eq (hs x hx)) le_rfl

lemma solve_Bd (os : IsOpen s) {z : E} (hz : z ∈ s) (ha : ContDiffOn ℝ ∞ a s)
    (hr : ContDiffOn ℝ ∞ r s) (hs : ∀ x ∈ s, ‖a x‖ ≤ 1 / 2) (hM : 2 ≤ M) {Kr Ka : ℕ → ℕ}
    (b1 : Bd Kr M r z) (b2 : Bd Ka M a z) : Bd (Klin Kr Ka) M (solve a r) z := fun n =>
  lin_bound (B := ContinuousLinearMap.compL ℝ A B B) os hz ha hr
    (ContinuousLinearMap.norm_compL_le _ _ _ _) (fun x hx => norm_compL_le' (hs x hx))
    (fun x hx => solve_eq (hs x hx)) hM n (fun i _ => b1 i) (fun i _ => b2 i)

end solve

/-! ### application of an `L^∞` field of covectors to a fixed vector -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def App (P : Measure Ω) [IsProbabilityMeasure P] (H : Type) [NormedAddCommGroup H]
    [NormedSpace ℝ H] : Lp (H →L[ℝ] ℝ) ⊤ P →L[ℝ] H →L[ℝ] Lp ℝ ⊤ P :=
  ((ContinuousLinearMap.compL ℝ H (Lp H ⊤ P) (Lp ℝ ⊤ P)).flip (Lp.constL ⊤ P ℝ)).comp
    ((ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)).holderL P ⊤ ⊤ ⊤)

lemma coe_App {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (A : Lp (H →L[ℝ] ℝ) ⊤ P)
    (k : H) : App P H A k =ᵐ[P] fun w => A w k := by
  change (ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)).holder ⊤ A (Lp.const ⊤ P k) =ᵐ[P] _
  have h := (ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)).coeFn_holder (r := ⊤) A (Lp.const ⊤ P k)
  refine h.trans ?_
  filter_upwards [Lp.coeFn_const (p := ⊤) (μ := P) k] with w hw
  rw [hw]
  rfl

lemma norm_App_apply {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : Lp (H →L[ℝ] ℝ) ⊤ P) : ‖App P H A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun k => ?_
  refine norm_le_of_ae (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  filter_upwards [coe_App A k, ae_le_norm A] with w h1 h2
  rw [h1]
  exact ((A w).le_opNorm k).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- `A ↦ ι ∘ App A` -/
def Phi (P : Measure Ω) [IsProbabilityMeasure P] (H : Type) [NormedAddCommGroup H]
    [NormedSpace ℝ H] : Lp (H →L[ℝ] ℝ) ⊤ P →L[ℝ] H →L[ℝ] Lp ℝ 2 P :=
  (ContinuousLinearMap.compL ℝ H (Lp ℝ ⊤ P) (Lp ℝ 2 P) (incl P ℝ)).comp (App P H)

lemma norm_incl : ‖incl P ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]; exact norm_incl_le f

lemma norm_Phi_apply {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : Lp (H →L[ℝ] ℝ) ⊤ P) : ‖Phi P H A‖ ≤ ‖A‖ := by
  change ‖(incl P ℝ).comp (App P H A)‖ ≤ _
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) norm_incl).trans (norm_App_apply A)

lemma norm_Phi {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] : ‖Phi P H‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    rw [one_mul]; exact norm_Phi_apply A

lemma coe_Nem_fderiv' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {O : Set (Lp E ⊤ P)} {fi : E → ℝ} (hfi : ContDiffOn ℝ ∞ fi s) (os : IsOpen s)
    (hm : ∀ f ∈ O, ∀ᵐ w ∂P, f w ∈ s) {C : ℝ} (hC : ∀ x ∈ s, ‖fderiv ℝ fi x‖ ≤ C)
    {f : Lp E ⊤ P} (hf : f ∈ O) : Nem P (fderiv ℝ fi) f =ᵐ[P] fun w => fderiv ℝ fi (f w) :=
  coe_Nem (hfi.continuousOn_fderiv_of_isOpen os (by simp)) os hm hC hf

/-! ### labels -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {d : Data P V}

/-- pointwise application of a bounded covector field to a square integrable field -/
def Psi (P : Measure Ω) [IsProbabilityMeasure P] (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] : Lp (cov V) ⊤ P →L[ℝ] Lp V 2 P →L[ℝ] Lp ℝ 2 P :=
  (ContinuousLinearMap.id ℝ (cov V)).holderL P ⊤ 2 2

lemma norm_Psi : ‖Psi P V‖ ≤ 1 :=
  ((ContinuousLinearMap.id ℝ (cov V)).norm_holderL_le).trans ContinuousLinearMap.norm_id_le

def AYz : Z P V →L[ℝ] Lp V ⊤ P :=
  (ContinuousLinearMap.fst ℝ (Lp V ⊤ P) (Lp ℝ ⊤ P)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Lp V ⊤ P × Lp ℝ ⊤ P))

lemma norm_AYz : ‖(AYz : Z P V →L[ℝ] Lp V ⊤ P)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact (norm_fst_le z.2).trans (norm_snd_le z)

def packD (P : Measure Ω) [IsProbabilityMeasure P] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Z P V →L[ℝ] Lp (Z P V × V) ⊤ P := packL P AYz

variable (d) in
def Data.domZ : Set (Z P V) :=
  {z | z.1 ∈ ball (0 : ℝ) d.beta ∧ z.2.1 ∈ ball d.X 1 ∧ z.2.2 ∈ ball (0 : Lp ℝ ⊤ P) 2}

lemma Data.isOpen_domZ : IsOpen d.domZ :=
  (isOpen_ball.preimage (by fun_prop)).inter ((isOpen_ball.preimage (by fun_prop)).inter
    (isOpen_ball.preimage (by fun_prop)))

lemma Data.norm_Yz {z : Z P V} (h : z ∈ d.domZ) : ‖z.2.1‖ < d.L + 1 := by
  have h2 : dist z.2.1 d.X < 1 := h.2.1
  rw [dist_eq_norm] at h2
  have := norm_le_norm_add_norm_sub' z.2.1 d.X
  linarith [d.norm_X]

lemma Data.mem_dom_of_domZ {z : Z P V} (h : z ∈ d.domZ) {x : V} (hx : ‖x‖ < d.L + 1) :
    (z, x) ∈ d.dom :=
  ⟨h.1, h.2.1, h.2.2, mem_ball_zero_iff.2 hx⟩

lemma Data.ae_dom {z : Z P V} (h : z ∈ d.domZ) : ∀ᵐ w ∂P, (z, z.2.1 w) ∈ d.dom := by
  filter_upwards [ae_le_norm z.2.1] with w hw
  exact d.mem_dom_of_domZ h (hw.trans_lt (d.norm_Yz h))

def qb : Z P V × V →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Lp V ⊤ P × Lp ℝ ⊤ P)).comp (ContinuousLinearMap.fst ℝ (Z P V) V)
def qY : Z P V × V →L[ℝ] Lp V ⊤ P := AY
def qv : Z P V × V →L[ℝ] Lp ℝ ⊤ P :=
  ((ContinuousLinearMap.snd ℝ (Lp V ⊤ P) (Lp ℝ ⊤ P)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Lp V ⊤ P × Lp ℝ ⊤ P))).comp (ContinuousLinearMap.fst ℝ (Z P V) V)

variable (d) in
def Data.labD : Set (Lp (Z P V × V) ⊤ P) :=
  ((qb (P := P) (V := V)).compLpL ⊤ P) ⁻¹' ball (0 : Lp ℝ ⊤ P) d.beta ∩
  ((qY (P := P) (V := V)).compLpL ⊤ P) ⁻¹' ball (Lp.const ⊤ P d.X) 1 ∩
  ((qv (P := P) (V := V)).compLpL ⊤ P) ⁻¹' ball (0 : Lp (Lp ℝ ⊤ P) ⊤ P) 2 ∩
  ((ContinuousLinearMap.snd ℝ (Z P V) V).compLpL ⊤ P) ⁻¹' ball (0 : Lp V ⊤ P) (d.L + 1)

lemma Data.isOpen_labD : IsOpen d.labD :=
  (((isOpen_ball.preimage (ContinuousLinearMap.continuous _)).inter
    (isOpen_ball.preimage (ContinuousLinearMap.continuous _))).inter
    (isOpen_ball.preimage (ContinuousLinearMap.continuous _))).inter
    (isOpen_ball.preimage (ContinuousLinearMap.continuous _))

lemma const_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Lp.const ⊤ P (0 : F) = 0 := by
  change Lp.constL ⊤ P ℝ (0 : F) = 0
  exact map_zero _

lemma Data.mem_of_labD {f : Lp (Z P V × V) ⊤ P} (hf : f ∈ d.labD) : ∀ᵐ w ∂P, f w ∈ d.dom := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
  have z : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (g : Lp F ⊤ P),
      g ∈ ball (0 : Lp F ⊤ P) r → g ∈ ball (Lp.const ⊤ P (0 : F)) r := by
    intro F _ _ r g hg
    rwa [const_zero]
  filter_upwards [ae_comp_ball _ (z _ _ h1), ae_comp_ball _ h2, ae_comp_ball _ (z _ _ h3),
    ae_comp_ball _ (z _ _ h4)] with w a b c e
  exact ⟨a, b, c, e⟩

lemma Data.packD_mem {z : Z P V} (hz : z ∈ d.domZ) : packD P V z ∈ d.labD := by
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : Z P V × V →L[ℝ] F) (c : F)
      (r C : ℝ), 0 ≤ C → C < r → (∀ᵐ w ∂P, ‖M (z, z.2.1 w) - c‖ ≤ C) →
      M.compLpL ⊤ P (packD P V z) ∈ ball (Lp.const ⊤ P c) r := by
    intro F _ _ M c r C h0 h1 h
    refine ball_const h0 ?_ h1
    filter_upwards [h, M.coeFn_compLp (packD P V z), coe_packL (P := P) AYz z] with w a b e
    change ‖M.compLp (packD P V z) w - c‖ ≤ C
    have e' : packD P V z w = (z, z.2.1 w) := e
    rw [b, e']
    exact a
  have zz : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (g : Lp F ⊤ P),
      g ∈ ball (Lp.const ⊤ P (0 : F)) r → g ∈ ball (0 : Lp F ⊤ P) r := by
    intro F _ _ r g hg
    rwa [const_zero] at hg
  have b : ‖z.1‖ < d.beta := mem_ball_zero_iff.1 hz.1
  have v : ‖z.2.2‖ < 2 := mem_ball_zero_iff.1 hz.2.2
  have YX : ‖z.2.1 - d.X‖ < 1 := by
    have h : dist z.2.1 d.X < 1 := hz.2.1
    rwa [dist_eq_norm] at h
  have Y := d.norm_Yz hz
  refine ⟨⟨⟨zz _ _ (key _ 0 _ ‖z.1‖ (norm_nonneg _) b (Eventually.of_forall fun w => ?_)),
    key _ d.X _ ‖z.2.1 - d.X‖ (norm_nonneg _) YX ?_⟩,
    zz _ _ (key _ 0 _ ‖z.2.2‖ (norm_nonneg _) v (Eventually.of_forall fun w => ?_))⟩,
    zz _ _ (key _ 0 _ ‖z.2.1‖ (norm_nonneg _) Y ?_)⟩
  · change ‖z.1 - 0‖ ≤ _
    rw [sub_zero]
  · filter_upwards [ae_le_norm (z.2.1 - d.X), Lp.coeFn_sub z.2.1 d.X] with w h1 h2
    change ‖z.2.1 - d.X‖ ≤ ‖z.2.1 - d.X‖
    exact le_rfl
  · change ‖z.2.2 - 0‖ ≤ _
    rw [sub_zero]
  · filter_upwards [ae_le_norm z.2.1] with w hw
    change ‖z.2.1 w - 0‖ ≤ _
    rwa [sub_zero]

/-- a function of `(b, Y, v, x)` evaluated at `x = Y` -/
lemma comp_pack {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Z P V × V → X} {K : ℕ → ℕ} (hF : ContDiffOn ℝ ∞ F d.dom)
    (hb : ∀ u ∈ d.dom, Bd K d.M F u) :
    ContDiffOn ℝ ∞ (fun z => Nem P F (packD P V z)) d.domZ ∧
      (∀ z ∈ d.domZ, Bd K d.M (fun z => Nem P F (packD P V z)) z) ∧
      ∀ z ∈ d.domZ, Nem P F (packD P V z) =ᵐ[P] fun w => F (z, z.2.1 w) := by
  have M0 : 0 ≤ d.M := by linarith [d.two_le_M]
  have N := Nem_Bd (P := P) (s := d.dom) d.isOpen_dom d.convex_dom (O := d.labD) d.isOpen_labD
    (fun f hf => d.mem_of_labD hf) (fi := F) (K := K) (M := d.M) hF M0 hb
  have mt : MapsTo (packD P V) d.domZ d.labD := fun z hz => d.packD_mem hz
  refine ⟨N.1.comp (packD P V).contDiff.contDiffOn mt, fun z hz n => ?_, fun z hz => ?_⟩
  · have h := norm_iFD_affine (packD P V) (norm_packL_le _ norm_AYz) 0 (f := Nem P F)
      (s := d.labD) d.isOpen_labD N.1 (a := z) (by rw [add_zero]; exact mt hz) n
    simp only [add_zero] at h
    exact h.trans (N.2 _ (mt hz) n)
  · have h0 : ∀ x ∈ d.dom, ‖F x‖ ≤ d.M ^ K 0 := fun x hx => by
      have h := hb x hx 0
      rwa [norm_iteratedFDeriv_zero] at h
    have c := coe_Nem (P := P) (fi := F) (s := d.dom) (O := d.labD) hF.continuousOn
      d.isOpen_dom (fun f hf => d.mem_of_labD hf) h0 (mt hz)
    filter_upwards [c, coe_packL (P := P) AYz z] with w h1 h2
    have h2' : packD P V z w = (z, z.2.1 w) := h2
    rw [h1, h2']

/-! ### the map `T` -/

variable (Q : Kern d)

def Kern.T (z : Z P V) : Lp ℝ ⊤ P := Nem P Q.W (packD P V z)
def Kern.Bn (z : Z P V) : Lp (Lp ℝ 2 P →L[ℝ] ℝ) ⊤ P := Nem P Q.BW (packD P V z)
def Kern.Cn (z : Z P V) : Lp (Lp V 2 P →L[ℝ] ℝ) ⊤ P := Nem P Q.CW (packD P V z)
def Kern.Xn (z : Z P V) : Lp (cov V) ⊤ P := Nem P Q.Wx (packD P V z)


/-- the derivative of `T` -/
lemma Kern.dT {z : Z P V} (hz : z ∈ d.domZ) (h : Lp V ⊤ P) (k : Lp ℝ ⊤ P) :
    fderiv ℝ Q.T z (0, h, k)
      = App P _ (Q.Bn z) (incl P ℝ k) + App P _ (Q.Cn z) (incl P V h)
        + (ContinuousLinearMap.id ℝ (cov V)).holder ⊤ (Q.Xn z) h := by
  have M2 := d.two_le_M
  have mt : packD P V z ∈ d.labD := d.packD_mem hz
  have h0 : ∀ x ∈ d.dom, ‖Q.W x‖ ≤ d.M ^ KW Q.K Q.m 0 := fun x hx => by
    have h := Q.W_Bd x hx 0
    rwa [norm_iteratedFDeriv_zero] at h
  have h1 : ∀ x ∈ d.dom, ‖fderiv ℝ Q.W x‖ ≤ d.M ^ KW Q.K Q.m 1 := fun x hx => by
    have h := Q.W_Bd x hx 1
    rwa [norm_iteratedFDeriv_one] at h
  have h2 : ∀ x ∈ d.dom, ‖fderiv ℝ (fderiv ℝ Q.W) x‖ ≤ d.M ^ KW Q.K Q.m 2 := fun x hx => by
    have h := Q.W_Bd x hx 2
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
  have dN := hasFDerivAt_Nem (P := P) (fi := Q.W) (s := d.dom) (O := d.labD)
    Q.W_smooth d.isOpen_dom d.convex_dom d.isOpen_labD
    (fun f hf => d.mem_of_labD hf) h0 h1 h2 mt
  have dTz := dN.comp z (packD P V).hasFDerivAt
  change fderiv ℝ (Nem P Q.W ∘ packD P V) z (0, h, k) = _
  rw [dTz.fderiv]
  set dir : Z P V := (0, h, k) with hdir
  set N' := Nem P (fderiv ℝ Q.W) (packD P V z) with hN'
  change evB P N' (packD P V dir) = _
  have cN : N' =ᵐ[P] fun w => fderiv ℝ Q.W (z, z.2.1 w) := by
    have c := coe_Nem_fderiv' (P := P) (s := d.dom) (O := d.labD) (fi := Q.W) Q.W_smooth
      d.isOpen_dom (fun f hf => d.mem_of_labD hf) h1 mt
    filter_upwards [c, coe_packL (P := P) AYz z] with w a b
    have b' : packD P V z w = (z, z.2.1 w) := b
    rw [hN', a, b']
  refine Lp.ext ?_
  set R1 := App P _ (Q.Bn z) (incl P ℝ k) with hR1
  set R2 := App P _ (Q.Cn z) (incl P V h) with hR2
  set R3 := (ContinuousLinearMap.id ℝ (cov V)).holder ⊤ (Q.Xn z) h with hR3
  have r3 : R3 =ᵐ[P] fun w => Q.Xn z w (h w) :=
    (ContinuousLinearMap.id ℝ (cov V)).coeFn_holder (r := ⊤) (Q.Xn z) h
  filter_upwards [coe_evB N' (packD P V dir), cN, coe_packL (P := P) AYz dir,
    coe_App (Q.Bn z) (incl P ℝ k), coe_App (Q.Cn z) (incl P V h), r3, (comp_pack (P := P) Q.BW_smooth Q.BW_Bd).2.2 z hz,
    (comp_pack (P := P) Q.CW_smooth Q.CW_Bd).2.2 z hz, (comp_pack (P := P) Q.Wx_smooth Q.Wx_Bd).2.2 z hz, d.ae_dom hz, Lp.coeFn_add (R1 + R2) R3,
    Lp.coeFn_add R1 R2] with w e1 e2 e3 e4 e5 e6 e7 e8 e9 m a1 a2
  have e3' : packD P V dir w = (dir, h w) := e3
  rw [e1, e2, e3', a1, Pi.add_apply, a2, Pi.add_apply, hR1, hR2, e4, e5, e6]
  change fderiv ℝ Q.W (z, z.2.1 w) (dir, h w)
    = (Nem P Q.BW (packD P V z) w) (incl P ℝ k) + (Nem P Q.CW (packD P V z) w) (incl P V h)
      + (Nem P Q.Wx (packD P V z) w) (h w)
  rw [e7, e8, e9]
  have split : ((dir, h w) : Z P V × V) = ((0, h, k), 0)
      + ContinuousLinearMap.inr ℝ (Z P V) V (h w) := by
    refine Prod.ext ?_ ?_
    · change (0, h, k) = (0, h, k) + 0
      rw [add_zero]
    · change h w = 0 + h w
      rw [zero_add]
  rw [split, map_add, Q.dW m, add_comm (Q.CW _ _)]
  rfl

/-! ### the fixed point -/

/-- `((b, Y), v) ↦ (b, Y, v)` -/
def assoc : (ℝ × Lp V ⊤ P) × Lp ℝ ⊤ P →L[ℝ] Z P V :=
  ((ContinuousLinearMap.fst ℝ ℝ (Lp V ⊤ P)).comp (ContinuousLinearMap.fst ℝ _ (Lp ℝ ⊤ P))).prod
    (((ContinuousLinearMap.snd ℝ ℝ (Lp V ⊤ P)).comp
      (ContinuousLinearMap.fst ℝ _ (Lp ℝ ⊤ P))).prod (ContinuousLinearMap.snd ℝ _ (Lp ℝ ⊤ P)))

lemma assoc_apply (p : ℝ × Lp V ⊤ P) (v : Lp ℝ ⊤ P) : assoc (p, v) = (p.1, p.2, v) := rfl

lemma norm_assoc : ‖(assoc : (ℝ × Lp V ⊤ P) × Lp ℝ ⊤ P →L[ℝ] Z P V)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]
    change max ‖q.1.1‖ (max ‖q.1.2‖ ‖q.2‖) ≤ max (max ‖q.1.1‖ ‖q.1.2‖) ‖q.2‖
    rw [max_assoc]

def Kern.Tm (q : (ℝ × Lp V ⊤ P) × Lp ℝ ⊤ P) : Lp ℝ ⊤ P := Q.T (assoc q)

/-- the parameters -/
def Kern.S1 : Set (ℝ × Lp V ⊤ P) := Ioo (-Q.beta1) Q.beta1 ×ˢ ball d.X 1

lemma Kern.isOpen_S1 : IsOpen Q.S1 := isOpen_Ioo.prod isOpen_ball

lemma Kern.mem_domZ {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) {v : Lp ℝ ⊤ P} (hv : ‖v‖ < 2) :
    assoc (p, v) ∈ d.domZ := by
  refine ⟨?_, hp.2, mem_ball_zero_iff.2 hv⟩
  change p.1 ∈ ball (0 : ℝ) d.beta
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  exact (abs_lt.2 hp.1).trans_le Q.beta1_le

lemma Kern.abs_b {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) : |p.1| < Q.beta1 := abs_lt.2 hp.1

lemma Kern.Tm_norm {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) {v : Lp ℝ ⊤ P} (hv : ‖v‖ < 2) :
    ‖Q.Tm (p, v)‖ ≤ 1 / 2 := by
  have hz := Q.mem_domZ hp hv
  refine norm_le_of_ae (by norm_num) ?_
  filter_upwards [(comp_pack (P := P) Q.W_smooth Q.W_Bd).2.2 _ hz, d.ae_dom hz] with w h1 m
  change ‖Nem P Q.W (packD P V (assoc (p, v))) w‖ ≤ _
  rw [h1]
  exact Q.W_small m (Q.abs_b hp)

lemma Kern.Bn_small {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) {v : Lp ℝ ⊤ P} (hv : ‖v‖ < 2) :
    ‖Q.Bn (assoc (p, v))‖ ≤ 1 / 2 := by
  have hz := Q.mem_domZ hp hv
  refine norm_le_of_ae (by norm_num) ?_
  filter_upwards [(comp_pack (P := P) Q.BW_smooth Q.BW_Bd).2.2 _ hz, d.ae_dom hz] with w h1 m
  change ‖Nem P Q.BW (packD P V (assoc (p, v))) w‖ ≤ _
  rw [h1]
  exact Q.BW_small m (Q.abs_b hp)

/-- the derivative of `Tm` in `v` -/
lemma Kern.hasFDerivAt_Tm {q : (ℝ × Lp V ⊤ P) × Lp ℝ ⊤ P} (hq : assoc q ∈ d.domZ) :
    HasFDerivAt Q.Tm ((fderiv ℝ Q.T (assoc q)).comp assoc) q := by
  have c := ((comp_pack (P := P) Q.W_smooth Q.W_Bd).1.contDiffAt (d.isOpen_domZ.mem_nhds hq)).differentiableAt (by simp)
  exact c.hasFDerivAt.comp q (assoc (P := P) (V := V)).hasFDerivAt

lemma Kern.dTm_v {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) {v : Lp ℝ ⊤ P} (hv : ‖v‖ < 2) :
    ‖((fderiv ℝ Q.T (assoc (p, v))).comp assoc).comp
      (ContinuousLinearMap.inr ℝ (ℝ × Lp V ⊤ P) (Lp ℝ ⊤ P))‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun k => ?_
  change ‖fderiv ℝ Q.T (assoc (p, v)) (0, 0, k)‖ ≤ _
  rw [Q.dT (Q.mem_domZ hp hv), map_zero, map_zero, add_zero]
  have z : (ContinuousLinearMap.id ℝ (cov V)).holder ⊤ (Q.Xn (assoc (p, v)))
      (0 : Lp V ⊤ P) = (0 : Lp ℝ ⊤ P) :=
    ((ContinuousLinearMap.id ℝ (cov V)).holderL P ⊤ ⊤ ⊤ (Q.Xn (assoc (p, v)))).map_zero
  rw [z, add_zero]
  refine ((App P _ (Q.Bn (assoc (p, v)))).le_opNorm _).trans ?_
  exact mul_le_mul ((norm_App_apply _).trans (Q.Bn_small hp hv)) (norm_incl_le k)
    (norm_nonneg _) (by norm_num)

def Kern.v (p : ℝ × Lp V ⊤ P) : Lp ℝ ⊤ P := by
  classical
  exact if h : ∃ v ∈ closedBall (0 : Lp ℝ ⊤ P) 1, Q.Tm (p, v) = v then h.choose else 0

lemma Kern.lip {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) {v v' : Lp ℝ ⊤ P}
    (hv : v ∈ closedBall (0 : Lp ℝ ⊤ P) 1) (hv' : v' ∈ closedBall (0 : Lp ℝ ⊤ P) 1) :
    ‖Q.Tm (p, v') - Q.Tm (p, v)‖ ≤ 1 / 2 * ‖v' - v‖ := by
  have lt : ∀ x ∈ closedBall (0 : Lp ℝ ⊤ P) 1, ‖x‖ < 2 := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx; linarith
  have der : ∀ x ∈ closedBall (0 : Lp ℝ ⊤ P) 1,
      HasFDerivAt (fun x => Q.Tm (p, x)) (((fderiv ℝ Q.T (assoc (p, x))).comp assoc).comp
        (ContinuousLinearMap.inr ℝ (ℝ × Lp V ⊤ P) (Lp ℝ ⊤ P))) x := fun x hx =>
    (Q.hasFDerivAt_Tm (Q.mem_domZ hp (lt x hx))).comp x (hasFDerivAt_prodMk_right p x)
  exact (convex_closedBall (0 : Lp ℝ ⊤ P) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (der x hx).hasFDerivWithinAt) (fun x hx => Q.dTm_v hp (lt x hx)) hv hv'

lemma Kern.v_spec {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) :
    ‖Q.v p‖ ≤ 1 / 2 ∧ Q.v p = Q.Tm (p, Q.v p) := by
  set f : Lp ℝ ⊤ P → Lp ℝ ⊤ P := fun x => Q.Tm (p, x) with hf
  have lt : ∀ x ∈ closedBall (0 : Lp ℝ ⊤ P) 1, ‖x‖ < 2 := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx; linarith
  have mt : MapsTo f (closedBall (0 : Lp ℝ ⊤ P) 1) (closedBall (0 : Lp ℝ ⊤ P) 1) := fun x hx => by
    rw [mem_closedBall_zero_iff]
    exact (Q.Tm_norm hp (lt x hx)).trans (by norm_num)
  have ct : ContractingWith (1 / 2 : NNReal) (mt.restrict f _ _) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [← NNReal.coe_lt_coe]; norm_num
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have e : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [e]
      exact Q.lip hp y.2 x.2
  have ex : ∃ v ∈ closedBall (0 : Lp ℝ ⊤ P) 1, Q.Tm (p, v) = v := by
    obtain ⟨y, hy, fy, _⟩ := ct.exists_fixedPoint' (f := f) (s := closedBall (0 : Lp ℝ ⊤ P) 1)
      isClosed_closedBall.isComplete mt (mem_closedBall_self zero_le_one) (edist_ne_top _ _)
    exact ⟨y, hy, fy⟩
  have e : Q.v p = ex.choose := by
    unfold Kern.v
    rw [dif_pos ex]
  obtain ⟨m, fx⟩ := ex.choose_spec
  rw [e]
  refine ⟨?_, fx.symm⟩
  have h := Q.Tm_norm hp (lt _ m)
  rwa [fx] at h

lemma Kern.v_mem {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) : ‖Q.v p‖ < 2 :=
  (Q.v_spec hp).1.trans_lt (by norm_num)

lemma Kern.v_cont : ContinuousOn Q.v Q.S1 := by
  intro p0 hp0
  have v0 := Q.v_mem hp0
  have c : ContinuousAt (fun p => Q.Tm (p, Q.v p0)) p0 := by
    have h := (Q.hasFDerivAt_Tm (Q.mem_domZ hp0 v0)).continuousAt
    exact ContinuousAt.comp (g := Q.Tm) (f := fun p => (p, Q.v p0)) h
      (by fun_prop)
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun p => 2 * ‖Q.Tm (p, Q.v p0) - Q.Tm (p0, Q.v p0)‖) (𝓝 p0) (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 c).const_mul 2
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [Q.isOpen_S1.mem_nhds hp0] with p hp
  have cb : ∀ q ∈ Q.S1, Q.v q ∈ closedBall (0 : Lp ℝ ⊤ P) 1 := fun q hq => by
    rw [mem_closedBall_zero_iff]
    exact (Q.v_spec hq).1.trans (by norm_num)
  have l := Q.lip hp (cb _ hp0) (cb _ hp)
  have e1 := (Q.v_spec hp).2
  have e0 := (Q.v_spec hp0).2
  have t : ‖Q.v p - Q.v p0‖ ≤ ‖Q.Tm (p, Q.v p) - Q.Tm (p, Q.v p0)‖
      + ‖Q.Tm (p, Q.v p0) - Q.Tm (p0, Q.v p0)‖ := by
    refine le_trans (le_of_eq ?_) (norm_sub_le_norm_sub_add_norm_sub _ (Q.Tm (p, Q.v p0)) _)
    rw [← e1, ← e0]
  linarith

def Kern.W' : Set ((ℝ × Lp V ⊤ P) × Lp ℝ ⊤ P) := Q.S1 ×ˢ ball 0 2

lemma Kern.maps_W' : MapsTo (assoc (P := P) (V := V)) Q.W' d.domZ := fun _ hq =>
  Q.mem_domZ hq.1 (mem_ball_zero_iff.1 hq.2)

lemma Kern.Tm_smooth : ContDiffOn ℝ ∞ Q.Tm Q.W' :=
  (comp_pack (P := P) Q.W_smooth Q.W_Bd).1.comp (assoc (P := P) (V := V)).contDiff.contDiffOn Q.maps_W'

lemma Kern.hsmall {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) :
    ‖(fderiv ℝ Q.Tm (p, Q.v p)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × Lp V ⊤ P) (Lp ℝ ⊤ P))‖ ≤ 1 / 2 := by
  rw [(Q.hasFDerivAt_Tm (Q.mem_domZ hp (Q.v_mem hp))).fderiv]
  exact Q.dTm_v hp (Q.v_mem hp)

lemma Kern.mem_W' {p : ℝ × Lp V ⊤ P} (hp : p ∈ Q.S1) : (p, Q.v p) ∈ Q.W' :=
  ⟨hp, mem_ball_zero_iff.2 (Q.v_mem hp)⟩

lemma Kern.v_smooth : ContDiffOn ℝ ∞ Q.v Q.S1 :=
  fixed_contDiffOn (T := Q.Tm) (W := Q.W') Q.isOpen_S1 (Q.isOpen_S1.prod isOpen_ball) Q.Tm_smooth
    Q.v_cont (fun _ hp => Q.mem_W' hp) (fun _ hp => (Q.v_spec hp).2) (fun _ hp => Q.hsmall hp)

def Kv (K : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := Kimp 0 (KW K m)

lemma Kern.v_Bd : ∀ p ∈ Q.S1, Bd (Kv Q.K Q.m) d.M Q.v p := by
  intro p hp
  have M2 := d.two_le_M
  have bT : Bd (KW Q.K Q.m) d.M Q.Tm (p, Q.v p) := by
    intro n
    have mem := Q.mem_W' hp
    have h := norm_iFD_affine (assoc (P := P) (V := V)) norm_assoc 0 (f := Q.T) (s := d.domZ)
      d.isOpen_domZ (comp_pack (P := P) Q.W_smooth Q.W_Bd).1 (a := (p, Q.v p)) (by rw [add_zero]; exact Q.maps_W' mem) n
    simp only [add_zero] at h
    exact h.trans ((comp_pack (P := P) Q.W_smooth Q.W_Bd).2.1 _ (Q.maps_W' mem) n)
  refine fixed_bound (T := Q.Tm) (W := Q.W') (K0 := 0) Q.isOpen_S1
    (Q.isOpen_S1.prod isOpen_ball) Q.Tm_smooth Q.v_cont (fun _ hp => Q.mem_W' hp)
    (fun _ hp => (Q.v_spec hp).2) (fun _ hp => Q.hsmall hp) M2 hp ?_ bT
  rw [pow_zero]
  exact (Q.v_spec hp).1.trans (by norm_num)

end SGF.Pot
