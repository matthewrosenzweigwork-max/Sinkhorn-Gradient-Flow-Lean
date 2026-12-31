module
public import Mathlib
public import SinkhornGradientFlow.Independent.PotentialBounds

/-!
# Integrating the partition functions over the second marginal
-/

@[expose] public section
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff Nat RealInnerProductSpace
noncomputable section
set_option maxSynthPendingDepth 3
namespace SGF.Pot
open SGF.Bnd

/-- composition with an affine map of norm at most one does not increase derivatives -/
lemma norm_iFD_affine {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : A →L[ℝ] B) (hL : ‖L‖ ≤ 1) (c : B) {f : B → C} {s : Set B} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {a : A} (ha : L a + c ∈ s) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun a => f (L a + c)) a‖ ≤ ‖iteratedFDeriv ℝ n f (L a + c)‖ := by
  set g : B → C := fun b => f (b + c) with hg
  have os : IsOpen ((fun b => b + c) ⁻¹' s) := hs.preimage (by fun_prop)
  have cg : ContDiffOn ℝ ∞ g ((fun b => b + c) ⁻¹' s) :=
    hf.comp (contDiffOn_id.add contDiffOn_const) fun b hb => hb
  have pre : IsOpen (L ⁻¹' ((fun b => b + c) ⁻¹' s)) := os.preimage L.continuous
  have m : L a ∈ (fun b => b + c) ⁻¹' s := ha
  have cr := L.iteratedFDerivWithin_comp_right cg os.uniqueDiffOn pre.uniqueDiffOn m (i := n)
    (WithTop.coe_le_coe.2 le_top)
  rw [iFD_eq pre m, iFD_eq os m] at cr
  have e : (fun a => f (L a + c)) = g ∘ L := rfl
  rw [e, cr, iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) hL

/-! ### integrals on `L^∞` with values in a Banach space -/

section intX

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

lemma integrable_top (f : Lp X ⊤ P) : Integrable f P := (Lp.memLp f).integrable le_top

/-- the Bochner integral as a continuous linear map on `L^∞` -/
def intX (P : Measure Ω) [IsProbabilityMeasure P] (X : Type) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] : Lp X ⊤ P →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ w, f w ∂P
      map_add' := fun f g => by
        rw [← integral_add (integrable_top f) (integrable_top g)]
        exact integral_congr_ae (Lp.coeFn_add f g)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Lp.coeFn_smul c f) }
    1 fun f => by
      rw [one_mul]
      refine (norm_integral_le_of_norm_le_const (ae_le_norm f)).trans_eq ?_
      rw [probReal_univ, mul_one]

lemma intX_apply (f : Lp X ⊤ P) : intX P X f = ∫ w, f w ∂P := rfl

lemma norm_intX : ‖intX P X‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

end intX

/-! ### the domain -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the data of the problem -/
structure Data (P : Measure Ω) (V : Type) [NormedAddCommGroup V] where
  L : ℝ
  one_le : 1 ≤ L
  X : Lp V ⊤ P
  norm_X : ‖X‖ ≤ L

variable (d : Data P V)

def Data.beta : ℝ := ((d.L + 1) ^ 2)⁻¹

/-- the base of all the bounds -/
def Data.M : ℝ := 3 * (d.L + 3)

lemma Data.two_le_M : 2 ≤ d.M := by
  unfold Data.M; linarith [d.one_le]

lemma Data.beta_pos : 0 < d.beta := by
  unfold Data.beta
  have := d.one_le
  positivity

lemma Data.beta_le_one : d.beta ≤ 1 := by
  unfold Data.beta
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  linarith [d.one_le]

lemma Data.beta_mul : d.beta * (d.L + 1) ^ 2 = 1 := by
  unfold Data.beta
  exact inv_mul_cancel₀ (by have := d.one_le; positivity)

/-- `(b, Y, v, x)` near the labels `X` -/
def Data.dom : Set (Z P V × V) :=
  {u | u.1.1 ∈ ball (0 : ℝ) d.beta ∧ u.1.2.1 ∈ ball d.X 1 ∧ u.1.2.2 ∈ ball (0 : Lp ℝ ⊤ P) 2 ∧
    u.2 ∈ ball (0 : V) (d.L + 1)}

lemma Data.isOpen_dom : IsOpen d.dom := by
  refine (isOpen_ball.preimage (by fun_prop)).inter ((isOpen_ball.preimage (by fun_prop)).inter
    ((isOpen_ball.preimage (by fun_prop)).inter (isOpen_ball.preimage (by fun_prop))))

lemma Data.convex_dom : Convex ℝ d.dom := by
  have h1 := (convex_ball (0 : ℝ) d.beta).linear_preimage
    ((LinearMap.fst ℝ ℝ (Lp V ⊤ P × Lp ℝ ⊤ P)).comp (LinearMap.fst ℝ (Z P V) V))
  have h2 := (convex_ball d.X 1).linear_preimage
    (((LinearMap.fst ℝ (Lp V ⊤ P) (Lp ℝ ⊤ P)).comp (LinearMap.snd ℝ ℝ (Lp V ⊤ P × Lp ℝ ⊤ P))).comp
      (LinearMap.fst ℝ (Z P V) V))
  have h3 := (convex_ball (0 : Lp ℝ ⊤ P) 2).linear_preimage
    (((LinearMap.snd ℝ (Lp V ⊤ P) (Lp ℝ ⊤ P)).comp (LinearMap.snd ℝ ℝ (Lp V ⊤ P × Lp ℝ ⊤ P))).comp
      (LinearMap.fst ℝ (Z P V) V))
  have h4 := (convex_ball (0 : V) (d.L + 1)).linear_preimage (LinearMap.snd ℝ (Z P V) V)
  exact h1.inter (h2.inter (h3.inter h4))

lemma Data.norm_Y {u : Z P V × V} (h : u ∈ d.dom) : ‖u.1.2.1‖ < d.L + 1 := by
  have h2 : dist u.1.2.1 d.X < 1 := h.2.1
  rw [dist_eq_norm] at h2
  have := norm_le_norm_add_norm_sub' u.1.2.1 d.X
  linarith [d.norm_X]

lemma Data.norm_b {u : Z P V × V} (h : u ∈ d.dom) : ‖u.1.1‖ < d.beta := by
  have := h.1; rwa [mem_ball_zero_iff] at this

lemma Data.norm_v {u : Z P V × V} (h : u ∈ d.dom) : ‖u.1.2.2‖ < 2 := by
  have := h.2.2.1; rwa [mem_ball_zero_iff] at this

lemma Data.norm_x {u : Z P V × V} (h : u ∈ d.dom) : ‖u.2‖ < d.L + 1 := by
  have := h.2.2.2; rwa [mem_ball_zero_iff] at this

lemma Data.mem_dom_zero {u : Z P V × V} (h : u ∈ d.dom) : (u.1, (0 : V)) ∈ d.dom :=
  ⟨h.1, h.2.1, h.2.2.1, mem_ball_self (by linarith [d.one_le])⟩

/-- the weight at a second-marginal point `y` of an unbounded law -/
lemma Data.adm_cross {u : Z P V × V} (h : u ∈ d.dom) (y : V) :
    Adm ((d.L + 3) * Real.exp ‖y‖) ((u, y) : Wv P V) := by
  have L1 := d.one_le
  have e1 : 1 ≤ Real.exp ‖y‖ := Real.one_le_exp (norm_nonneg _)
  have M3 : d.L + 3 ≤ (d.L + 3) * Real.exp ‖y‖ := le_mul_of_one_le_right (by linarith) e1
  have logM : Real.log ((d.L + 3) * Real.exp ‖y‖) = Real.log (d.L + 3) + ‖y‖ := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have lg : 0 ≤ Real.log (d.L + 3) := Real.log_nonneg (by linarith)
  have b := d.norm_b h
  have Y := d.norm_Y h
  have x := d.norm_x h
  have key : ∀ r : ℝ, 0 ≤ r → r < d.L + 1 → ‖u.1.1‖ * r * ‖y‖
      ≤ Real.log ((d.L + 3) * Real.exp ‖y‖) := by
    intro r r0 r1
    have h1 : ‖u.1.1‖ * r ≤ 1 := by
      refine (mul_le_mul b.le r1.le r0 d.beta_pos.le).trans ?_
      refine le_trans (mul_le_mul_of_nonneg_left ?_ d.beta_pos.le) d.beta_mul.le
      rw [pow_two]
      exact le_mul_of_one_le_left (by linarith) (by linarith)
    rw [logM]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (le_add_of_nonneg_left lg)
  refine ⟨by linarith, ?_, ?_, (d.norm_v h).le, ?_, ?_, key _ (norm_nonneg _) Y,
    key _ (norm_nonneg _) x⟩
  · exact b.le.trans (d.beta_le_one.trans (by linarith))
  · exact Y.le.trans (by linarith)
  · exact x.le.trans (by linarith)
  · have : ‖y‖ ≤ Real.exp ‖y‖ := by linarith [Real.add_one_le_exp ‖y‖]
    exact this.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))

/-- the weight at a bounded second-marginal point -/
lemma Data.adm_self {u : Z P V × V} (h : u ∈ d.dom) {y : V} (hy : ‖y‖ < d.L + 2) :
    Adm (d.M ^ 1) ((u, y) : Wv P V) := by
  have L1 := d.one_le
  rw [pow_one]
  have b := d.norm_b h
  have Y := d.norm_Y h
  have x := d.norm_x h
  have logM : 2 ≤ Real.log d.M := by
    rw [Real.le_log_iff_exp_le (by unfold Data.M; linarith)]
    exact exp_two_le.trans (by unfold Data.M; linarith)
  have key : ∀ r : ℝ, 0 ≤ r → r < d.L + 1 → ‖u.1.1‖ * r * ‖y‖ ≤ Real.log d.M := by
    intro r r0 r1
    have h1 : ‖u.1.1‖ * r * ‖y‖ ≤ d.beta * (d.L + 1) * (d.L + 2) :=
      mul_le_mul (mul_le_mul b.le r1.le r0 d.beta_pos.le) hy.le (norm_nonneg _)
        (mul_nonneg d.beta_pos.le (by linarith))
    have h2 : d.beta * (d.L + 1) * (d.L + 2) ≤ d.beta * (2 * (d.L + 1) ^ 2) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ d.beta_pos.le
      nlinarith
    have h3 : d.beta * (2 * (d.L + 1) ^ 2) = 2 := by
      have := d.beta_mul
      linear_combination 2 * this
    exact h1.trans (h2.trans (h3.le.trans logM))
  have M2 : d.L + 2 ≤ d.M := by unfold Data.M; linarith
  refine ⟨d.two_le_M, ?_, ?_, (d.norm_v h).le, ?_, ?_, key _ (norm_nonneg _) Y,
    key _ (norm_nonneg _) x⟩
  · exact b.le.trans (d.beta_le_one.trans (by linarith [d.two_le_M]))
  · exact Y.le.trans (by linarith)
  · exact x.le.trans (by linarith)
  · exact hy.le.trans M2

/-! ### integration over an unbounded second marginal -/

section cross

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- exponential moments from a Gaussian moment -/
lemma exp_moment {p : Measure V} [IsProbabilityMeasure p] {a C₁ : ℝ} (ha : 0 < a)
    (hp : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p)
    (hC : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p ≤ C₁) (k : ℕ) :
    Integrable (fun y => Real.exp ‖y‖ ^ k) p ∧
      ∫ y, Real.exp ‖y‖ ^ k ∂p ≤ Real.exp ((k : ℝ) ^ 2 / (4 * a)) * C₁ := by
  have key : ∀ y : V, Real.exp ‖y‖ ^ k ≤ Real.exp ((k : ℝ) ^ 2 / (4 * a))
      * Real.exp (a * ‖y‖ ^ 2) := by
    intro y
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have h : 0 ≤ (2 * a * ‖y‖ - k) ^ 2 / (4 * a) := by positivity
    have e : (2 * a * ‖y‖ - k) ^ 2 / (4 * a)
        = (k : ℝ) ^ 2 / (4 * a) + a * ‖y‖ ^ 2 - k * ‖y‖ := by
      field_simp
      ring
    linarith
  have i : Integrable (fun y => Real.exp ‖y‖ ^ k) p := by
    refine (hp.const_mul (Real.exp ((k : ℝ) ^ 2 / (4 * a)))).mono'
      (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact key y
  refine ⟨i, (integral_mono i (hp.const_mul _) key).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le

def Icross (p : Measure V) (F : Wv P V → X) (u : Z P V × V) : X := ∫ y, F (u, y) ∂p

/-- exponents after integration -/
def Kint (a C₁ : ℝ) (K : ℕ → ℕ) (n : ℕ) : ℕ :=
  K n + ⌈Real.exp ((K n : ℝ) ^ 2 / (4 * a)) * C₁⌉₊

lemma slice_bound {F : Wv P V → X} (hF : ContDiff ℝ ∞ F) (u : Z P V × V) (y : V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun u => F (u, y)) u‖ ≤ ‖iteratedFDeriv ℝ n F (u, y)‖ := by
  have nl : ‖ContinuousLinearMap.inl ℝ (Z P V × V) V‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]
  have h := norm_iFD_affine (ContinuousLinearMap.inl ℝ (Z P V × V) V) nl (0, y) (f := F)
    (s := univ) isOpen_univ hF.contDiffOn (a := u) (mem_univ _) n
  have e : ∀ u : Z P V × V, ContinuousLinearMap.inl ℝ (Z P V × V) V u + (0, y) = (u, y) := by
    intro u; simp
  simp only [e] at h
  exact h

lemma slice_meas {F : Wv P V → X} (hF : ContDiff ℝ ∞ F) (u : Z P V × V) (p : Measure V) (n : ℕ) :
    AEStronglyMeasurable (fun y => iteratedFDeriv ℝ n (fun u => F (u, y)) u) p := by
  have e : ∀ y : V, iteratedFDeriv ℝ n (fun u => F (u, y)) u
      = (iteratedFDeriv ℝ n F (u, y)).compContinuousLinearMap
          fun _ => ContinuousLinearMap.inl ℝ (Z P V × V) V := by
    intro y
    have hg : ContDiff ℝ ∞ fun w : Wv P V => F (w + (0, y)) :=
      hF.comp (contDiff_id.add contDiff_const)
    have h := (ContinuousLinearMap.inl ℝ (Z P V × V) V).iteratedFDeriv_comp_right hg u (i := n)
      (WithTop.coe_le_coe.2 le_top)
    have e1 : (fun w : Wv P V => F (w + (0, y))) ∘ ContinuousLinearMap.inl ℝ (Z P V × V) V
        = fun u => F (u, y) := by
      funext u; simp
    rw [e1] at h
    rw [h, iteratedFDeriv_comp_add_right]
    congr 2
    simp
  have c : Continuous fun y : V => iteratedFDeriv ℝ n F (u, y) :=
    (hF.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).comp (by fun_prop)
  have c' := (ContinuousMultilinearMap.compContinuousLinearMapL
    fun _ : Fin n => ContinuousLinearMap.inl ℝ (Z P V × V) V).continuous.comp c
  exact c'.aestronglyMeasurable.congr (Eventually.of_forall fun y => (e y).symm)

variable {p : Measure V} [IsProbabilityMeasure p] {a C₁ : ℝ} {F : Wv P V → X} {K : ℕ → ℕ}

lemma Icross_bound (ha : 0 < a) (hp : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p)
    (hC : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p ≤ C₁) (hF : ContDiff ℝ ∞ F)
    (hb : ∀ u ∈ d.dom, ∀ y, Bd K ((d.L + 3) * Real.exp ‖y‖) F (u, y)) :
    ContDiffOn ℝ ∞ (Icross p F) d.dom ∧ ∀ u ∈ d.dom, Bd (Kint a C₁ K) d.M (Icross p F) u := by
  have L1 := d.one_le
  set c : ℕ → V → ℝ := fun n y => (d.L + 3) ^ K n * Real.exp ‖y‖ ^ K n with hc
  have ci : ∀ n, Integrable (c n) p := fun n =>
    ((exp_moment ha hp hC (K n)).1).const_mul _
  have I := integral_contDiffOn (μ := p) d.isOpen_dom (f := fun u y => F (u, y)) (b := c) ci
    (fun y => (hF.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
    (fun i u _ => slice_meas hF u p i)
    (fun i y u hu => (slice_bound hF u y i).trans ((hb u hu y i).trans_eq (by rw [hc, mul_pow])))
  refine ⟨I.1, fun u hu n => (I.2 n u hu).trans ?_⟩
  rw [hc]
  simp only
  rw [integral_const_mul]
  have M2 := d.two_le_M
  have m := (exp_moment ha hp hC (K n)).2
  set q := Real.exp ((K n : ℝ) ^ 2 / (4 * a)) * C₁ with hq
  rw [Kint, pow_add, ← hq]
  refine mul_le_mul (pow_le_pow_left₀ (by linarith) (by unfold Data.M; linarith) _) ?_
    (integral_nonneg fun y => by positivity) (pow_nonneg (by linarith) _)
  exact m.trans ((Nat.le_ceil q).trans (nat_le_pow M2 _))

lemma Icross_fderiv (ha : 0 < a) (hp : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p)
    (hC : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p ≤ C₁) (hF : ContDiff ℝ ∞ F)
    (hb : ∀ u ∈ d.dom, ∀ y, Bd K ((d.L + 3) * Real.exp ‖y‖) F (u, y))
    {u : Z P V × V} (hu : u ∈ d.dom) (h : Lp V ⊤ P) (k : Lp ℝ ⊤ P) :
    Integrable (fun y => fderiv ℝ F (u, y) (dirv h k)) p ∧
      fderiv ℝ (Icross p F) u ((0, h, k), 0) = ∫ y, fderiv ℝ F (u, y) (dirv h k) ∂p := by
  have L1 := d.one_le
  set c : ℕ → V → ℝ := fun n y => (d.L + 3) ^ K n * Real.exp ‖y‖ ^ K n with hc
  have ci : ∀ n, Integrable (c n) p := fun n =>
    ((exp_moment ha hp hC (K n)).1).const_mul _
  have bd : ∀ i y, ∀ u ∈ d.dom, ‖iteratedFDeriv ℝ i (fun u => F (u, y)) u‖ ≤ c i y :=
    fun i y u hu => (slice_bound hF u y i).trans ((hb u hu y i).trans_eq (by rw [hc, mul_pow]))
  have sl : ∀ y, ContDiff ℝ ∞ fun u : Z P V × V => F (u, y) :=
    fun y => hF.comp (contDiff_id.prodMk contDiff_const)
  have m0 : ∀ u ∈ d.dom, AEStronglyMeasurable (fun y => F (u, y)) p := fun u _ =>
    (hF.continuous.comp (by fun_prop : Continuous fun y : V => (u, y))).aestronglyMeasurable
  have m1 : ∀ u ∈ d.dom, AEStronglyMeasurable (fun y => fderiv ℝ (fun u => F (u, y)) u) p := by
    intro u _
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    have : SecondCountableTopology V := secondCountable_of_proper
    have : SecondCountableTopologyEither V (Z P V × V →L[ℝ] X) :=
      secondCountableTopologyEither_of_left _ _
    have e : ∀ y : V, fderiv ℝ (fun u => F (u, y)) u
        = (fderiv ℝ F (u, y)).comp (ContinuousLinearMap.inl ℝ (Z P V × V) V) := by
      intro y
      exact ((hF.differentiable (by simp) (u, y)).hasFDerivAt.comp u
        (hasFDerivAt_prodMk_left u y)).fderiv
    have c1 : Continuous fun y : V => (fderiv ℝ F (u, y)).comp
        (ContinuousLinearMap.inl ℝ (Z P V × V) V) :=
      ((hF.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun y : V => (u, y))).clm_comp
        continuous_const
    exact c1.aestronglyMeasurable.congr (Eventually.of_forall fun y => (e y).symm)
  have S := integral_step (μ := p) (f := fun u y => F (u, y)) d.isOpen_dom (ci 0) (ci 1)
    (fun y => (sl y).contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) m0 m1
    (fun y u hu => by
      have h := bd 0 y u hu
      rwa [norm_iteratedFDeriv_zero] at h)
    (fun y u hu => by
      have h := bd 1 y u hu
      rwa [norm_iteratedFDeriv_one] at h) u hu
  have e : ∀ y : V, fderiv ℝ (fun u => F (u, y)) u ((0, h, k), 0) = fderiv ℝ F (u, y) (dirv h k) := by
    intro y
    have d1 := ((hF.differentiable (by simp) (u, y)).hasFDerivAt.comp u
      (hasFDerivAt_prodMk_left u y)).fderiv
    change fderiv ℝ (F ∘ fun u => (u, y)) u _ = _
    rw [d1]
    rfl
  have ib : Integrable (fun y => fderiv ℝ (fun u => F (u, y)) u) p := by
    refine (ci 1).mono' (m1 u hu) (Eventually.of_forall fun y => ?_)
    have h := bd 1 y u hu
    rwa [norm_iteratedFDeriv_one] at h
  refine ⟨(ib.apply_continuousLinearMap ((0, h, k), 0)).congr (Eventually.of_forall e), ?_⟩
  change fderiv ℝ (fun u => ∫ y, F (u, y) ∂p) u _ = _
  rw [S.fderiv, ContinuousLinearMap.integral_apply ib]
  exact integral_congr_ae (Eventually.of_forall e)

end cross

/-! ### composition with the labels -/

section pack

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u ↦ (u, Y)` as bounded labels, `Y` read from `u` -/
def packL (P : Measure Ω) [IsProbabilityMeasure P] (A : E →L[ℝ] Lp V ⊤ P) :
    E →L[ℝ] Lp (E × V) ⊤ P :=
  ((ContinuousLinearMap.inl ℝ E V).compLpL ⊤ P).comp (Lp.constL ⊤ P ℝ)
    + ((ContinuousLinearMap.inr ℝ E V).compLpL ⊤ P).comp A

lemma coe_packL (A : E →L[ℝ] Lp V ⊤ P) (u : E) : packL P A u =ᵐ[P] fun w => (u, A u w) := by
  have e : packL P A u = (ContinuousLinearMap.inl ℝ E V).compLp (Lp.const ⊤ P u)
      + (ContinuousLinearMap.inr ℝ E V).compLp (A u) := rfl
  rw [e]
  filter_upwards [Lp.coeFn_add ((ContinuousLinearMap.inl ℝ E V).compLp (Lp.const ⊤ P u))
      ((ContinuousLinearMap.inr ℝ E V).compLp (A u)),
    (ContinuousLinearMap.inl ℝ E V).coeFn_compLp (Lp.const ⊤ P u),
    (ContinuousLinearMap.inr ℝ E V).coeFn_compLp (A u),
    Lp.coeFn_const (p := ⊤) (μ := P) u] with w a b c d
  rw [a, Pi.add_apply, b, c, d]
  simp

lemma norm_packL_le (A : E →L[ℝ] Lp V ⊤ P) (hA : ‖A‖ ≤ 1) : ‖packL P A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  refine norm_le_of_ae (norm_nonneg _) ?_
  filter_upwards [coe_packL A u, ae_le_norm (A u)] with w h1 h2
  rw [h1, Prod.norm_def]
  exact max_le le_rfl (h2.trans ((A.le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg _) hA)))

end pack

/-! ### integration over the labels themselves -/

/-- `Y` read from `(b, Y, v, x)` -/
def AY : Z P V × V →L[ℝ] Lp V ⊤ P :=
  ((ContinuousLinearMap.fst ℝ (Lp V ⊤ P) (Lp ℝ ⊤ P)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Lp V ⊤ P × Lp ℝ ⊤ P))).comp (ContinuousLinearMap.fst ℝ (Z P V) V)

lemma norm_AY : ‖(AY : Z P V × V →L[ℝ] Lp V ⊤ P)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact (norm_fst_le u.1.2).trans ((norm_snd_le u.1).trans (norm_fst_le u))

/-- the region for `(u, y)` -/
def Data.domW : Set (Wv P V) := d.dom ×ˢ ball (0 : V) (d.L + 2)

lemma Data.isOpen_domW : IsOpen d.domW := d.isOpen_dom.prod isOpen_ball

lemma Data.convex_domW : Convex ℝ d.domW := d.convex_dom.prod (convex_ball _ _)

/-- the bounded labels which take their values in `domW` -/
def Data.labW : Set (Lp (Wv P V) ⊤ P) :=
  (((ContinuousLinearMap.fst ℝ ℝ (Lp V ⊤ P × Lp ℝ ⊤ P)).comp
      ((ContinuousLinearMap.fst ℝ (Z P V) V).comp (ContinuousLinearMap.fst ℝ (Z P V × V) V))
    ).compLpL ⊤ P) ⁻¹' ball (0 : Lp ℝ ⊤ P) d.beta ∩
  ((pY (P := P) (V := V)).compLpL ⊤ P) ⁻¹' ball (Lp.const ⊤ P d.X) 1 ∩
  ((pv (P := P) (V := V)).compLpL ⊤ P) ⁻¹' ball (0 : Lp (Lp ℝ ⊤ P) ⊤ P) 2 ∩
  ((px (P := P) (V := V)).compLpL ⊤ P) ⁻¹' ball (0 : Lp V ⊤ P) (d.L + 1) ∩
  ((py (P := P) (V := V)).compLpL ⊤ P) ⁻¹' ball (0 : Lp V ⊤ P) (d.L + 2)

lemma Data.isOpen_labW : IsOpen d.labW := by
  refine ((((isOpen_ball.preimage (ContinuousLinearMap.continuous _)).inter
    (isOpen_ball.preimage (ContinuousLinearMap.continuous _))).inter
    (isOpen_ball.preimage (ContinuousLinearMap.continuous _))).inter
    (isOpen_ball.preimage (ContinuousLinearMap.continuous _))).inter
    (isOpen_ball.preimage (ContinuousLinearMap.continuous _))

lemma ae_comp_ball {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {c : F} {r : ℝ} {f : Lp E ⊤ P}
    (h : L.compLpL ⊤ P f ∈ ball (Lp.const ⊤ P c) r) : ∀ᵐ w ∂P, L (f w) ∈ ball c r := by
  filter_upwards [ae_mem_ball h, L.coeFn_compLp f] with w a b
  rw [← b]; exact a

lemma Data.mem_of_labW {f : Lp (Wv P V) ⊤ P} (hf : f ∈ d.labW) : ∀ᵐ w ∂P, f w ∈ d.domW := by
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hf
  have z : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (g : Lp F ⊤ P),
      g ∈ ball (0 : Lp F ⊤ P) r → g ∈ ball (Lp.const ⊤ P (0 : F)) r := by
    intro F _ _ r g hg
    have : Lp.const ⊤ P (0 : F) = 0 := by
      change Lp.constL ⊤ P ℝ (0 : F) = 0
      exact map_zero _
    rwa [this]
  filter_upwards [ae_comp_ball _ (z _ _ h1), ae_comp_ball _ h2, ae_comp_ball _ (z _ _ h3),
    ae_comp_ball _ (z _ _ h4), ae_comp_ball _ (z _ _ h5)] with w a b c e g
  exact ⟨⟨a, b, c, e⟩, g⟩

lemma ball_const {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Lp F ⊤ P} {c : F}
    {r C : ℝ} (hC0 : 0 ≤ C) (h : ∀ᵐ w ∂P, ‖f w - c‖ ≤ C) (hC : C < r) :
    f ∈ ball (Lp.const ⊤ P c) r := by
  rw [mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_of_ae hC0 ?_) hC
  filter_upwards [h, Lp.coeFn_sub f (Lp.const ⊤ P c), Lp.coeFn_const (p := ⊤) (μ := P) c]
    with w a b e
  rw [b, Pi.sub_apply, e]
  exact a

lemma Data.pack_mem {u : Z P V × V} (hu : u ∈ d.dom) : packL P AY u ∈ d.labW := by
  have L1 := d.one_le
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : Wv P V →L[ℝ] F) (c : F)
      (r C : ℝ), 0 ≤ C → C < r → (∀ᵐ w ∂P, ‖M (u, u.1.2.1 w) - c‖ ≤ C) →
      M.compLpL ⊤ P (packL P AY u) ∈ ball (Lp.const ⊤ P c) r := by
    intro F _ _ M c r C h0 h1 h
    refine ball_const h0 ?_ h1
    filter_upwards [h, M.coeFn_compLp (packL P AY u), coe_packL (P := P) AY u] with w a b e
    change ‖M.compLp (packL P AY u) w - c‖ ≤ C
    rw [b, e]
    exact a
  have z : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (g : Lp F ⊤ P),
      g ∈ ball (Lp.const ⊤ P (0 : F)) r → g ∈ ball (0 : Lp F ⊤ P) r := by
    intro F _ _ r g hg
    have : Lp.const ⊤ P (0 : F) = 0 := by
      change Lp.constL ⊤ P ℝ (0 : F) = 0
      exact map_zero _
    rwa [this] at hg
  have b := d.norm_b hu
  have v := d.norm_v hu
  have x := d.norm_x hu
  have Y := d.norm_Y hu
  have YX : ‖u.1.2.1 - d.X‖ < 1 := by
    have h : dist u.1.2.1 d.X < 1 := hu.2.1
    rwa [dist_eq_norm] at h
  refine ⟨⟨⟨⟨z _ _ (key _ 0 _ ‖u.1.1‖ (norm_nonneg _) b (Eventually.of_forall fun w => ?_)),
    key _ d.X _ ‖u.1.2.1 - d.X‖ (norm_nonneg _) YX ?_⟩,
    z _ _ (key _ 0 _ ‖u.1.2.2‖ (norm_nonneg _) v (Eventually.of_forall fun w => ?_))⟩,
    z _ _ (key _ 0 _ ‖u.2‖ (norm_nonneg _) x (Eventually.of_forall fun w => ?_))⟩,
    z _ _ (key _ 0 _ ‖u.1.2.1‖ (norm_nonneg _) (Y.trans (by linarith)) ?_)⟩
  · change ‖u.1.1 - 0‖ ≤ _
    rw [sub_zero]
  · filter_upwards [ae_le_norm (u.1.2.1 - d.X), Lp.coeFn_sub u.1.2.1 d.X] with w h1 h2
    change ‖u.1.2.1 - d.X‖ ≤ ‖u.1.2.1 - d.X‖
    exact le_rfl
  · change ‖u.1.2.2 - 0‖ ≤ _
    rw [sub_zero]
  · change ‖u.2 - 0‖ ≤ _
    rw [sub_zero]
  · filter_upwards [ae_le_norm u.1.2.1] with w hw
    change ‖u.1.2.1 w - 0‖ ≤ _
    rwa [sub_zero]

end SGF.Pot
