module
public import Mathlib

/-!
# Bounds `‖Dⁿf‖ ≤ M ^ K n` with a universal exponent sequence
-/

@[expose] public section
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff Nat ENNReal
noncomputable section
namespace SGF.Bnd

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- all derivatives of `f` at `z` are bounded by powers of `M` -/
def Bd (K : ℕ → ℕ) (M : ℝ) (f : E → F) (z : E) : Prop := ∀ n, ‖iteratedFDeriv ℝ n f z‖ ≤ M ^ K n

/-- partial sums -/
def Ks (K : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), K i

lemma le_Ks (K : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) : K i ≤ Ks K n :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (K j)) (Finset.mem_range.2 (by omega))

variable {K K₁ K₂ : ℕ → ℕ} {M : ℝ} {f g : E → F} {z : E} {s : Set E}

lemma Bd.mono {K' : ℕ → ℕ} (h : Bd K M f z) (hM : 1 ≤ M) (hK : ∀ n, K n ≤ K' n) : Bd K' M f z :=
  fun n => (h n).trans (pow_le_pow_right₀ hM (hK n))

lemma two_mul_pow_le (hM : 2 ≤ M) (a : ℕ) : 2 * M ^ a ≤ M ^ (a + 1) := by
  rw [pow_succ, mul_comm (M ^ a)]
  exact mul_le_mul_of_nonneg_right hM (pow_nonneg (by linarith) _)

lemma nat_le_pow (hM : 2 ≤ M) (a : ℕ) : (a : ℝ) ≤ M ^ a := by
  have h1 : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
  calc (a : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast h1
    _ ≤ M ^ a := pow_le_pow_left₀ (by norm_num) hM a

lemma Bd_const {c : F} (hM : 1 ≤ M) (h : ‖c‖ ≤ M) : Bd (fun _ => 1) M (fun _ : E => c) z := by
  intro n
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_zero, pow_one]; exact h
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, norm_zero, pow_one]
    linarith

lemma Bd_clm (L : E →L[ℝ] F) (hM : 1 ≤ M) (hL : ‖L‖ ≤ M) (hz : ‖L z‖ ≤ M) :
    Bd (fun _ => 1) M L z := by
  intro n
  rw [pow_one]
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_zero]; exact hz
  rw [← norm_iteratedFDeriv_fderiv]
  have e : fderiv ℝ (L : E → F) = fun _ => L := funext fun x => L.fderiv
  rw [e]
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_zero]; exact hL
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, norm_zero]
    linarith

lemma iFD_eq (hs : IsOpen s) (hz : z ∈ s) (f : E → F) (n : ℕ) :
    iteratedFDerivWithin ℝ n f s z = iteratedFDeriv ℝ n f z :=
  iteratedFDerivWithin_of_isOpen n hs hz

lemma contDiffAt_of_on (hs : IsOpen s) (hz : z ∈ s) (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) :
    ContDiffAt ℝ n f z :=
  (hf.contDiffAt (hs.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)

lemma Bd_add (hs : IsOpen s) (hz : z ∈ s) (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hM : 2 ≤ M) (h1 : Bd K₁ M f z) (h2 : Bd K₂ M g z) :
    Bd (fun n => K₁ n + K₂ n + 1) M (fun x => f x + g x) z := by
  intro n
  have e : iteratedFDeriv ℝ n (fun x => f x + g x) z
      = iteratedFDeriv ℝ n f z + iteratedFDeriv ℝ n g z :=
    iteratedFDeriv_add_apply (contDiffAt_of_on hs hz hf n) (contDiffAt_of_on hs hz hg n)
  rw [e]
  have hM1 : 1 ≤ M := by linarith
  refine (norm_add_le _ _).trans ?_
  have a := (h1 n).trans (pow_le_pow_right₀ hM1 (Nat.le_add_right (K₁ n) (K₂ n)))
  have b := (h2 n).trans (pow_le_pow_right₀ hM1 (Nat.le_add_left (K₂ n) (K₁ n)))
  refine (add_le_add a b).trans ?_
  rw [← two_mul]
  exact two_mul_pow_le hM _

lemma Bd_neg (h : Bd K M f z) : Bd K M (fun x => -f x) z := by
  intro n
  have e : (fun x => -f x) = -f := rfl
  rw [e, iteratedFDeriv_neg_apply, norm_neg]
  exact h n

lemma Bd_sub (hs : IsOpen s) (hz : z ∈ s) (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hM : 2 ≤ M) (h1 : Bd K₁ M f z) (h2 : Bd K₂ M g z) :
    Bd (fun n => K₁ n + K₂ n + 1) M (fun x => f x - g x) z := by
  simp only [sub_eq_add_neg]
  exact Bd_add hs hz hf hg.neg hM h1 (Bd_neg h2)

/-- the exponents for a bounded bilinear operation -/
def Kmul (K₁ K₂ : ℕ → ℕ) (n : ℕ) : ℕ := n + (Ks K₁ n + Ks K₂ n)

lemma sum_choose_le (hM : 2 ≤ M) {n : ℕ} {a b : ℕ → ℝ} {A B : ℕ}
    (ha : ∀ i ≤ n, a i ≤ M ^ A) (hb : ∀ i ≤ n, b i ≤ M ^ B) (hb0 : ∀ i, 0 ≤ b i) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤ M ^ (n + (A + B)) := by
  have hM0 : 0 ≤ M := by linarith
  have : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i)
      ≤ (n.choose i : ℝ) * M ^ (A + B) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [mul_assoc, pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact mul_le_mul (ha i (by omega)) (hb _ (by omega)) (hb0 _) (pow_nonneg hM0 _)
  refine (Finset.sum_le_sum this).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, pow_add M n, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hM) n)
    (pow_nonneg hM0 _)

lemma Bd_bilin (B : F →L[ℝ] G →L[ℝ] H) (hB : ‖B‖ ≤ 1) {g : E → G} (hs : IsOpen s) (hz : z ∈ s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (hM : 2 ≤ M) (h1 : Bd K₁ M f z)
    (h2 : Bd K₂ M g z) : Bd (Kmul K₁ K₂) M (fun x => B (f x) (g x)) z := by
  intro n
  have hM1 : 1 ≤ M := by linarith
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one (hf.of_le
    (WithTop.coe_le_coe.2 le_top)) (hg.of_le (WithTop.coe_le_coe.2 le_top)) hs.uniqueDiffOn hz
    (le_refl (n : ℕ∞ω)) hB
  simp only [iFD_eq hs hz] at h
  refine h.trans (sum_choose_le hM (a := fun i => ‖iteratedFDeriv ℝ i f z‖)
    (b := fun i => ‖iteratedFDeriv ℝ i g z‖) (fun i hi => ?_) (fun i hi => ?_)
    (fun _ => norm_nonneg _))
  · exact (h1 i).trans (pow_le_pow_right₀ hM1 (le_Ks _ hi))
  · exact (h2 i).trans (pow_le_pow_right₀ hM1 (le_Ks _ hi))

/-- the exponents for a composition -/
def Kcomp (Kg Kf : ℕ → ℕ) (n : ℕ) : ℕ := n ! + Ks Kg n + n * Ks Kf n

lemma Bd_comp {g : F → G} {t : Set F} (ht : IsOpen t) (hs : IsOpen s) (hz : z ∈ s)
    (hg : ContDiffOn ℝ ∞ g t) (hf : ContDiffOn ℝ ∞ f s) (hst : MapsTo f s t) (hM : 2 ≤ M)
    (h1 : Bd K₁ M g (f z)) (h2 : Bd K₂ M f z) : Bd (Kcomp K₁ K₂) M (fun x => g (f x)) z := by
  intro n
  have hM1 : 1 ≤ M := by linarith
  have h := norm_iteratedFDerivWithin_comp_le (hg.of_le (WithTop.coe_le_coe.2 le_top))
    (hf.of_le (WithTop.coe_le_coe.2 le_top)) (le_refl (n : ℕ∞ω)) ht.uniqueDiffOn
    hs.uniqueDiffOn hst hz (C := M ^ Ks K₁ n) (D := M ^ Ks K₂ n)
    (fun i hi => by
      rw [iFD_eq ht (hst hz)]
      exact (h1 i).trans (pow_le_pow_right₀ hM1 (le_Ks _ hi)))
    (fun i hi1 hi => by
      rw [iFD_eq hs hz]
      refine (h2 i).trans ((pow_le_pow_right₀ hM1 (le_Ks _ hi)).trans ?_)
      exact le_self_pow₀ (one_le_pow₀ hM1) (by omega))
  rw [iFD_eq hs hz] at h
  refine h.trans ?_
  have e : M ^ Kcomp K₁ K₂ n = M ^ n ! * M ^ Ks K₁ n * (M ^ Ks K₂ n) ^ n := by
    rw [Kcomp, pow_add, pow_add, mul_comm n, pow_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (nat_le_pow hM _) (by positivity)) (by positivity)

lemma Bd_clm_comp (L : F →L[ℝ] G) (hs : IsOpen s) (hz : z ∈ s) (hf : ContDiffOn ℝ ∞ f s)
    (hM : 2 ≤ M) (hL : ‖L‖ ≤ M) (h : Bd K M f z) :
    Bd (fun n => K n + 1) M (fun x => L (f x)) z := by
  intro n
  have e := L.norm_iteratedFDeriv_comp_left (contDiffAt_of_on hs hz hf n) (le_refl (n : ℕ∞ω))
  refine e.trans ?_
  rw [pow_succ']
  exact mul_le_mul hL (h n) (norm_nonneg _) (by linarith)

/-- derivative bounds pass to the derivative -/
lemma Bd_fderiv (h : Bd K M f z) : Bd (fun n => K (n + 1)) M (fderiv ℝ f) z := by
  intro n
  rw [norm_iteratedFDeriv_fderiv]
  exact h (n + 1)

lemma Bd_of_fderiv (h0 : ‖f z‖ ≤ M ^ K₁ 0) (h : Bd K₂ M (fderiv ℝ f) z) (hM : 1 ≤ M) :
    Bd (fun n => K₁ 0 + Ks K₂ n) M f z := by
  intro n
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_zero]
    exact h0.trans (pow_le_pow_right₀ hM (Nat.le_add_right _ _))
  · rw [← norm_iteratedFDeriv_fderiv]
    exact (h n).trans (pow_le_pow_right₀ hM ((le_Ks K₂ (Nat.le_succ n)).trans
      (Nat.le_add_left _ _)))

/-! ### differentiation under the integral -/

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

lemma integral_step {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → α → G} (hs : IsOpen s) {b0 b1 : α → ℝ} (hb0 : Integrable b0 μ)
    (hb1 : Integrable b1 μ) (hf : ∀ a, ContDiffOn ℝ 1 (fun x => f x a) s)
    (hm0 : ∀ x ∈ s, AEStronglyMeasurable (f x) μ)
    (hm1 : ∀ x ∈ s, AEStronglyMeasurable (fun a => fderiv ℝ (fun x => f x a) x) μ)
    (h0 : ∀ a, ∀ x ∈ s, ‖f x a‖ ≤ b0 a)
    (h1 : ∀ a, ∀ x ∈ s, ‖fderiv ℝ (fun x => f x a) x‖ ≤ b1 a) :
    ∀ x ∈ s, HasFDerivAt (fun x => ∫ a, f x a ∂μ) (∫ a, fderiv ℝ (fun x => f x a) x ∂μ) x := by
  intro x hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x a => fderiv ℝ (fun x => f x a) x) (hs.mem_nhds hx) ?_ ?_ (hm1 x hx) ?_ hb1 ?_
  · filter_upwards [hs.mem_nhds hx] with y hy using hm0 y hy
  · exact hb0.mono' (hm0 x hx) (Eventually.of_forall fun a => h0 a x hx)
  · exact Eventually.of_forall fun a y hy => h1 a y hy
  · exact Eventually.of_forall fun a y hy =>
      (((hf a).contDiffAt (hs.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt

lemma integral_contDiffOn_aux (hs : IsOpen s) (n : ℕ) :
    ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (f : E → α → G) (b : ℕ → α → ℝ), (∀ i, Integrable (b i) μ) →
      (∀ a, ContDiffOn ℝ ∞ (fun x => f x a) s) →
      (∀ i, ∀ x ∈ s, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ i (fun x => f x a) x) μ) →
      (∀ i a, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (fun x => f x a) x‖ ≤ b i a) →
      ContDiffOn ℝ n (fun x => ∫ a, f x a ∂μ) s ∧
        ∀ x ∈ s, ‖iteratedFDeriv ℝ n (fun x => ∫ a, f x a ∂μ) x‖ ≤ ∫ a, b n a ∂μ := by
  induction n with
  | zero =>
    intro G _ _ _ f b hb hf hm hbd
    have m0 : ∀ x ∈ s, AEStronglyMeasurable (f x) μ := by
      intro x hx
      have h := (continuousMultilinearCurryFin0 ℝ E G).continuous.comp_aestronglyMeasurable
        (hm 0 x hx)
      exact h
    have n0 : ∀ a, ∀ x ∈ s, ‖f x a‖ ≤ b 0 a := by
      intro a x hx
      have h := hbd 0 a x hx
      rwa [norm_iteratedFDeriv_zero] at h
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      refine continuousOn_of_dominated m0 (fun x hx => Eventually.of_forall fun a => n0 a x hx)
        (hb 0) (Eventually.of_forall fun a => (hf a).continuousOn)
    · rw [norm_iteratedFDeriv_zero]
      exact norm_integral_le_of_norm_le (hb 0) (Eventually.of_forall fun a => n0 a x hx)
  | succ n ih =>
    intro G _ _ _ f b hb hf hm hbd
    set f' : E → α → E →L[ℝ] G := fun x a => fderiv ℝ (fun x => f x a) x with hf'
    have m0 : ∀ x ∈ s, AEStronglyMeasurable (f x) μ := by
      intro x hx
      exact (continuousMultilinearCurryFin0 ℝ E G).continuous.comp_aestronglyMeasurable (hm 0 x hx)
    have m1 : ∀ x ∈ s, AEStronglyMeasurable (f' x) μ := by
      intro x hx
      have h := (continuousMultilinearCurryFin1 ℝ E G).continuous.comp_aestronglyMeasurable
        (hm 1 x hx)
      refine h.congr (Eventually.of_forall fun a => ?_)
      refine ContinuousLinearMap.ext fun v => ?_
      exact iteratedFDeriv_one_apply _
    have d := integral_step (μ := μ) hs (hb 0) (hb 1)
      (fun a => (hf a).of_le (WithTop.coe_le_coe.2 le_top)) m0 m1
      (fun a x hx => by
        have h := hbd 0 a x hx
        rwa [norm_iteratedFDeriv_zero] at h)
      (fun a x hx => by
        have h := hbd 1 a x hx
        rwa [norm_iteratedFDeriv_one] at h)
    have hf2 : ∀ a, ContDiffOn ℝ ∞ (fun x => f' x a) s := fun a =>
      (hf a).fderiv_of_isOpen hs (by norm_num)
    have eqn : ∀ i a, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (fun x => f' x a) x‖
        = ‖iteratedFDeriv ℝ (i + 1) (fun x => f x a) x‖ :=
      fun i a x _ => norm_iteratedFDeriv_fderiv
    have m2 : ∀ i, ∀ x ∈ s,
        AEStronglyMeasurable (fun a => iteratedFDeriv ℝ i (fun x => f' x a) x) μ := by
      intro i x hx
      have h := (continuousMultilinearCurryRightEquiv' ℝ i E G).continuous
        |>.comp_aestronglyMeasurable (hm (i + 1) x hx)
      refine h.congr (Eventually.of_forall fun a => ?_)
      change (continuousMultilinearCurryRightEquiv' ℝ i E G)
          (iteratedFDeriv ℝ (i + 1) (fun x => f x a) x)
        = iteratedFDeriv ℝ i (fderiv ℝ (fun x => f x a)) x
      rw [iteratedFDeriv_succ_eq_comp_right]
      exact LinearIsometryEquiv.apply_symm_apply _ _
    have r := ih (E →L[ℝ] G) f' (fun i => b (i + 1)) (fun i => hb (i + 1)) hf2 m2
      (fun i a x hx => by rw [eqn i a x hx]; exact hbd (i + 1) a x hx)
    have de : ∀ x ∈ s, fderiv ℝ (fun x => ∫ a, f x a ∂μ) x = ∫ a, f' x a ∂μ :=
      fun x hx => (d x hx).fderiv
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨fun x hx => (d x hx).differentiableAt.differentiableWithinAt, fun h => ?_,
        r.1.congr de⟩
      exact absurd h (by simp)
    · rw [← norm_iteratedFDeriv_fderiv]
      have ev : fderiv ℝ (fun x => ∫ a, f x a ∂μ) =ᶠ[𝓝 x] fun x => ∫ a, f' x a ∂μ := by
        filter_upwards [hs.mem_nhds hx] with y hy using de y hy
      rw [(ev.iteratedFDeriv ℝ n).eq_of_nhds]
      exact r.2 x hx

/-- integrals of smooth functions with integrable derivative bounds -/
lemma integral_contDiffOn {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hs : IsOpen s) {f : E → α → G} {b : ℕ → α → ℝ} (hb : ∀ i, Integrable (b i) μ)
    (hf : ∀ a, ContDiffOn ℝ ∞ (fun x => f x a) s)
    (hm : ∀ i, ∀ x ∈ s, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ i (fun x => f x a) x) μ)
    (hbd : ∀ i a, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (fun x => f x a) x‖ ≤ b i a) :
    ContDiffOn ℝ ∞ (fun x => ∫ a, f x a ∂μ) s ∧
      ∀ n, ∀ x ∈ s, ‖iteratedFDeriv ℝ n (fun x => ∫ a, f x a ∂μ) x‖ ≤ ∫ a, b n a ∂μ :=
  ⟨contDiffOn_infty.2 fun n => (integral_contDiffOn_aux hs n G f b hb hf hm hbd).1,
    fun n => (integral_contDiffOn_aux hs n G f b hb hf hm hbd).2⟩

/-! ### composition operators on `L^∞` -/

section nem

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `f ↦ fi ∘ f` -/
def Nem (P : Measure Ω) (fi : E → F) (f : Lp E ⊤ P) : Lp F ⊤ P := by
  classical
  exact if h : MemLp (fun w => fi (f w)) ⊤ P then h.toLp _ else 0

lemma ae_le_norm (f : Lp E ⊤ P) : ∀ᵐ w ∂P, ‖f w‖ ≤ ‖f‖ := by
  have m := Lp.aestronglyMeasurable f
  have top : eLpNormEssSup (f : Ω → E) P ≠ ⊤ := by
    rw [← eLpNorm_exponent_top m]; exact Lp.eLpNorm_ne_top f
  filter_upwards [ae_le_eLpNormEssSup (f := (f : Ω → E)) (μ := P)] with w hw
  rw [Lp.norm_def, eLpNorm_exponent_top m]
  have := ENNReal.toReal_mono top hw
  rwa [toReal_eNorm] at this

lemma norm_le_of_ae {f : Lp E ⊤ P} {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ w ∂P, ‖f w‖ ≤ C) : ‖f‖ ≤ C := by
  have := Lp.norm_le_of_ae_bound (f := f) hC h
  simpa using this

variable {fi : E → F} {c : E} {R : ℝ} {s : Set E} {O : Set (Lp E ⊤ P)}

lemma ae_mem_ball {f : Lp E ⊤ P} (hf : f ∈ ball (Lp.const ⊤ P c) R) :
    ∀ᵐ w ∂P, f w ∈ ball c R := by
  rw [mem_ball, dist_eq_norm] at hf
  filter_upwards [ae_le_norm (f - Lp.const ⊤ P c), Lp.coeFn_sub f (Lp.const ⊤ P c),
    Lp.coeFn_const (p := ⊤) (μ := P) c] with w h1 h2 h3
  rw [h2, Pi.sub_apply, h3] at h1
  rw [mem_ball, dist_eq_norm]
  exact h1.trans_lt hf

lemma aesm_comp [CompleteSpace F] (hfi : ContinuousOn fi s) (os : IsOpen s) {f : Ω → E}
    (hf : AEStronglyMeasurable f P) (m : ∀ᵐ w ∂P, f w ∈ s) :
    AEStronglyMeasurable (fun w => fi (f w)) P := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c ∈ s := by
    obtain ⟨w, hw⟩ := m.exists
    exact ⟨_, hw⟩
  set f' := hf.mk f with hf'
  have sm : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  set S := f' ⁻¹' s with hS
  have mS : MeasurableSet S := by
    letI : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    exact sm.measurable os.measurableSet
  set f'' := S.piecewise f' (fun _ => c) with hf''
  have sm'' : StronglyMeasurable f'' := sm.piecewise mS stronglyMeasurable_const
  have mem : ∀ w, f'' w ∈ s := by
    intro w
    by_cases h : w ∈ S
    · rw [hf'', piecewise_eq_of_mem _ _ _ h]; exact h
    · rw [hf'', piecewise_eq_of_notMem _ _ _ h]; exact hc
  have sub : StronglyMeasurable fun w => (⟨f'' w, mem w⟩ : s) :=
    (Embedding.comp_stronglyMeasurable_iff IsEmbedding.subtypeVal).1 sm''
  have g : StronglyMeasurable fun w => fi (f'' w) :=
    (continuousOn_iff_continuous_domRestrict.1 hfi).comp_stronglyMeasurable sub
  refine g.aestronglyMeasurable.congr ?_
  filter_upwards [hf.ae_eq_mk, m] with w h1 h2
  have : w ∈ S := by rw [hS, mem_preimage, hf', ← h1]; exact h2
  rw [hf'', piecewise_eq_of_mem _ _ _ this, hf', ← h1]

variable [CompleteSpace F]

lemma memLp_nem (hfi : ContinuousOn fi s) (os : IsOpen s) (hm : ∀ f ∈ O, ∀ᵐ w ∂P, f w ∈ s)
    {C : ℝ} (hC : ∀ x ∈ s, ‖fi x‖ ≤ C) {f : Lp E ⊤ P} (hf : f ∈ O) : MemLp (fun w => fi (f w)) ⊤ P := by
  refine memLp_top_of_bound (aesm_comp hfi os (Lp.aestronglyMeasurable f) (hm f hf)) C ?_
  filter_upwards [hm f hf] with w h using hC _ h

lemma coe_Nem (hfi : ContinuousOn fi s) (os : IsOpen s) (hm : ∀ f ∈ O, ∀ᵐ w ∂P, f w ∈ s)
    {C : ℝ} (hC : ∀ x ∈ s, ‖fi x‖ ≤ C) {f : Lp E ⊤ P} (hf : f ∈ O) :
    Nem P fi f =ᵐ[P] fun w => fi (f w) := by
  classical
  rw [Nem, dite_eq_left (memLp_nem hfi os hm hC hf)]
  exact MemLp.coeFn_toLp _

lemma norm_Nem (hfi : ContinuousOn fi s) (os : IsOpen s) (hm : ∀ f ∈ O, ∀ᵐ w ∂P, f w ∈ s)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x ∈ s, ‖fi x‖ ≤ C) {f : Lp E ⊤ P} (hf : f ∈ O) :
    ‖Nem P fi f‖ ≤ C := by
  refine norm_le_of_ae hC0 ?_
  filter_upwards [coe_Nem hfi os hm hC hf, hm f hf] with w h1 h2
  rw [h1]
  exact hC _ h2

/-- pointwise application of an `L^∞` family of operators -/
def evB (P : Measure Ω) [IsProbabilityMeasure P] :
    Lp (E →L[ℝ] F) ⊤ P →L[ℝ] Lp E ⊤ P →L[ℝ] Lp F ⊤ P :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).holderL P ⊤ ⊤ ⊤

lemma norm_evB : ‖(evB P : Lp (E →L[ℝ] F) ⊤ P →L[ℝ] Lp E ⊤ P →L[ℝ] Lp F ⊤ P)‖ ≤ 1 :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).norm_holderL_le).trans ContinuousLinearMap.norm_id_le

lemma coe_evB (A : Lp (E →L[ℝ] F) ⊤ P) (h : Lp E ⊤ P) :
    evB P A h =ᵐ[P] fun w => A w (h w) := by
  exact (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).coeFn_holder (r := ⊤) A h

lemma hasFDerivAt_Nem (hfi : ContDiffOn ℝ ∞ fi s) (os : IsOpen s) (cs : Convex ℝ s)
    (oO : IsOpen O) (hm : ∀ f ∈ O, ∀ᵐ w ∂P, f w ∈ s) {C0 C1 C2 : ℝ}
    (h0 : ∀ x ∈ s, ‖fi x‖ ≤ C0) (h1 : ∀ x ∈ s, ‖fderiv ℝ fi x‖ ≤ C1)
    (h2 : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ fi) x‖ ≤ C2) {f : Lp E ⊤ P} (hf : f ∈ O) :
    HasFDerivAt (Nem P fi) (evB P (Nem P (fderiv ℝ fi) f)) f := by
  have cfi : ContinuousOn fi s := hfi.continuousOn
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ fi) s := hfi.fderiv_of_isOpen os (by norm_num)
  have cd : ContinuousOn (fderiv ℝ fi) s := hd.continuousOn
  have diff : ∀ x ∈ s, DifferentiableAt ℝ fi x := fun x hx =>
    (hfi.contDiffAt (os.mem_nhds hx)).differentiableAt (by simp)
  have diff2 : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ fi) x := fun x hx =>
    (hd.contDiffAt (os.mem_nhds hx)).differentiableAt (by simp)
  set C2' := max C2 0 with hC2'
  have lip : ∀ x ∈ s, ∀ y ∈ s, ‖fderiv ℝ fi y - fderiv ℝ fi x‖ ≤ C2' * ‖y - x‖ :=
    fun x hx y hy => cs.norm_image_sub_le_of_norm_fderiv_le diff2
      (fun z hz => (h2 z hz).trans (le_max_left _ _)) hx hy
  have rem : ∀ x ∈ s, ∀ y ∈ s,
      ‖fi y - fi x - fderiv ℝ fi x (y - x)‖ ≤ C2' * ‖y - x‖ * ‖y - x‖ := by
    intro x hx y hy
    have seg : segment ℝ x y ⊆ s := cs.segment_subset hx hy
    refine (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      («φ» := fderiv ℝ fi x) (f := fi) (f' := fderiv ℝ fi)
      (fun z hz => (diff z (seg hz)).hasFDerivAt.hasFDerivWithinAt) (fun z hz => ?_)
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    refine (lip x hx z (seg hz)).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    rw [← dist_eq_norm, ← dist_eq_norm]
    have := dist_add_dist_of_mem_segment hz
    rw [dist_comm z x, dist_comm y x, ← this]
    exact le_add_of_nonneg_right dist_nonneg
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : Lp E ⊤ P => ‖h‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound C2' ?_
  have ev : ∀ᶠ h in 𝓝 (0 : Lp E ⊤ P), f + h ∈ O := by
    have : Tendsto (fun h : Lp E ⊤ P => f + h) (𝓝 0) (𝓝 (f + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.eventually (oO.mem_nhds hf)
  filter_upwards [ev] with h hh
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc]
  refine norm_le_of_ae (mul_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))
    (norm_nonneg _)) ?_
  set A := Nem P (fderiv ℝ fi) f with hA
  filter_upwards [Lp.coeFn_sub (Nem P fi (f + h) - Nem P fi f) (evB P A h),
    Lp.coeFn_sub (Nem P fi (f + h)) (Nem P fi f), coe_Nem cfi os hm h0 hh, coe_Nem cfi os hm h0 hf,
    coe_evB A h, coe_Nem cd os hm h1 hf, Lp.coeFn_add f h, hm f hf, hm (f + h) hh,
    ae_le_norm h] with w a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  rw [a1, Pi.sub_apply, a2, Pi.sub_apply, a3, a4, a5, hA, a6]
  rw [a7, Pi.add_apply] at a9 ⊢
  have r := rem (f w) a8 (f w + h w) a9
  rw [add_sub_cancel_left] at r
  refine r.trans ?_
  gcongr

end nem

/-- composition operators are smooth, with the same derivative bounds -/
lemma Nem_contDiffOn {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Set E} (os : IsOpen s) (cs : Convex ℝ s) {O : Set (Lp E ⊤ P)} (oO : IsOpen O)
    (hm : ∀ f ∈ O, ∀ᵐ w ∂P, f w ∈ s) (C : ℕ → ℝ) (hC0 : ∀ i, 0 ≤ C i) (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (fi : E → F),
      ContDiffOn ℝ ∞ fi s → (∀ i, ∀ x ∈ s, ‖iteratedFDeriv ℝ i fi x‖ ≤ C i) →
      ∀ (D : ℕ → ℝ), (∀ i, D i = C i) →
      ContDiffOn ℝ n (Nem P fi) O ∧ ∀ f ∈ O, ‖iteratedFDeriv ℝ n (Nem P fi) f‖ ≤ C n := by
  induction n generalizing C with
  | zero =>
    intro F _ _ _ fi hfi hb D _
    have h0 : ∀ x ∈ s, ‖fi x‖ ≤ C 0 := fun x hx => by
      have h := hb 0 x hx
      rwa [norm_iteratedFDeriv_zero] at h
    have h1 : ∀ x ∈ s, ‖fderiv ℝ fi x‖ ≤ C 1 := fun x hx => by
      have h := hb 1 x hx
      rwa [norm_iteratedFDeriv_one] at h
    have h2 : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ fi) x‖ ≤ C 2 := fun x hx => by
      have h := hb 2 x hx
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
    refine ⟨?_, fun f hf => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact fun f hf => (hasFDerivAt_Nem hfi os cs oO hm h0 h1 h2 hf).continuousAt.continuousWithinAt
    · rw [norm_iteratedFDeriv_zero]
      exact norm_Nem hfi.continuousOn os hm (hC0 0) h0 hf
  | succ n ih =>
    intro F _ _ _ fi hfi hb D _
    have h0 : ∀ x ∈ s, ‖fi x‖ ≤ C 0 := fun x hx => by
      have h := hb 0 x hx
      rwa [norm_iteratedFDeriv_zero] at h
    have h1 : ∀ x ∈ s, ‖fderiv ℝ fi x‖ ≤ C 1 := fun x hx => by
      have h := hb 1 x hx
      rwa [norm_iteratedFDeriv_one] at h
    have h2 : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ fi) x‖ ≤ C 2 := fun x hx => by
      have h := hb 2 x hx
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
    have d : ∀ f ∈ O,
        HasFDerivAt (Nem P fi) (evB P (Nem P (fderiv ℝ fi) f)) f :=
      fun f hf => hasFDerivAt_Nem hfi os cs oO hm h0 h1 h2 hf
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ fi) s :=
      hfi.fderiv_of_isOpen os (by norm_num)
    have bd : ∀ i, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (fderiv ℝ fi) x‖ ≤ C (i + 1) :=
      fun i x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hb (i + 1) x hx
    have r := ih (fun i => C (i + 1)) (fun i => hC0 (i + 1)) (E →L[ℝ] F) (fderiv ℝ fi) hd bd
      (fun i => C (i + 1)) (fun _ => rfl)
    have cd : ContDiffOn ℝ n (fun f => evB P (Nem P (fderiv ℝ fi) f)) O :=
      ContDiffOn.continuousLinearMap_comp (evB (E := E) (F := F) P) r.1
    have de : ∀ f ∈ O,
        fderiv ℝ (Nem P fi) f = evB P (Nem P (fderiv ℝ fi) f) := fun f hf => (d f hf).fderiv
    refine ⟨?_, fun f hf => ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen oO]
      refine ⟨fun f hf => (d f hf).differentiableAt.differentiableWithinAt, fun h => ?_,
        cd.congr de⟩
      exact absurd h (by simp)
    · rw [← norm_iteratedFDeriv_fderiv]
      have ev : fderiv ℝ (Nem P fi) =ᶠ[𝓝 f] fun f => evB P (Nem P (fderiv ℝ fi) f) := by
        filter_upwards [oO.mem_nhds hf] with y hy using de y hy
      rw [(ev.iteratedFDeriv ℝ n).eq_of_nhds]
      have e := (evB P).norm_iteratedFDerivWithin_comp_left (f := Nem P (fderiv ℝ fi))
        (s := O) (x := f) (n := n) (r.1 f hf) oO.uniqueDiffOn hf
        le_rfl
      simp only [iFD_eq oO hf] at e
      refine e.trans ?_
      calc _ ≤ 1 * C (n + 1) := by
            exact mul_le_mul norm_evB (r.2 f hf) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _

lemma Nem_Bd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Set E} (os : IsOpen s) (cs : Convex ℝ s) {O : Set (Lp E ⊤ P)} (oO : IsOpen O)
    (hm : ∀ f ∈ O, ∀ᵐ w ∂P, f w ∈ s) [CompleteSpace F] {fi : E → F} (hfi : ContDiffOn ℝ ∞ fi s)
    (hM : 0 ≤ M) (hb : ∀ x ∈ s, Bd K M fi x) :
    ContDiffOn ℝ ∞ (Nem P fi) O ∧ ∀ f ∈ O, Bd K M (Nem P fi) f := by
  have h := fun n => Nem_contDiffOn (P := P) os cs oO hm (fun i => M ^ K i)
    (fun i => pow_nonneg hM _) n F fi hfi (fun i x hx => hb x hx i) _ (fun _ => rfl)
  exact ⟨contDiffOn_infty.2 fun n => (h n).1, fun f hf n => (h n).2 f hf⟩

end SGF.Bnd
