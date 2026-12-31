module
public import Mathlib
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Independent.MomentExpansion
public import SinkhornGradientFlow.Independent.MomentExpansionAlg
public import SinkhornGradientFlow.Independent.ExpansionDual
public import SinkhornGradientFlow.Independent.ExpansionMatch
public import SinkhornGradientFlow.Independent.ExpansionPartial
public import SinkhornGradientFlow.Flow.LabelPlan

/-!
# The remainder of the energy (Lemma C.2, last clause)
-/

@[expose] public section
open Set Metric Filter Topology MeasureTheory TauCeti
open scoped ContDiff Nat RealInnerProductSpace ENNReal
noncomputable section
set_option maxSynthPendingDepth 3
set_option maxRecDepth 4000
namespace SGF.Ident
open SGF.Pot SGF.Bnd SGF.Fml SGF.Mom SGF.Partial

/-- `t` times any power of the basic constant is small -/
lemma exists_t0 (C₀ : ℝ) (N : ℕ) : ∃ t₀ > (0 : ℝ), ∀ t, 0 < t → t < t₀ → ∀ L,
    L = C₀ * √(Real.log (1 / t)) → 1 ≤ L → t * (3 * (L + 3)) ^ N < 1 := by
  set c := 3 * (|C₀| + 3) with hc
  have h : Tendsto (fun s : ℝ => c ^ N * (s ^ N * Real.exp (-s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul (c ^ N)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (h.eventually_lt_const one_pos)
  refine ⟨Real.exp (-(max s₀ 1)), Real.exp_pos _, fun t ht htt L hL hL1 => ?_⟩
  set s := Real.log (1 / t) with hs
  have s1 : max s₀ 1 < s := by
    have h1 := Real.log_lt_log ht htt
    rw [Real.log_exp] at h1
    rw [hs, one_div, Real.log_inv]
    linarith
  have te : t = Real.exp (-s) := by
    rw [hs, one_div, Real.log_inv, neg_neg, Real.exp_log ht]
  have sge : 1 ≤ s := (le_max_right _ _).trans s1.le
  have sq : √s ≤ s := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have Le : L ≤ |C₀| * s := by
    rw [hL]
    exact mul_le_mul (le_abs_self _) sq (Real.sqrt_nonneg _) (abs_nonneg _)
  have b : 3 * (L + 3) ≤ c * s := by
    rw [hc]; nlinarith [abs_nonneg C₀]
  have h2 := hs₀ s ((le_max_left _ _).trans s1.le)
  refine lt_of_le_of_lt ?_ h2
  rw [te]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) b N)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow]
  ring

/-- the universal exponents of the self problem -/
def Ks0 : ℕ → ℕ := fun n => (KG n + 1) + (KBG n + 1) + ((KCG n + 1) + (KGy n + 1) + 1)

/-- the universal exponents of the cross problem -/
def Kc0 (a C₁ : ℝ) : ℕ → ℕ := fun n => Kint a C₁ KG n + Kint a C₁ KBG n + Kint a C₁ KCG n

def mc0 (a C₁ : ℝ) : ℕ := 5 + ⌈Mo a C₁⌉₊

/-- the power of the basic constant that `t` has to beat -/
def N0 (a C₁ : ℝ) : ℕ := max (N1 Ks0 5) (N1 (Kc0 a C₁) (mc0 a C₁)) + 2

lemma lt_beta {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (d : Data P V) {t : ℝ} {N n : ℕ}
    (hN : n + 2 ≤ N) (h : t * d.M ^ N < 1) :
    t < min d.beta ((d.M ^ (n + 1))⁻¹) := by
  have L1 := d.one_le
  have M2 := d.two_le_M
  have M0 : 0 < d.M := by linarith
  have M1 : 1 ≤ d.M := by linarith
  have h1 : t < (d.M ^ N)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (pow_pos M0 _)]; exact h
  refine lt_min (h1.trans_le ?_) (h1.trans_le (inv_anti₀ (pow_pos M0 _)
    (pow_le_pow_right₀ M1 (by omega))))
  unfold Data.beta
  refine inv_anti₀ (by positivity) ?_
  refine le_trans ?_ (pow_le_pow_right₀ M1 (show 2 ≤ N by omega))
  exact pow_le_pow_left₀ (by linarith) (by unfold Data.M; linarith) 2

variable {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

lemma lawOfBdd_meas (Y : Lp (EuclideanSpace ℝ ι) ⊤ P) : (lawOfBdd Y).meas = P.map Y := by
  unfold lawOfBdd
  rw [lawOf_meas]
  exact Measure.map_congr (MemLp.coeFn_toLp ((Lp.memLp Y).mono_exponent le_top))

/-- the data of the Gaussian moment bound on the target -/
structure Target (ι : Type) [Fintype ι] (a C₁ : ℝ) where
  p : PTwo (EuclideanSpace ℝ ι)
  ha : 0 < a
  int : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas
  le : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas ≤ C₁

variable {a C₁ : ℝ} (T : Target ι a C₁) (d : Data P (EuclideanSpace ℝ ι))

instance (T : Target ι a C₁) : IsProbabilityMeasure T.p.meas :=
  (T.p : ProbabilityMeasure (EuclideanSpace ℝ ι)).2

/-- the cross kernel -/
def Qc : Kern d := kerCross d T.p.meas T.ha T.int T.le

lemma Qc_K : (Qc T d).K = Kc0 a C₁ := rfl

lemma Qc_m : (Qc T d).m = mc0 a C₁ := rfl

lemma Qs_K : (kerSelf d).K = Ks0 := rfl

lemma Qs_m : (kerSelf d).m = 5 := rfl

/-- `t` is small enough for both problems -/
def Small (a C₁ : ℝ) (L t : ℝ) : Prop := t * (3 * (L + 3)) ^ N0 a C₁ < 1

variable {T d} {t : ℝ}

lemma small_s (h : Small a C₁ d.L t) : t < (kerSelf d).beta1 := by
  refine lt_beta d (n := N1 (kerSelf d).K (kerSelf d).m) (N := N0 a C₁) ?_ h
  rw [Qs_K, Qs_m]
  exact Nat.add_le_add_right (le_max_left _ _) 2

lemma small_c (h : Small a C₁ d.L t) : t < (Qc T d).beta1 := by
  refine lt_beta d (n := N1 (Qc T d).K (Qc T d).m) (N := N0 a C₁) ?_ h
  rw [Qc_K, Qc_m]
  exact Nat.add_le_add_right (le_max_right _ _) 2

/-- the parameters on which everything is smooth -/
def dom2 (d : Data P (EuclideanSpace ℝ ι)) :
    Set (Lp (EuclideanSpace ℝ ι) ⊤ P × EuclideanSpace ℝ ι) :=
  ball d.X 1 ×ˢ ball 0 (d.L + 1)

lemma isOpen_dom2 : IsOpen (dom2 d) := isOpen_ball.prod isOpen_ball

/-- `R = t⁻¹ (Rtay w_self - Rtay w_cross)` -/
def Rem (T : Target ι a C₁) (d : Data P (EuclideanSpace ℝ ι)) (t : ℝ)
    (z : Lp (EuclideanSpace ℝ ι) ⊤ P × EuclideanSpace ℝ ι) : ℝ :=
  t⁻¹ * (Rtay (kerSelf d).w t z - Rtay (Qc T d).w t z)

/-- `Γ = t⁻¹ (Rtay Gam_self - Rtay Gam_cross)` -/
def Gm (T : Target ι a C₁) (d : Data P (EuclideanSpace ℝ ι)) (t : ℝ)
    (z : Lp (EuclideanSpace ℝ ι) ⊤ P × EuclideanSpace ℝ ι) :
    Lp (EuclideanSpace ℝ ι) 2 P →L[ℝ] ℝ :=
  t⁻¹ • (Rtay (kerSelf d).Gam t z - Rtay (Qc T d).Gam t z)

/-- **The remainder of the energy is `Rem`.** -/
lemma remainder_eq (ε : Coeff) (ht : 0 < t) (hε : ε.1 = t⁻¹) (hs : Small a C₁ d.L t)
    {Y : Lp (EuclideanSpace ℝ ι) ⊤ P} (hY : Y ∈ ball d.X 1) {x : EuclideanSpace ℝ ι}
    (hx : ‖x‖ < d.L + 1) :
    remainderJ (EnU ι) ε (lawOfBdd Y) T.p x = Rem T d t (Y, x) := by
  classical
  have law : (lawOfBdd Y).meas = P.map Y := lawOfBdd_meas Y
  have ss := setting_self (d := d) hY
  have sc : Setting (Qc T d) Y T.p.meas := setting_cross (d := d) T.ha T.int T.le hY
  have es := logPartition_eq_w ss ε ht (small_s hs) hε (lawOfBdd Y) (lawOfBdd Y) law law hx
  have ec := logPartition_eq_w sc ε ht (small_c hs) hε (lawOfBdd Y) T.p law rfl hx
  have q1 : IsProbabilityMeasure (P.map Y) := law_prob Y
  set A : ℕ → ℝ := fun n => ev x (PowerSeries.coeff n (Wform P Y (P.map Y))) with hA
  set B : ℕ → ℝ := fun n => ev x (PowerSeries.coeff n (Wform P Y T.p.meas)) with hB
  have mJ : ∀ n, momentJ (EnU ι n) n (lawOfBdd Y).meas T.p.meas x = A n - B n := by
    intro n
    unfold EnU
    rw [law, momentJ_En, Jpoly, map_sub]
    rfl
  have sum50 : ∀ f : ℕ → ℝ, f 0 = 0 →
      ∑ n ∈ Finset.range 50, f n = ∑ n ∈ Finset.Icc 1 49, f n := by
    intro f f0
    have e : Finset.range 50 = insert 0 (Finset.Icc 1 49) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [e, Finset.sum_insert (by simp), f0, zero_add]
  have c0 : ∀ (ν : Measure (EuclideanSpace ℝ ι)) (Q : Kern d), Setting Q Y ν →
      PowerSeries.coeff 0 (Wform P Y ν) = 0 := fun ν Q s => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, cc_W s]
  have ry : ∀ (ν : Measure (EuclideanSpace ℝ ι)) (Q : Kern d), Setting Q Y ν →
      Rtay Q.w t (Y, x) = Q.w (t, (Y, x))
        - ∑ n ∈ Finset.Icc 1 49, t ^ n * ev x (PowerSeries.coeff n (Wform P Y ν)) := by
    intro ν Q s
    unfold Rtay
    rw [← sum50 (fun n => t ^ n * ev x (PowerSeries.coeff n (Wform P Y ν)))
      (by rw [c0 ν Q s, map_zero, mul_zero])]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [db_w s hx (Finset.mem_range.1 hn), smul_eq_mul]
    have : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have S1 : ∑ n ∈ Finset.Icc 1 49, ε.1⁻¹ ^ (n - 1)
        * momentJ (EnU ι n) n (lawOfBdd Y).meas T.p.meas x
      = t⁻¹ * (∑ n ∈ Finset.Icc 1 49, t ^ n * A n - ∑ n ∈ Finset.Icc 1 49, t ^ n * B n) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have n1 : n = (n - 1) + 1 := by
      have := (Finset.mem_Icc.1 hn).1; omega
    have p : t ^ n = t ^ (n - 1) * t := by rw [← pow_succ, ← n1]
    rw [mJ, hε, inv_inv, p]
    field_simp
  unfold remainderJ Rem energyJ
  rw [S1, es, ec, ry _ _ ss, ry _ _ sc, hε]
  ring

/-! ### bounds -/

lemma Rtay_w (ht : 0 < t) {Q : Kern d} (hb : t < Q.beta1) :
    ContDiffOn ℝ ∞ (Rtay Q.w t) (dom2 d) ∧
      ∀ m, ∀ z ∈ dom2 d, ‖iteratedFDeriv ℝ m (Rtay Q.w t) z‖
        ≤ t ^ 50 * d.M ^ Kw Q.K Q.m (m + 50) :=
  Rtay_bound (s := dom2 d) isOpen_dom2 Q.w_smooth ht hb d.two_le_M
    fun σ hσ z hz => Q.w_Bd _ ⟨⟨by linarith [hσ.1, Q.beta1_pos], hσ.2.trans_lt hb⟩, hz⟩

lemma Rtay_Gam (ht : 0 < t) {Q : Kern d} (hb : t < Q.beta1) :
    ContDiffOn ℝ ∞ (Rtay Q.Gam t) (dom2 d) ∧
      ∀ m, ∀ z ∈ dom2 d, ‖iteratedFDeriv ℝ m (Rtay Q.Gam t) z‖
        ≤ t ^ 50 * d.M ^ KGam Q.K Q.m (m + 50) :=
  Rtay_bound (s := dom2 d) isOpen_dom2 Q.Gam_smooth ht hb d.two_le_M
    fun σ hσ z hz => Q.Gam_Bd _ ⟨⟨by linarith [hσ.1, Q.beta1_pos], hσ.2.trans_lt hb⟩, hz⟩

/-- the difference of two functions with bounded derivatives -/
lemma diff_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set E} (os : IsOpen s) {f g : E → F} (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) {z : E} (hz : z ∈ s) (c : ℝ) (m : ℕ) {A B : ℝ}
    (h1 : ‖iteratedFDeriv ℝ m f z‖ ≤ A) (h2 : ‖iteratedFDeriv ℝ m g z‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun z => c • (f z - g z)) z‖ ≤ ‖c‖ * (A + B) := by
  have le : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have cf : ContDiffAt ℝ m f z := (hf.contDiffAt (os.mem_nhds hz)).of_le le
  have cg : ContDiffAt ℝ m g z := (hg.contDiffAt (os.mem_nhds hz)).of_le le
  have e : (fun z => c • (f z - g z)) = c • (f - g) := rfl
  have cfg : ContDiffAt ℝ m (f - g) z := cf.sub cg
  rw [e, iteratedFDeriv_const_smul_apply cfg, norm_smul, iteratedFDeriv_sub_apply cf cg]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)

lemma Rem_smooth (ht : 0 < t) (hs : Small a C₁ d.L t) :
    ContDiffOn ℝ ∞ (Rem T d t) (dom2 d) :=
  contDiffOn_const.mul ((Rtay_w ht (small_s hs)).1.sub (Rtay_w ht (small_c hs)).1)

lemma Gm_smooth (ht : 0 < t) (hs : Small a C₁ d.L t) :
    ContDiffOn ℝ ∞ (Gm T d t) (dom2 d) :=
  ((Rtay_Gam ht (small_s hs)).1.sub (Rtay_Gam ht (small_c hs)).1).const_smul _

lemma t_pow {t A B : ℝ} (ht : 0 < t) :
    ‖t⁻¹‖ * (t ^ 50 * A + t ^ 50 * B) = t ^ 49 * (A + B) := by
  rw [Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  field_simp

lemma Rem_bound (ht : 0 < t) (hs : Small a C₁ d.L t) (m : ℕ) {z} (hz : z ∈ dom2 d) :
    ‖iteratedFDeriv ℝ m (Rem T d t) z‖
      ≤ t ^ 49 * (d.M ^ Kw Ks0 5 (m + 50) + d.M ^ Kw (Kc0 a C₁) (mc0 a C₁) (m + 50)) := by
  have h1 := Rtay_w ht (small_s hs)
  have h2 := Rtay_w ht (small_c (T := T) hs)
  refine (diff_bound isOpen_dom2 h1.1 h2.1 hz t⁻¹ m (h1.2 m z hz) (h2.2 m z hz)).trans_eq ?_
  exact t_pow ht

lemma Gm_bound (ht : 0 < t) (hs : Small a C₁ d.L t) (m : ℕ) {z} (hz : z ∈ dom2 d) :
    ‖iteratedFDeriv ℝ m (Gm T d t) z‖
      ≤ t ^ 49 * (d.M ^ KGam Ks0 5 (m + 50) + d.M ^ KGam (Kc0 a C₁) (mc0 a C₁) (m + 50)) := by
  have h1 := Rtay_Gam ht (small_s hs)
  have h2 := Rtay_Gam ht (small_c (T := T) hs)
  refine (diff_bound isOpen_dom2 h1.1 h2.1 hz t⁻¹ m (h1.2 m z hz) (h2.2 m z hz)).trans_eq ?_
  exact t_pow ht

/-- the derivative of the remainder in the label factors through `L²` -/
lemma dY_Rtay (ht : 0 < t) {Q : Kern d} (hb : t < Q.beta1) (h : Lp (EuclideanSpace ℝ ι) ⊤ P)
    {z} (hz : z ∈ dom2 d) :
    fderiv ℝ (Rtay Q.w t) z (h, 0) = Rtay Q.Gam t z (incl P (EuclideanSpace ℝ ι) h) := by
  have O : IsOpen (Ioo (-Q.beta1) Q.beta1 ×ˢ dom2 d) := isOpen_Ioo.prod isOpen_dom2
  rw [fderiv_Rtay (s := dom2 d) isOpen_dom2 Q.w_smooth ht hb hz]
  have eq : EqOn (fun y => fderiv ℝ Q.w y (0, (h, 0)))
      (fun y => (ContinuousLinearMap.apply ℝ ℝ (incl P (EuclideanSpace ℝ ι) h)) (Q.Gam y))
      (Ioo (-Q.beta1) Q.beta1 ×ˢ dom2 d) := fun y hy => Q.dw hy h
  rw [Rtay_congr (s := dom2 d) isOpen_dom2 eq ht hb hz]
  exact Rtay_clm (s := dom2 d) isOpen_dom2 Q.Gam_smooth _ ht hb hz

lemma dY_Rem (ht : 0 < t) (hs : Small a C₁ d.L t) (h : Lp (EuclideanSpace ℝ ι) ⊤ P)
    {z} (hz : z ∈ dom2 d) :
    fderiv ℝ (Rem T d t) z (h, 0) = Gm T d t z (incl P (EuclideanSpace ℝ ι) h) := by
  have h1 := (Rtay_w ht (small_s hs)).1
  have h2 := (Rtay_w ht (small_c (T := T) hs)).1
  have d1 := (h1.contDiffAt (isOpen_dom2.mem_nhds hz)).differentiableAt (by simp)
  have d2 := (h2.contDiffAt (isOpen_dom2.mem_nhds hz)).differentiableAt (by simp)
  have H : HasFDerivAt (Rem T d t)
      (t⁻¹ • (fderiv ℝ (Rtay (kerSelf d).w t) z - fderiv ℝ (Rtay (Qc T d).w t) z)) z :=
    (d1.hasFDerivAt.sub d2.hasFDerivAt).const_mul t⁻¹
  rw [H.fderiv]
  change t⁻¹ * (fderiv ℝ (Rtay (kerSelf d).w t) z (h, 0)
    - fderiv ℝ (Rtay (Qc T d).w t) z (h, 0)) = _
  rw [dY_Rtay ht (small_s hs) h hz, dY_Rtay ht (small_c hs) h hz]
  rfl

/-- the derivative in the label of `D_x^j R`, bounded through `L²` -/
lemma dY_Dx (ht : 0 < t) (hs : Small a C₁ d.L t) {j : ℕ} (v : Fin j → EuclideanSpace ℝ ι)
    (h : Lp (EuclideanSpace ℝ ι) ⊤ P) {z} (hz : z ∈ dom2 d) :
    |fderiv ℝ (Dx j v (Rem T d t)) z (h, 0)|
      ≤ t ^ 49 * (d.M ^ KGam Ks0 5 (j + 50) + d.M ^ KGam (Kc0 a C₁) (mc0 a C₁) (j + 50))
        * ‖incl P (EuclideanSpace ℝ ι) h‖ * ∏ i, ‖v i‖ := by
  have cR := Rem_smooth (T := T) ht hs
  have O := isOpen_dom2 (d := d)
  rw [Dx_comm O cR j v h z hz, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)
    (f := Dx j v fun z => fderiv ℝ (Rem T d t) z (h, 0))]
  have cd := dir_smooth O cR (h, (0 : EuclideanSpace ℝ ι))
  refine (Dx_bound O cd j v hz 0).trans ?_
  rw [zero_add]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  set k := incl P (EuclideanSpace ℝ ι) h with hk
  have ev : (fun z => fderiv ℝ (Rem T d t) z (h, 0))
      =ᶠ[𝓝 z] (ContinuousLinearMap.apply ℝ ℝ k) ∘ Gm T d t := by
    filter_upwards [O.mem_nhds hz] with y hy
    exact dY_Rem ht hs h hy
  rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]
  have cg := (Gm_smooth (T := T) ht hs).contDiffAt (O.mem_nhds hz)
  refine ((ContinuousLinearMap.apply ℝ ℝ k).norm_iteratedFDeriv_comp_left cg
    (WithTop.coe_le_coe.2 le_top)).trans ?_
  have n : ‖ContinuousLinearMap.apply ℝ ℝ k‖ ≤ ‖k‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L => by
      rw [ContinuousLinearMap.apply_apply, mul_comm]
      exact L.le_opNorm k
  refine (mul_le_mul n (Gm_bound ht hs j hz) (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
  rw [mul_comm]

end SGF.Ident
