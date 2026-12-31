module

public import SinkhornGradientFlow.Independent.StartChi

/-! # The truncation `v̂` of the profile (lines 17306 to 17334): the pieces -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- the norm of a function that lives on a small set -/
lemma eLpNorm_le_of_indicator {F : Type*} [NormedAddCommGroup F] {μ : Measure ℝ} {f g : ℝ → F} {E : Set ℝ}
    (mE : MeasurableSet E) (mf : AEStronglyMeasurable f μ) (mg : AEStronglyMeasurable g μ) {a b : ℝ} (a0 : 0 ≤ a)
    (b0 : 0 ≤ b) (h : ∀ u, ‖f u‖ ≤ E.indicator (fun u => a + b * ‖g u‖) u) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal a * μ E ^ ((1 : ℝ) / 2)
      + ENNReal.ofReal b * (eLpNorm g 40 μ * μ E ^ ((19 : ℝ) / 40)) := by
  have h' : ∀ u, ‖f u‖ ≤ ‖E.indicator (fun u => a + b * ‖g u‖) u‖ := fun u =>
    (h u).trans (le_abs_self _)
  refine (eLpNorm_mono mf h').trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict mE.nullMeasurableSet]
  have mgr : AEStronglyMeasurable g (μ.restrict E) := mg.restrict
  have e : (fun u => a + b * ‖g u‖) = (fun _ => a) + b • fun u => ‖g u‖ := rfl
  rw [e]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · by_cases hE : μ.restrict E = 0
    · rw [hE, eLpNorm_measure_zero]
      exact zero_le
    rw [eLpNorm_const a two_ne_zero hE, Measure.restrict_apply_univ, Real.enorm_of_nonneg a0, ENNReal.toReal_ofNat]
  · rw [eLpNorm_const_smul, Real.enorm_of_nonneg b0, eLpNorm_norm g mgr]
    refine mul_le_mul_right ?_ _
    have q := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 40) (by norm_num) mgr
    rw [Measure.restrict_apply_univ] at q
    have x : (1 : ℝ) / (2 : ℝ≥0∞).toReal - 1 / (40 : ℝ≥0∞).toReal = 19 / 40 := by
      norm_num
    rw [x] at q
    exact q.trans (mul_le_mul_left (eLpNorm_mono_measure g Measure.restrict_le_self) _)

/-- subtracting the mean costs at most a factor two -/
lemma eLpNorm_sub_integral_le {f : ℝ → EuclideanSpace ℝ ι} (mf : AEStronglyMeasurable f (gaussianReal 0 1)) :
    eLpNorm (fun u => f u - ∫ x, f x ∂gaussianReal 0 1) 2 (gaussianReal 0 1) ≤ 2 * eLpNorm f 2 (gaussianReal 0 1) := by
  have e : (fun u => f u - ∫ x, f x ∂gaussianReal 0 1) = f - fun _ => ∫ x, f x ∂gaussianReal 0 1 := rfl
  rw [e, two_mul]
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl ?_)
  rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow, mul_one]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm mf]
  exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two

/-- Markov's inequality for the set where the truncation acts -/
lemma measure_large_le {f : ℝ → EuclideanSpace ℝ ι} (mf : AEStronglyMeasurable f (gaussianReal 0 1)) {a N : ℝ}
    (a0 : 0 < a) (N0 : 0 ≤ N) (h : eLpNorm f 40 (gaussianReal 0 1) ≤ ENNReal.ofReal N) :
    gaussianReal 0 1 {u | a < ‖f u‖} ≤ ENNReal.ofReal ((N / a) ^ 40) := by
  have m := meas_ge_le_mul_pow_eLpNorm_eNorm (gaussianReal 0 1) (p := 40) (by norm_num) (by simp) (f := f)
    (ε := ENNReal.ofReal a) (ENNReal.ofReal_pos.2 a0).ne' (by simp)
  have sub : {u | a < ‖f u‖} ⊆ {u | ENNReal.ofReal a ≤ ‖f u‖ₑ} := fun u (hu : a < ‖f u‖) => by
    change ENNReal.ofReal a ≤ ‖f u‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hu.le
  have t : (40 : ℝ≥0∞).toReal = (40 : ℕ) := by norm_num
  rw [t, ENNReal.rpow_natCast, ENNReal.rpow_natCast] at m
  refine (measure_mono sub).trans (m.trans ?_)
  refine (mul_le_mul_right (pow_le_pow_left₀ zero_le h 40) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos a0, ← ENNReal.ofReal_pow (inv_nonneg.2 a0.le), ← ENNReal.ofReal_pow N0,
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 a0.le) _), ← mul_pow, inv_mul_eq_div]

/-- the powers of `γ(E)` -/
lemma rpow_measure_le {m : ℝ≥0∞} {K ℓ : ℝ} (K0 : 0 ≤ K) (ℓ0 : 0 < ℓ) (h : m ≤ ENNReal.ofReal (K ^ 40 * ℓ ^ 2)) :
    m ^ ((1 : ℝ) / 2) ≤ ENNReal.ofReal (K ^ 20 * ℓ) ∧
      m ^ ((19 : ℝ) / 40) ≤ ENNReal.ofReal (K ^ 19 * ℓ ^ (0.95 : ℝ)) := by
  have p0 : 0 ≤ K ^ 40 * ℓ ^ 2 := by positivity
  have key : ∀ (e : ℝ) (n j : ℕ), 0 ≤ e → (40 : ℝ) * e = n → (2 : ℝ) * e = j / 20 →
      m ^ e ≤ ENNReal.ofReal (K ^ n * ℓ ^ ((j : ℝ) / 20)) := fun e n j e0 en ej => by
    refine (ENNReal.rpow_le_rpow h e0).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg p0 e0, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast K 40, ← Real.rpow_natCast ℓ 2, ← Real.rpow_mul K0, ← Real.rpow_mul ℓ0.le]
    push_cast
    rw [en, ej, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · have a := key (1 / 2) 20 20 (by norm_num) (by norm_num) (by norm_num)
    have b : ((20 : ℕ) : ℝ) / 20 = 1 := by norm_num
    rwa [b, Real.rpow_one] at a
  · have a := key (19 / 40) 19 19 (by norm_num) (by norm_num) (by norm_num)
    have b : ((19 : ℕ) : ℝ) / 20 = 0.95 := by norm_num
    rwa [b] at a

/-! ### the dilated truncation -/

/-- `ℓ^β` with `β = 0.95` -/
@[expose] def trS (B α T τ : ℝ) : ℝ := ell B α T τ ^ (0.95 : ℝ)

/-- `ℓ^β χ(v/ℓ^β)` -/
@[expose] def trW (B α T : ℝ) (v : ℝ → ℝ → EuclideanSpace ℝ ι) (τ u : ℝ) : EuclideanSpace ℝ ι :=
  trS B α T τ • chi ((trS B α T τ)⁻¹ • v τ u)

/-- its derivative in time -/
@[expose] def trW1 (B α T : ℝ) (v v₁ : ℝ → ℝ → EuclideanSpace ℝ ι) (τ u : ℝ) : EuclideanSpace ℝ ι :=
  (trS B α T τ * (0.95 * ellRate B τ)) •
      (chi ((trS B α T τ)⁻¹ • v τ u) - chiD ((trS B α T τ)⁻¹ • v τ u) ((trS B α T τ)⁻¹ • v τ u))
    + chiD ((trS B α T τ)⁻¹ • v τ u) (v₁ τ u)

variable {B α T H : ℝ} {v v₁ : ℝ → ℝ → EuclideanSpace ℝ ι}

lemma trS_pos (α0 : 0 < α) (τ : ℝ) : 0 < trS B α T τ := Real.rpow_pos_of_pos (ell_pos α0) _

lemma continuous_trS : Continuous (trS B α T) :=
  (continuous_ell B α T).rpow_const fun _ => .inr (by norm_num)

lemma continuous_trz (α0 : 0 < α) (cv : Continuous (Function.uncurry v)) :
    Continuous fun p : ℝ × ℝ => (trS B α T p.1)⁻¹ • v p.1 p.2 :=
  ((continuous_trS.comp continuous_fst).inv₀ fun p => (trS_pos α0 p.1).ne').smul cv

lemma continuous_trW (α0 : 0 < α) (cv : Continuous (Function.uncurry v)) :
    Continuous fun p : ℝ × ℝ => trW B α T v p.1 p.2 :=
  (continuous_trS.comp continuous_fst).smul (continuous_chi.comp (continuous_trz α0 cv))

lemma continuous_chiD {X : Type*} [TopologicalSpace X] {z w : X → EuclideanSpace ℝ ι} (cz : Continuous z)
    (cw : Continuous w) : Continuous fun p => chiD (z p) (w p) := by
  unfold chiD
  have n : Continuous fun p => ‖z p‖ ^ 2 := cz.norm.pow 2
  exact ((continuous_chiH.comp n).smul cw).add
    (((continuous_const.mul (continuous_deriv_chiH.comp n)).mul (cz.inner cw)).smul cz)

/-- measurability of the formula for the derivative, for any continuous arguments -/
lemma measurable_form {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {a : X → ℝ} (ma : Measurable a) {z w : X → EuclideanSpace ℝ ι} (cz : Continuous z) (cw : Continuous w) :
    Measurable fun p => a p • (chi (z p) - chiD (z p) (z p)) + chiD (z p) (w p) := by
  have c1 : Continuous fun p => chiD (z p) (z p) := continuous_chiD cz cz
  have b : Continuous fun p => chi (z p) - chiD (z p) (z p) := (continuous_chi.comp cz).sub c1
  have c : Continuous fun p => chiD (z p) (w p) := continuous_chiD cz cw
  exact (ma.smul b.measurable).add c.measurable

lemma measurable_trW1 (α0 : 0 < α) (cv : Continuous (Function.uncurry v)) (cv₁ : Continuous (Function.uncurry v₁)) :
    Measurable fun p : ℝ × ℝ => trW1 B α T v v₁ p.1 p.2 := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ × ℝ → EuclideanSpace ℝ ι, z = fun p => (trS B α T p.1)⁻¹ • v p.1 p.2 := ⟨_, rfl⟩
  have cz : Continuous z := hz ▸ continuous_trz α0 cv
  have a : Measurable fun p : ℝ × ℝ => trS B α T p.1 * (0.95 * ellRate B p.1) :=
    (continuous_trS.measurable.comp measurable_fst).mul (((measurable_ellRate B).comp measurable_fst).const_mul _)
  have h := measurable_form a cz (w := fun p : ℝ × ℝ => v₁ p.1 p.2) cv₁
  have e : (fun p : ℝ × ℝ => trW1 B α T v v₁ p.1 p.2) = fun p => (trS B α T p.1 * (0.95 * ellRate B p.1)) •
      (chi (z p) - chiD (z p) (z p)) + chiD (z p) (v₁ p.1 p.2) := funext fun p => by
    rw [hz, trW1]
  rw [e]
  exact h

lemma norm_trW_le (α0 : 0 < α) (τ u : ℝ) : ‖trW B α T v τ u‖ ≤ trS B α T τ := by
  unfold trW
  rw [norm_smul, Real.norm_of_nonneg (trS_pos α0 τ).le]
  exact mul_le_of_le_one_right (trS_pos α0 τ).le (norm_chi_le _)

lemma abs_rate_le (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (τ : ℝ) : |0.95 * ellRate B τ| ≤ 2 := by
  have r : 0 ≤ ellRate B τ ∧ ellRate B τ ≤ 2.1 := by
    unfold ellRate
    split_ifs
    · norm_num
      exact ⟨sq_nonneg _, by nlinarith⟩
    · norm_num
  rw [abs_of_nonneg (mul_nonneg (by norm_num) r.1)]
  have := r.2
  norm_num at this ⊢
  linarith

lemma norm_trW1_le (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (α0 : 0 < α) (H0 : 0 ≤ H)
    (hH : ∀ s, 0 ≤ s → |deriv chiH s| ≤ H) (τ u : ℝ) :
    ‖trW1 B α T v v₁ τ u‖ ≤ 4 * H * trS B α T τ + (1 + 2 * H) * ‖v₁ τ u‖ := by
  unfold trW1
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_chiD_le H0 hH _ _))
  have s0 := trS_pos (B := B) (T := T) α0 τ
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos s0]
  have a := mul_le_mul (mul_le_mul_of_nonneg_left (abs_rate_le hB1 hB2 τ) s0.le)
    (norm_chi_sub_le H0 hH ((trS B α T τ)⁻¹ • v τ u)) (norm_nonneg _) (mul_nonneg s0.le two_pos.le)
  refine a.trans (le_of_eq ?_)
  ring

lemma hasDerivAt_trW (hB1 : 1 < B ^ 2) (α0 : 0 < α) (dv : ∀ τ u, HasDerivAt (fun s => v s u) (v₁ τ u) τ) (u : ℝ)
    {τ : ℝ} (τ0 : τ ≠ 0) : HasDerivAt (fun x => trW B α T v x u) (trW1 B α T v v₁ τ u) τ := by
  have s0 := trS_pos (B := B) (T := T) α0 τ
  have q : trS B α T τ ≠ 0 := s0.ne'
  have ds : HasDerivAt (trS B α T) (0.95 * ellRate B τ * trS B α T τ) τ :=
    hasDerivAt_ell_rpow (B := B) (α := α) (T := T) (β := 0.95) hB1 α0 τ0
  have dz : HasDerivAt (fun x => (trS B α T x)⁻¹ • v x u)
      ((trS B α T τ)⁻¹ • v₁ τ u - (0.95 * ellRate B τ) • ((trS B α T τ)⁻¹ • v τ u)) τ := by
    refine ((ds.inv q).smul (dv τ u)).congr_deriv ?_
    rw [smul_smul, sub_eq_add_neg, ← neg_smul]
    simp only [Pi.inv_apply]
    congr 2
    field_simp
  refine (ds.smul (hasDerivAt_chi dz)).congr_deriv ?_
  have lin : ∀ (y w : EuclideanSpace ℝ ι) (a b : ℝ), chiD y (a • w - b • y) = a • chiD y w - b • chiD y y := by
    intro y w a b
    unfold chiD
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    module
  unfold trW1
  rw [lin, smul_sub (trS B α T τ), smul_smul, smul_smul, mul_inv_cancel₀ q, one_smul]
  module

lemma trW_prim (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (α0 : 0 < α) (H0 : 0 ≤ H)
    (hH : ∀ s, 0 ≤ s → |deriv chiH s| ≤ H) (cv : Continuous (Function.uncurry v))
    (cv₁ : Continuous (Function.uncurry v₁)) (dv : ∀ τ u, HasDerivAt (fun s => v s u) (v₁ τ u) τ) (u : ℝ) {r b : ℝ}
    (rb : r ≤ b) : IntervalIntegrable (fun x => trW1 B α T v v₁ x u) volume r b ∧
      trW B α T v b u - trW B α T v r u = ∫ x in r..b, trW1 B α T v v₁ x u := by
  have ii : IntervalIntegrable (fun x => trW1 B α T v v₁ x u) volume r b := by
    have c : Continuous fun x => 4 * H * trS B α T x + (1 + 2 * H) * ‖v₁ x u‖ :=
      (continuous_trS.const_mul _).add ((cv₁.comp (Continuous.prodMk_left u)).norm.const_mul _)
    exact (c.intervalIntegrable (μ := volume) r b).mono_fun'
      ((measurable_trW1 α0 cv cv₁).comp (measurable_prodMk_right (y := u))).aestronglyMeasurable
      (.of_forall fun x => norm_trW1_le hB1 hB2 α0 H0 hH x u)
  refine ⟨ii, ?_⟩
  exact (MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun x => trW B α T v x u)
    (fun x => trW1 B α T v v₁ x u) rb (countable_singleton (0 : ℝ))
    ((continuous_trW α0 cv).comp (Continuous.prodMk_left u)).continuousOn
    (fun x hx => hasDerivAt_trW hB1 α0 dv u (fun h => hx.2 h)) ii).symm

/-- the hypothesis of local boundedness in `L^40` -/
@[expose] def LocBdd (T : ℝ) (v v₁ : ℝ → ℝ → EuclideanSpace ℝ ι) : Prop :=
  ∀ r, ∃ M : ℝ, ∀ τ ∈ Icc r T,
    eLpNorm (v τ) 40 (gaussianReal 0 1) + eLpNorm (v₁ τ) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal M

lemma integrable_of_locBdd (cv : Continuous (Function.uncurry v)) (cv₁ : Continuous (Function.uncurry v₁))
    (loc : LocBdd T v v₁) {τ : ℝ} (τT : τ ≤ T) :
    Integrable (v τ) (gaussianReal 0 1) ∧ Integrable (v₁ τ) (gaussianReal 0 1) := by
  obtain ⟨M, hM⟩ := loc τ
  have h := hM τ ⟨le_rfl, τT⟩
  have a : MemLp (v τ) 40 (gaussianReal 0 1) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ((le_self_add.trans h).trans_lt ENNReal.ofReal_lt_top)
  have b : MemLp (v₁ τ) 40 (gaussianReal 0 1) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ((le_add_self.trans h).trans_lt ENNReal.ofReal_lt_top)
  exact ⟨a.integrable (by norm_num), b.integrable (by norm_num)⟩

lemma integrable_trW (α0 : 0 < α) (cv : Continuous (Function.uncurry v)) (τ : ℝ) :
    Integrable (trW B α T v τ) (gaussianReal 0 1) :=
  (integrable_const (trS B α T τ)).mono'
    ((continuous_trW α0 cv).comp (Continuous.prodMk_right τ)).aestronglyMeasurable
    (.of_forall (norm_trW_le α0 τ))

lemma integrable_trW1 (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (α0 : 0 < α) (H0 : 0 ≤ H)
    (hH : ∀ s, 0 ≤ s → |deriv chiH s| ≤ H) (cv : Continuous (Function.uncurry v))
    (cv₁ : Continuous (Function.uncurry v₁)) {τ : ℝ} (h : Integrable (v₁ τ) (gaussianReal 0 1)) :
    Integrable (trW1 B α T v v₁ τ) (gaussianReal 0 1) :=
  ((integrable_const (4 * H * trS B α T τ)).add (h.norm.const_mul (1 + 2 * H))).mono'
    ((measurable_trW1 α0 cv cv₁).comp (measurable_prodMk_left (x := τ))).aestronglyMeasurable
    (.of_forall (norm_trW1_le hB1 hB2 α0 H0 hH τ))

/-- integrability in both variables -/
lemma integrable_prod_tr (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (α0 : 0 < α) (H0 : 0 ≤ H)
    (hH : ∀ s, 0 ≤ s → |deriv chiH s| ≤ H) (cv : Continuous (Function.uncurry v))
    (cv₁ : Continuous (Function.uncurry v₁)) (loc : LocBdd T v v₁) {r b : ℝ} (rb : r ≤ b) (bT : b ≤ T) :
    Integrable (fun p : ℝ × ℝ => v₁ p.1 p.2) ((volume.restrict (Ioc r b)).prod (gaussianReal 0 1)) ∧
      Integrable (fun p : ℝ × ℝ => trW1 B α T v v₁ p.1 p.2) ((volume.restrict (Ioc r b)).prod (gaussianReal 0 1)) := by
  obtain ⟨M, hM⟩ := loc r
  have one : ∀ τ ∈ Ioc r b, ∫ u, ‖v₁ τ u‖ ∂gaussianReal 0 1 ≤ max M 0 := fun τ hτ => by
    have h := hM τ ⟨hτ.1.le, hτ.2.trans bT⟩
    have m : AEStronglyMeasurable (v₁ τ) (gaussianReal 0 1) :=
      (cv₁.comp (Continuous.prodMk_right τ)).aestronglyMeasurable
    have a : eLpNorm (v₁ τ) 1 (gaussianReal 0 1) ≤ ENNReal.ofReal (max M 0) :=
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 40)).trans
        ((le_add_self.trans h).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    rw [integral_norm_eq_lintegral_eNorm m, ← eLpNorm_one_eq_lintegral_eNorm m]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) a
  have ip : Integrable (fun p : ℝ × ℝ => v₁ p.1 p.2) ((volume.restrict (Ioc r b)).prod (gaussianReal 0 1)) := by
    have m : AEStronglyMeasurable (fun p : ℝ × ℝ => v₁ p.1 p.2)
        ((volume.restrict (Ioc r b)).prod (gaussianReal 0 1)) := cv₁.aestronglyMeasurable
    refine (integrable_prod_iff m).2 ⟨?_, ?_⟩
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ =>
        (integrable_of_locBdd cv cv₁ loc (hτ.2.trans bT)).2
    · refine (integrable_const (max M 0)).mono' m.norm.integral_prod_right' ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact one τ hτ
  refine ⟨ip, ?_⟩
  have ib : Integrable (fun p : ℝ × ℝ => 4 * H * trS B α T p.1)
      ((volume.restrict (Ioc r b)).prod (gaussianReal 0 1)) :=
    Integrable.comp_fst ((continuous_trS.const_mul (4 * H)).integrableOn_Ioc) _
  exact (ib.add (ip.norm.const_mul (1 + 2 * H))).mono' (measurable_trW1 α0 cv cv₁).aestronglyMeasurable
    (.of_forall fun p => norm_trW1_le hB1 hB2 α0 H0 hH _ _)

/-- the primitive of the mean -/
lemma trW_mean (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (α0 : 0 < α) (H0 : 0 ≤ H)
    (hH : ∀ s, 0 ≤ s → |deriv chiH s| ≤ H) (cv : Continuous (Function.uncurry v))
    (cv₁ : Continuous (Function.uncurry v₁)) (dv : ∀ τ u, HasDerivAt (fun s => v s u) (v₁ τ u) τ)
    (loc : LocBdd T v v₁) {r b : ℝ} (rb : r ≤ b) (bT : b ≤ T) :
    IntervalIntegrable (fun x => ∫ u, trW1 B α T v v₁ x u ∂gaussianReal 0 1) volume r b ∧
      ∫ x in r..b, ∫ u, trW1 B α T v v₁ x u ∂gaussianReal 0 1
        = (∫ u, trW B α T v b u ∂gaussianReal 0 1) - ∫ u, trW B α T v r u ∂gaussianReal 0 1 := by
  have ip := (integrable_prod_tr hB1 hB2 α0 H0 hH cv cv₁ loc rb bT).2
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le rb]
    exact ip.integral_prod_left
  rw [intervalIntegral.integral_of_le rb]
  have sw := integral_integral_swap (f := fun x u => trW1 B α T v v₁ x u) ip
  rw [sw, ← integral_sub (integrable_trW α0 cv b) (integrable_trW α0 cv r)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le rb, (trW_prim hB1 hB2 α0 H0 hH cv cv₁ dv u rb).2]

/-- the derivative of a centred family is centred at almost every time -/
lemma ae_integral_deriv_eq_zero (cv : Continuous (Function.uncurry v)) (cv₁ : Continuous (Function.uncurry v₁))
    (dv : ∀ τ u, HasDerivAt (fun s => v s u) (v₁ τ u) τ) (cen : ∀ τ, ∫ u, v τ u ∂gaussianReal 0 1 = 0)
    (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (loc : LocBdd T v v₁) :
    ∀ᵐ τ, τ < T → ∫ u, v₁ τ u ∂gaussianReal 0 1 = 0 := by
  obtain ⟨H, H0, hH⟩ := exists_deriv_chiH_bound
  have each : ∀ n : ℕ, ∀ᵐ τ, τ ∈ Ioo (-(n : ℝ)) T → ∫ u, v₁ τ u ∂gaussianReal 0 1 = 0 := by
    intro n
    rcases le_or_gt T (-(n : ℝ)) with h | nT
    · exact .of_forall fun τ hτ => absurd (hτ.1.trans hτ.2) (not_lt.2 h)
    set g : ℝ → EuclideanSpace ℝ ι := fun τ => ∫ u, v₁ τ u ∂gaussianReal 0 1 with hg
    have ig : IntervalIntegrable g volume (-(n : ℝ)) T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le nT.le]
      exact (integrable_prod_tr (α := 1) hB1 hB2 one_pos H0 hH cv cv₁ loc nT.le le_rfl).1.integral_prod_left
    have zero : ∀ b ∈ Icc (-(n : ℝ)) T, ∫ x in (-(n : ℝ))..b, g x = 0 := by
      intro b hb
      have ip := (integrable_prod_tr (α := 1) hB1 hB2 one_pos H0 hH cv cv₁ loc hb.1 hb.2).1
      have sw := integral_integral_swap (f := fun x u => v₁ x u) ip
      rw [intervalIntegral.integral_of_le hb.1, hg, sw]
      have pt : ∀ u, ∫ x in Ioc (-(n : ℝ)) b, v₁ x u = v b u - v (-(n : ℝ)) u := fun u => by
        rw [← intervalIntegral.integral_of_le hb.1]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dv x u)
          ((cv₁.comp (Continuous.prodMk_left u)).intervalIntegrable _ _)
      simp only [pt]
      rw [integral_sub (integrable_of_locBdd cv cv₁ loc hb.2).1 (integrable_of_locBdd cv cv₁ loc nT.le).1, cen, cen,
        sub_zero]
    refine (ig.ae_hasDerivAt_integral).mono fun x hx xm => ?_
    have xu : x ∈ uIcc (-(n : ℝ)) T := by
      rw [uIcc_of_le nT.le]
      exact ⟨xm.1.le, xm.2.le⟩
    have d := hx xu (-(n : ℝ)) left_mem_uIcc
    have c : (fun b => ∫ t in (-(n : ℝ))..b, g t) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds xm.1 xm.2] with b hb
      exact zero b ⟨hb.1.le, hb.2.le⟩
    exact (d.congr_of_eventuallyEq c.symm).unique (hasDerivAt_const x 0)
  refine (ae_all_iff.2 each).mono fun τ h τT => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (-τ)
  exact h n ⟨by linarith, τT⟩

end SGF.StartText
