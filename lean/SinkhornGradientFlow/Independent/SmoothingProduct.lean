module
public import SinkhornGradientFlow.Independent.SmoothingKernelBounds
public import SinkhornGradientFlow.Independent.CouplingCancellation
public import SinkhornGradientFlow.Foundation.WassersteinDistance

/-! # Product kernels on `ℝ^d` and convolution facts for Lemma 8.2 (`sh:inverse`, line 9890) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Real
open scoped ENNReal NNReal MatrixOrder
noncomputable section
namespace SGF
namespace Smoothing

variable {d : ℕ}

/-- the normalizing mass of `j` -/
def mass : ℝ := ∫ x, kern 0 x

lemma integrable_inv_one_add_pow_four : Integrable fun x : ℝ => (1 + x ^ 4)⁻¹ := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' (by
    apply Continuous.aestronglyMeasurable
    exact (by fun_prop : Continuous fun x : ℝ => 1 + x ^ 4).inv₀ fun x => by positivity)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x ^ 2 - 1)]

lemma kern_zero_le (x : ℝ) : kern 0 x ≤ 373 * (1 + x ^ 4)⁻¹ := by
  have h := abs_kern_le (b := 0) le_rfl x
  rw [mul_zero, Real.exp_zero, mul_one, div_eq_mul_inv] at h
  exact (le_abs_self _).trans h

lemma integrable_kern_zero : Integrable (kern 0) := by
  refine (integrable_inv_one_add_pow_four.const_mul 373).mono'
    (continuous_kern 0).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (kern_zero_nonneg x)]
  exact kern_zero_le x

lemma integrable_sq_kern_zero : Integrable fun x => x ^ 2 * kern 0 x := by
  refine (integrable_inv_one_add_sq.const_mul (373 * 2)).mono'
    ((continuous_pow 2).mul (continuous_kern 0)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hk := kern_zero_nonneg x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) hk)]
  refine (mul_le_mul_of_nonneg_left (kern_zero_le x) (sq_nonneg x)).trans ?_
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]

lemma mass_pos : 0 < mass := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (continuous_kern 0)
    integrable_kern_zero (fun x => kern_zero_nonneg x) (kern_zero_pos 0).ne'

/-- second moment of the normalized `j` -/
def m2 : ℝ := (∫ x, x ^ 2 * kern 0 x) / mass

lemma m2_nonneg : 0 ≤ m2 :=
  div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg x) (kern_zero_nonneg x)) mass_pos.le

/-- the rescaled one-dimensional kernel `a⁻¹ k_b(t/a) / mass` -/
def k1 (a b t : ℝ) : ℝ := a⁻¹ * (kern b (t / a) / mass)

lemma continuous_k1 (a b : ℝ) : Continuous (k1 a b) := by
  have := continuous_kern b
  unfold k1; fun_prop

lemma k1_zero_nonneg {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 ≤ k1 a 0 t :=
  mul_nonneg (inv_nonneg.2 ha.le) (div_nonneg (kern_zero_nonneg _) mass_pos.le)

lemma integrable_k1_zero {a : ℝ} (ha : 0 < a) : Integrable (k1 a 0) := by
  unfold k1
  exact ((integrable_kern_zero.comp_div ha.ne').div_const _).const_mul _

lemma integral_k1_zero {a : ℝ} (ha : 0 < a) : ∫ t, k1 a 0 t = 1 := by
  unfold k1
  rw [integral_const_mul, integral_div, Measure.integral_comp_div (kern 0) a, abs_of_pos ha,
    smul_eq_mul, ← mass]
  have := mass_pos.ne'
  have := ha.ne'
  field_simp

lemma integrable_sq_k1_zero {a : ℝ} (ha : 0 < a) : Integrable fun t => t ^ 2 * k1 a 0 t := by
  have h := ((integrable_sq_kern_zero.comp_div ha.ne').const_mul (a ^ 2 * a⁻¹ / mass))
  refine h.congr (ae_of_all _ fun t => ?_)
  have := ha.ne'
  have := mass_pos.ne'
  unfold k1; field_simp

lemma integral_sq_k1_zero {a : ℝ} (ha : 0 < a) : ∫ t, t ^ 2 * k1 a 0 t = a ^ 2 * m2 := by
  have e : ∀ t, t ^ 2 * k1 a 0 t = (a ^ 2 * a⁻¹ / mass) * ((t / a) ^ 2 * kern 0 (t / a)) := by
    intro t
    have := ha.ne'
    have := mass_pos.ne'
    unfold k1; field_simp
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => x ^ 2 * kern 0 x) a, abs_of_pos ha,
    smul_eq_mul, m2]
  have := ha.ne'
  have := mass_pos.ne'
  field_simp

/-- the product kernel on `ℝ^d` -/
def kd (a b : ℝ) (x : E d) : ℝ := ∏ i, k1 a b (x i)

lemma continuous_kd (a b : ℝ) : Continuous (kd (d := d) a b) := by
  have := continuous_k1 a b
  unfold kd; fun_prop

lemma kd_zero_nonneg {a : ℝ} (ha : 0 < a) (x : E d) : 0 ≤ kd a 0 x :=
  Finset.prod_nonneg fun i _ => k1_zero_nonneg ha _

lemma integral_E_prod (f : Fin d → ℝ → ℝ) :
    ∫ x : E d, ∏ i, f i (x i) = ∏ i, ∫ t, f i t := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  exact integral_fintype_prod_volume_eq_prod f

lemma integrable_E_prod {f : Fin d → ℝ → ℝ} (hf : ∀ i, Integrable (f i)) :
    Integrable fun x : E d => ∏ i, f i (x i) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  exact Integrable.fintype_prod hf

lemma integrable_kd_zero {a : ℝ} (ha : 0 < a) : Integrable (kd (d := d) a 0) :=
  integrable_E_prod fun _ => integrable_k1_zero ha

lemma integral_kd_zero {a : ℝ} (ha : 0 < a) : ∫ x : E d, kd a 0 x = 1 := by
  unfold kd
  rw [integral_E_prod fun _ => k1 a 0]
  simp [integral_k1_zero ha]

/-- one coordinate of the second moment -/
lemma coord_sq_mul_kd {a : ℝ} (i : Fin d) (x : E d) :
    x i ^ 2 * kd a 0 x = ∏ j, (if j = i then fun t => t ^ 2 * k1 a 0 t else k1 a 0) (x j) := by
  unfold kd
  rw [← Finset.mul_prod_erase _ (fun j => k1 a 0 (x j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (if j = i then fun t => t ^ 2 * k1 a 0 t else k1 a 0) (x j))
      (Finset.mem_univ i)]
  rw [ite_eq_left rfl, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

lemma integrable_coord_sq_mul_kd {a : ℝ} (ha : 0 < a) (i : Fin d) :
    Integrable fun x : E d => x i ^ 2 * kd a 0 x := by
  simp_rw [coord_sq_mul_kd]
  refine integrable_E_prod fun j => ?_
  split_ifs
  · exact integrable_sq_k1_zero ha
  · exact integrable_k1_zero ha

lemma integral_coord_sq_mul_kd {a : ℝ} (ha : 0 < a) (i : Fin d) :
    ∫ x : E d, x i ^ 2 * kd a 0 x = a ^ 2 * m2 := by
  simp_rw [coord_sq_mul_kd]
  rw [integral_E_prod fun j => if j = i then fun t => t ^ 2 * k1 a 0 t else k1 a 0,
    Finset.prod_eq_single i]
  · rw [ite_eq_left rfl, integral_sq_k1_zero ha]
  · intro j _ hj
    rw [ite_eq_right hj, integral_k1_zero ha]
  · simp

lemma integrable_normSq_mul_kd {a : ℝ} (ha : 0 < a) :
    Integrable fun x : E d => ‖x‖ ^ 2 * kd a 0 x := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => integrable_coord_sq_mul_kd ha i

lemma integral_normSq_mul_kd {a : ℝ} (ha : 0 < a) :
    ∫ x : E d, ‖x‖ ^ 2 * kd a 0 x = d * (a ^ 2 * m2) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => integrable_coord_sq_mul_kd ha i]
  simp [integral_coord_sq_mul_kd ha]

/-- the Gaussian with covariance `ε I` -/
abbrev gam (d : ℕ) (ε : ℝ≥0) : Measure (E d) := multivariateGaussian 0 ((ε : ℝ) • 1)

lemma gam_eq (ε : ℝ≥0) :
    gam d ε = (Measure.pi fun _ : Fin d => gaussianReal 0 ε).map (WithLp.toLp 2) := by
  have h1 : (Measure.pi fun _ : Fin d => gaussianReal 0 ε)
      = (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (fun x i => (NNReal.sqrt ε : ℝ) * x i) := by
    rw [Measure.pi_map_pi (f := fun _ t => (NNReal.sqrt ε : ℝ) * t) (fun _ => by fun_prop)]
    congr 1
    funext _
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · rw [mul_one]
      exact NNReal.eq (by simp)
  have h2 : CFC.sqrt ((ε : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) = (NNReal.sqrt ε : ℝ) • 1 := by
    have hs : (0 : ℝ) ≤ (NNReal.sqrt ε : ℝ) := NNReal.coe_nonneg _
    have hps : ∀ c : ℝ, 0 ≤ c → (0 : Matrix (Fin d) (Fin d) ℝ) ≤ c • 1 := fun c hc =>
      Matrix.nonneg_iff_posSemidef.2 (Matrix.PosSemidef.one.smul hc)
    refine (CFC.sqrt_eq_iff _ _ (hps _ ε.2) (hps _ hs)).2 ?_
    rw [smul_mul_smul_comm, one_mul, ← sq]
    congr 1
    rw [← NNReal.coe_pow, NNReal.sq_sqrt]; rfl
  rw [gam, multivariateGaussian, ← map_pi_eq_stdGaussian, h1,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, zero_add, h2, map_smul, map_one, smul_apply,
    one_apply]
  ext i
  simp

lemma integral_gam_prod (ε : ℝ≥0) (f : Fin d → ℝ → ℝ) :
    ∫ z : E d, ∏ i, f i (z i) ∂(gam d ε) = ∏ i, ∫ t, f i t ∂(gaussianReal 0 ε) := by
  rw [gam_eq, show (WithLp.toLp 2 : (Fin d → ℝ) → E d) = MeasurableEquiv.toLp 2 (Fin d → ℝ) from rfl,
    integral_map_equiv]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin d => gaussianReal 0 ε) f

/-- rescaling the variance: `N(0, a² b) = a · N(0, b)` -/
lemma integral_gaussian_rescale {a : ℝ} (ha : 0 < a) {ε b : ℝ≥0} (hb : (b : ℝ) = ε / a ^ 2)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ t, f t ∂(gaussianReal 0 ε) = ∫ s, f (a * s) ∂(gaussianReal 0 b) := by
  have h : (gaussianReal 0 b).map (a * ·) = gaussianReal 0 ε := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · refine NNReal.eq ?_
      simp only [NNReal.coe_mul, NNReal.coe_mk, hb]
      have := ha.ne'
      field_simp
  rw [← h, integral_map (by fun_prop) hf.aestronglyMeasurable]

lemma k1_sub_mul {a : ℝ} (ha : 0 < a) (b y s : ℝ) :
    k1 a b (y - a * s) = a⁻¹ * (kern b (y / a - s) / mass) := by
  unfold k1
  rw [sub_div, mul_div_cancel_left₀ _ ha.ne']

lemma integral_k1_gaussian {a : ℝ} (ha : 0 < a) {ε b : ℝ≥0} (hb : (b : ℝ) = ε / a ^ 2) (y : ℝ) :
    ∫ t, k1 a b (y - t) ∂(gaussianReal 0 ε) = k1 a 0 y := by
  rw [integral_gaussian_rescale ha hb (f := fun t => k1 a b (y - t))
    ((continuous_k1 _ _).comp (continuous_const.sub continuous_id)).measurable]
  simp_rw [k1_sub_mul ha]
  rw [integral_const_mul, integral_div, integral_kern_gaussian]
  rfl

lemma integrable_kd_sub_gam (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (ε : ℝ≥0) (x : E d) :
    Integrable (fun z => kd a b (x - z)) (gam d ε) := by
  refine Integrable.of_bound ((continuous_kd a b).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable
    (∏ _i : Fin d, a⁻¹ * (exp (b / 2) / mass)) (ae_of_all _ fun z => ?_)
  rw [kd, Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [k1, abs_mul, abs_div, abs_of_pos (inv_pos.2 ha), abs_of_pos mass_pos]
  have := mass_pos
  gcongr
  exact abs_kern_le_exp hb _

/-- `H_ε K_a = J_a` -/
lemma integral_kd_gam {a : ℝ} (ha : 0 < a) {ε b : ℝ≥0} (hb : (b : ℝ) = ε / a ^ 2) (x : E d) :
    ∫ z, kd a b (x - z) ∂(gam d ε) = kd a 0 x := by
  unfold kd
  simp only [PiLp.sub_apply]
  rw [integral_gam_prod ε fun i t => k1 a b (x i - t)]
  exact Finset.prod_congr rfl fun i _ => integral_k1_gaussian ha hb _

/-- `H_ε |K_a| ≤ K J_a` and `|K_a| ≤ K J_a` -/
lemma exists_kd_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (a : ℝ), 0 < a → ∀ ε b : ℝ≥0,
    (b : ℝ) = ε / a ^ 2 → ∀ x : E d,
    |kd a b x| ≤ (C * exp (6 * b)) ^ d * kd a 0 x ∧
    ∫ z, |kd a b (x - z)| ∂(gam d ε) ≤ (C * exp (6 * b)) ^ d * kd a 0 x := by
  obtain ⟨C, hC, h⟩ := exists_kernel_bounds
  refine ⟨C, hC, fun d a ha ε b hb x => ?_⟩
  have hm := mass_pos
  have hprod : (C * exp (6 * b)) ^ d * kd a 0 x = ∏ i, C * exp (6 * b) * k1 a 0 (x i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, kd]
  have hC0 : 0 ≤ C * exp (6 * b) := mul_nonneg (zero_le_one.trans hC) (exp_pos _).le
  rw [hprod]
  constructor
  · rw [kd, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    rw [k1, abs_mul, abs_div, abs_of_pos (inv_pos.2 ha), abs_of_pos mass_pos, k1]
    calc a⁻¹ * (|kern b (x i / a)| / mass)
        ≤ a⁻¹ * (C * exp (6 * b) * kern 0 (x i / a) / mass) := by
          gcongr; exact (h b _).1
      _ = C * exp (6 * b) * (a⁻¹ * (kern 0 (x i / a) / mass)) := by ring
  · have e : ∀ z : E d, |kd a b (x - z)| = ∏ i, |k1 a b (x i - z i)| := fun z => by
      rw [kd, Finset.abs_prod]; rfl
    simp_rw [e]
    rw [integral_gam_prod ε fun i t => |k1 a b (x i - t)|]
    refine Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun t => abs_nonneg _) fun i _ => ?_
    rw [integral_gaussian_rescale ha hb (f := fun t => |k1 a b (x i - t)|)
      (((continuous_k1 _ _).comp (continuous_const.sub continuous_id)).abs).measurable]
    have e2 : ∀ s, |k1 a b (x i - a * s)| = a⁻¹ / mass * |kern b (x i / a - s)| := fun s => by
      rw [k1_sub_mul ha, abs_mul, abs_div, abs_of_pos (inv_pos.2 ha), abs_of_pos mass_pos]
      ring
    simp_rw [e2]
    rw [integral_const_mul, k1]
    calc a⁻¹ / mass * ∫ s, |kern b (x i / a - s)| ∂(gaussianReal 0 b)
        ≤ a⁻¹ / mass * (C * exp (6 * b) * kern 0 (x i / a)) := by
          gcongr; exact (h b _).2
      _ = C * exp (6 * b) * (a⁻¹ * (kern 0 (x i / a) / mass)) := by ring

/-- convolution with a measure that has a density -/
lemma conv_withDensity_volume {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] (vol : Measure G) [SFinite vol]
    [vol.IsAddRightInvariant] (γ : Measure G) [SFinite γ] {ρ : G → ℝ≥0∞}
    (hρ : Measurable ρ) :
    γ ∗ vol.withDensity ρ = vol.withDensity fun x => ∫⁻ z, ρ (x - z) ∂γ := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have h2 : Measurable (Function.uncurry fun x z : G => ρ (x - z)) :=
    hρ.comp (measurable_fst.sub measurable_snd)
  rw [Measure.lintegral_conv hg, lintegral_withDensity_eq_lintegral_mul _ h2.lintegral_prod_right hg]
  have h3 : ∀ z : G, ∫⁻ y, g (z + y) ∂(vol.withDensity ρ) = ∫⁻ x, ρ (x - z) * g x ∂vol := by
    intro z
    rw [lintegral_withDensity_eq_lintegral_mul vol hρ (g := fun y => g (z + y)) (by fun_prop)]
    rw [← lintegral_sub_right_eq_self (μ := vol) (fun y => (ρ * fun y => g (z + y)) y) z]
    refine lintegral_congr fun x => ?_
    simp
  simp_rw [h3]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    exact lintegral_mul_const (g x) (f := fun z => ρ (x - z)) (hρ.comp (by fun_prop))
  · exact ((hρ.comp (measurable_snd.sub measurable_fst)).mul (hg.comp measurable_snd)).aemeasurable

/-- the translated couplings of the manuscript: `(x+z, y+z)` -/
lemma isCoupling_translate {V : Type*} [MeasurableSpace V] [AddMonoid V] [MeasurableAdd₂ V]
    {P : Measure (V × V)} {μ ν lam : Measure V} [SFinite P] [SFinite lam] [SFinite μ] [SFinite ν]
    (h : IsCoupling P μ ν) :
    IsCoupling ((P.prod lam).map fun w => (w.1.1 + w.2, w.1.2 + w.2)) (μ ∗ lam) (ν ∗ lam) := by
  have hm : Measurable fun w : (V × V) × V => (w.1.1 + w.2, w.1.2 + w.2) := by fun_prop
  have key : ∀ (p : V × V → V) (κ : Measure V), Measurable p → P.map p = κ → SFinite κ →
      (P.prod lam).map (fun w => p w.1 + w.2) = κ ∗ lam := by
    intro p κ hp hκ _
    have e : (fun w : (V × V) × V => p w.1 + w.2) = (fun q => q.1 + q.2) ∘ Prod.map p id := rfl
    rw [Measure.conv, e, ← Measure.map_map (by fun_prop) (hp.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hp measurable_id, hκ, Measure.map_id]
  constructor
  · rw [Measure.fst, Measure.map_map measurable_fst hm]
    exact key Prod.fst μ measurable_fst h.fst_eq inferInstance
  · rw [Measure.snd, Measure.map_map measurable_snd hm]
    exact key Prod.snd ν measurable_snd h.snd_eq inferInstance

lemma cost_translate {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] (P : Measure (V × V)) (lam : Measure V) [SFinite P] [SFinite lam] :
    ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂((P.prod lam).map fun w => (w.1.1 + w.2, w.1.2 + w.2))
      = lam univ * ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂P := by
  have hf : Measurable fun z : V × V => ‖z.1 - z.2‖ₑ ^ 2 := by
    have : Measurable fun z : V × V => z.1 - z.2 := by fun_prop
    exact this.eNorm.pow_const 2
  have hm : Measurable fun w : (V × V) × V => (w.1.1 + w.2, w.1.2 + w.2) := by fun_prop
  rw [lintegral_map hf hm]
  have e : ∀ w : (V × V) × V, ‖w.1.1 + w.2 - (w.1.2 + w.2)‖ₑ ^ 2 = ‖w.1.1 - w.1.2‖ₑ ^ 2 := fun w => by
    rw [add_sub_add_right_eq_sub]
  simp_rw [e]
  have h := lintegral_prod_mul (μ := P) (ν := lam) (f := fun z : V × V => ‖z.1 - z.2‖ₑ ^ 2)
    (g := fun _ => 1) hf.aemeasurable aemeasurable_const
  simp only [mul_one, lintegral_one] at h
  rw [h, mul_comm]

end Smoothing
end SGF
