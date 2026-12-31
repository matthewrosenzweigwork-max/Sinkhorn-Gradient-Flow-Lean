module
public import SinkhornGradientFlow.Independent.SincDefs
import SinkhornGradientFlow.Independent.SincKernel
import SinkhornGradientFlow.Independent.SmoothingProduct

/-! # The product kernel

Manuscript, l. 9905–9936, (sh:kernel). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.CancelText
variable {d : ℕ}

/-- the product of rescaled functions of one variable -/
def prodK (a : ℝ) (f : ℝ → ℝ) (x : E d) : ℝ := ∏ i, a⁻¹ * f (x i / a)

theorem Ja_eq (a : ℝ) (x : E d) : Ja a x = prodK a j x := by
  rw [Ja, prodK, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

theorem continuous_prodK (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (prodK (d := d) a f) := by unfold prodK; fun_prop

/-- the fourth moment of the Gaussian law grows like the square of the variance -/
theorem exists_fourth_moment : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ b : ℝ≥0, Integrable (fun s : ℝ => (1 + |s|) ^ 4) (gaussianReal 0 b) ∧ ∫ s, (1 + |s|) ^ 4 ∂gaussianReal 0 b ≤ κ * (1 + b) ^ 2 := by
  have i1 (b : ℝ≥0) : Integrable (fun s : ℝ => s ^ 4) (gaussianReal 0 b) := by
    obtain ⟨h1, h2⟩ := Smoothing.integrable_exp_gaussian b
    refine ((h1.add h2).const_mul 24).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Smoothing.pow_four_le s
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ s, s ^ 4 ∂gaussianReal 0 1 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := hM ▸ integral_nonneg fun s => by positivity
  refine ⟨8 * (1 + M), by positivity, fun b => ?_⟩
  have ib : Integrable (fun s : ℝ => 8 * (1 + s ^ 4)) (gaussianReal 0 b) := ((integrable_const 1).add (i1 b)).const_mul 8
  have im : Integrable (fun s : ℝ => (1 + |s|) ^ 4) (gaussianReal 0 b) := by
    refine ib.mono' (by fun_prop) (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (one_add_abs_pow s).2
  refine ⟨im, (integral_mono im ib fun s => (one_add_abs_pow s).2).trans ?_⟩
  have hmap : (gaussianReal 0 1).map (fun s => √(b : ℝ) * s) = gaussianReal 0 b := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · exact NNReal.eq (by simp [Real.sq_sqrt])
  have e : ∫ s, s ^ 4 ∂gaussianReal 0 b = (b : ℝ) ^ 2 * M := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop), hM, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    have h := Real.sq_sqrt (NNReal.coe_nonneg b)
    dsimp only
    rw [mul_pow, show √(b : ℝ) ^ 4 = (√(b : ℝ) ^ 2) ^ 2 by ring, h]
  rw [integral_const_mul, integral_add (integrable_const 1) (i1 b), e]
  simp only [integral_const, probReal_univ, one_smul]
  have b0 := NNReal.coe_nonneg b
  nlinarith [mul_nonneg M0 b0, sq_nonneg (b : ℝ)]

/-- `H_b j ≤ C (1+b)² j` in one variable -/
theorem exists_conv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : ℝ≥0) (y : ℝ), ∫ s, j (y - s) ∂gaussianReal 0 b ≤ C * (1 + b) ^ 2 * j y := by
  obtain ⟨-, -, -, ⟨c, C, c0, hj⟩, -⟩ := sinc_kernel
  obtain ⟨κ, κ0, hκ⟩ := exists_fourth_moment
  simp only [zpow_neg_four] at hj
  have C0 : 0 ≤ C := by have := (j_pos 0).le.trans (hj 0).2; simpa using this
  refine ⟨C * κ / c, by positivity, fun b y => ?_⟩
  obtain ⟨i, h⟩ := hκ b
  have pt (s : ℝ) : j (y - s) ≤ C * ((1 + |y|) ^ 4)⁻¹ * (1 + |s|) ^ 4 := by
    refine (hj _).2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0
    rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    have h1 : |y| ≤ |y - s| + |s| := by simpa using abs_add_le (y - s) s
    nlinarith [mul_nonneg (abs_nonneg s) (abs_nonneg (y - s))]
  have hi : Integrable (fun s => j (y - s)) (gaussianReal 0 b) := by
    have := continuous_j
    refine (i.const_mul (C * ((1 + |y|) ^ 4)⁻¹)).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (j_pos _)]; exact pt s
  refine (integral_mono hi (i.const_mul _) pt).trans ?_
  rw [integral_const_mul]
  calc C * ((1 + |y|) ^ 4)⁻¹ * ∫ s, (1 + |s|) ^ 4 ∂gaussianReal 0 b ≤ C * ((1 + |y|) ^ 4)⁻¹ * (κ * (1 + b) ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * κ / c * (1 + b) ^ 2 * (c * ((1 + |y|) ^ 4)⁻¹) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hj y).1 (by positivity)

/-- the Gaussian integral of a product kernel -/
theorem integral_prodK {a : ℝ} (ha : 0 < a) {ε b : ℝ≥0} (hb : (b : ℝ) = ε / a ^ 2) {f : ℝ → ℝ} (hf : Continuous f) (x : E d) :
    ∫ z, prodK a f (x - z) ∂multivariateGaussian 0 ((ε : ℝ) • 1) = ∏ i, a⁻¹ * ∫ s, f (x i / a - s) ∂gaussianReal 0 b := by
  unfold prodK
  simp only [PiLp.sub_apply]
  rw [Smoothing.integral_gam_prod ε fun i t => a⁻¹ * f ((x i - t) / a)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Smoothing.integral_gaussian_rescale ha hb (f := fun t => a⁻¹ * f ((x i - t) / a)) (by fun_prop), integral_const_mul]
  congr 2
  funext s
  rw [sub_div, mul_div_cancel_left₀ _ ha.ne']

theorem prodK_sq (f : ℝ → ℝ) (i : Fin d) (x : E d) : x i ^ 2 * prodK 1 f x = ∏ k, (if k = i then fun t => t ^ 2 * f t else f) (x k) := by
  unfold prodK
  simp only [inv_one, one_mul, div_one]
  rw [← Finset.mul_prod_erase _ (fun k => f (x k)) (Finset.mem_univ i), ← Finset.mul_prod_erase _ (fun k => (if k = i then fun t => t ^ 2 * f t else f) (x k)) (Finset.mem_univ i)]
  rw [ite_eq_left rfl, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hk)]

theorem integrable_j : Integrable j := integrable_j₀.div_const _

theorem integrable_sq_j : Integrable fun t => t ^ 2 * j t := by
  obtain ⟨-, -, -, ⟨c, C, c0, hj⟩, -⟩ := sinc_kernel
  simp only [zpow_neg_four] at hj
  have C0 : 0 ≤ C := by have := (j_pos 0).le.trans (hj 0).2; simpa using this
  have := continuous_j
  refine (integrable_inv_one_add_sq.const_mul C).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) (j_pos t).le)]
  refine (mul_le_mul_of_nonneg_left (hj t).2 (sq_nonneg t)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ C0
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← sq_abs t]
  have := abs_nonneg t
  nlinarith [pow_nonneg this 2, pow_nonneg this 3]

theorem integrable_normSq_Ja_one : Integrable fun x : E d => ‖x‖ ^ 2 * Ja 1 x := by
  simp only [Ja_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, prodK_sq]
  refine integrable_finsetSum _ fun i _ => Smoothing.integrable_E_prod fun k => ?_
  split_ifs
  · exact integrable_sq_j
  · exact integrable_j

theorem integral_Ja {a : ℝ} (ha : 0 < a) : ∫ x : E d, Ja a x = 1 := by
  simp only [Ja_eq, prodK]
  rw [Smoothing.integral_E_prod fun _ t => a⁻¹ * j (t / a)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [integral_const_mul, Measure.integral_comp_div j a, integral_j, abs_of_pos ha, smul_eq_mul, mul_one, inv_mul_cancel₀ ha.ne']

/-- the scaling `J_a(x) = a^{-d} J(x/a)` -/
theorem normSq_Ja {a : ℝ} (ha : 0 < a) (x : E d) : ‖x‖ ^ 2 * Ja a x = a ^ 2 * (a ^ d)⁻¹ * (‖a⁻¹ • x‖ ^ 2 * Ja 1 (a⁻¹ • x)) := by
  have h : Ja 1 (a⁻¹ • x) = ∏ i, j (x i / a) := by
    rw [Ja]; simp only [one_pow, inv_one, one_mul, div_one, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rw [h, Ja, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
  have := ha.ne'
  field_simp

theorem prodK_abs_le {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} {R : ℝ} (hf : ∀ t, |f t| ≤ R * j t) (x : E d) : |prodK a f x| ≤ R ^ d * Ja a x := by
  have e : R ^ d * Ja a x = ∏ i, R * (a⁻¹ * j (x i / a)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Ja_eq, prodK]
  rw [e, prodK, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_mul, abs_of_pos (inv_pos.2 ha), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf _) (inv_pos.2 ha).le

/-- **l. 9905–9936, (sh:kernel)**: the product kernel -/
theorem sinc_product (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (a ε : ℝ), 0 < a → 0 < ε →
    (∀ x : E d, 0 < Ja a x) ∧ ∫ x : E d, Ja a x = 1 ∧ (Integrable fun x : E d => ‖x‖ ^ 2 * Ja a x) ∧ ∫ x : E d, ‖x‖ ^ 2 * Ja a x = a ^ 2 * ∫ x : E d, ‖x‖ ^ 2 * Ja 1 x ∧
      (∀ x : E d, ∫ z, Ja a (x - z) ∂multivariateGaussian 0 (ε • 1) ≤ C * (1 + ε / a ^ 2) ^ (2 * d) * Ja a x) ∧
      ∃ K : E d → ℝ, Continuous K ∧ (∀ x, ∫ z, K (x - z) ∂multivariateGaussian 0 (ε • 1) = Ja a x) ∧
        ∀ x, |K x| + ∫ z, |K (x - z)| ∂multivariateGaussian 0 (ε • 1) ≤ C * Real.exp (C * ε / a ^ 2) * Ja a x := by
  obtain ⟨-, -, -, ⟨c, C₁, c0, hj⟩, -, C, C0, hk⟩ := sinc_kernel
  simp only [zpow_neg_four] at hj
  obtain ⟨B, B0, hB⟩ := exists_conv_bound
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * C / c := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  refine ⟨B ^ d + R ^ d + R ^ d * B ^ d + 14 * d, by positivity, fun a ε ha hε => ?_⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ≥0, (e : ℝ) = ε := ⟨⟨ε, hε.le⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, (b : ℝ) = e / a ^ 2 := ⟨⟨e / a ^ 2, by positivity⟩, rfl⟩
  have hb' : ε / a ^ 2 = b := by rw [hb, he]
  have b0 := NNReal.coe_nonneg b
  have pos (x : E d) : 0 < Ja a x := by
    rw [Ja]; exact mul_pos (by positivity) (Finset.prod_pos fun i _ => j_pos _)
  have cJ : Continuous (Ja (d := d) a) := by
    have : Ja (d := d) a = prodK a j := funext (Ja_eq a)
    rw [this]; exact continuous_prodK a continuous_j
  have hconv (x : E d) : ∫ z, Ja a (x - z) ∂multivariateGaussian 0 (ε • 1) ≤ B ^ d * (1 + b) ^ (2 * d) * Ja a x := by
    simp only [Ja_eq]
    rw [← he, integral_prodK ha hb continuous_j x, prodK, pow_mul, ← mul_pow]
    have q : (B * (1 + (b : ℝ)) ^ 2) ^ d * ∏ i, a⁻¹ * j (x i / a) = ∏ i, (B * (1 + (b : ℝ)) ^ 2) * (a⁻¹ * j (x i / a)) := by
      symm
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [q]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (inv_pos.2 ha).le (integral_nonneg fun s => (j_pos _).le)) fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hB b _) (inv_pos.2 ha).le
  refine ⟨pos, integral_Ja ha, ?_, ?_, fun x => ?_, ?_⟩
  · simp only [normSq_Ja ha]
    exact ((integrable_comp_smul_iff volume (fun x : E d => ‖x‖ ^ 2 * Ja 1 x) (inv_ne_zero ha.ne')).2 integrable_normSq_Ja_one).const_mul _
  · simp only [normSq_Ja ha]
    rw [integral_const_mul, Measure.integral_comp_smul volume (fun x : E d => ‖x‖ ^ 2 * Ja 1 x) a⁻¹, finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_pos (by positivity), smul_eq_mul]
    have := ha.ne'
    field_simp
  · rw [hb']
    refine (hconv x).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (pos x).le
    have : 0 ≤ R ^ d + R ^ d * B ^ d + 14 * (d : ℝ) := by positivity
    linarith
  · obtain ⟨k, ck, ik, -, hkc, hkb⟩ := hk b
    have kb (t : ℝ) : |k t| ≤ R * Real.exp (12 * b) * j t := by
      have h1 : (1 + |t|) ^ 4 * |k t| ≤ 8 * (C * (1 + b) ^ 4 * Real.exp (8 * b)) := by
        have h2 := (one_add_abs_pow t).2
        have h3 : t ^ 4 = |t| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        rw [h3] at h2
        have h4 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (k t))
        linarith [hkb t]
      have h5 : (1 + (b : ℝ)) ^ 4 ≤ Real.exp (4 * b) := by
        have := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b : ℝ)] : 1 + (b : ℝ) ≤ Real.exp b) 4
        rwa [← Real.exp_natCast_mul] at this
      have h6 : C * (1 + b) ^ 4 * Real.exp (8 * b) ≤ C * Real.exp (12 * b) := by
        rw [show (12 : ℝ) * b = 4 * b + 8 * b by ring, Real.exp_add, ← mul_assoc]; gcongr
      have h7 : |k t| ≤ 8 * C * Real.exp (12 * b) * ((1 + |t|) ^ 4)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
      refine h7.trans ?_
      calc 8 * C * Real.exp (12 * b) * ((1 + |t|) ^ 4)⁻¹ = R * Real.exp (12 * b) * (c * ((1 + |t|) ^ 4)⁻¹) := by rw [hR]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hj t).1 (by positivity)
    have bound (x : E d) := prodK_abs_le ha kb x
    refine ⟨prodK a k, continuous_prodK a ck, fun x => ?_, fun x => ?_⟩
    · rw [← he, integral_prodK ha hb ck x, Ja_eq, prodK]
      simp only [hkc]
    · have iJ : Integrable (fun z : E d => Ja a (x - z)) (multivariateGaussian 0 (ε • 1)) := by
        obtain ⟨M, hM⟩ : ∃ M, ∀ y : E d, |Ja a y| ≤ M := by
          refine ⟨∏ _i : Fin d, a⁻¹ * (C₁ * 1), fun y => ?_⟩
          rw [Ja_eq, prodK, Finset.abs_prod]
          refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
          have C1 : 0 ≤ C₁ := by have := (j_pos 0).le.trans (hj 0).2; simpa using this
          rw [abs_of_pos (mul_pos (inv_pos.2 ha) (j_pos _))]
          refine mul_le_mul_of_nonneg_left ((hj _).2.trans (mul_le_mul_of_nonneg_left ?_ C1)) (inv_pos.2 ha).le
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg (y i / a)]))
        exact Integrable.of_bound (by fun_prop) M (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM _)
      have iK : Integrable (fun z : E d => |prodK a k (x - z)|) (multivariateGaussian 0 (ε • 1)) := by
        have := continuous_prodK (d := d) a ck
        refine (iJ.const_mul ((R * Real.exp (12 * b)) ^ d)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_abs]; exact bound _
      have s2 := (integral_mono iK (iJ.const_mul _) fun z => bound (x - z)).trans_eq (integral_const_mul _ _)
      have s3 := mul_le_mul_of_nonneg_left (hconv x) (by positivity : 0 ≤ (R * Real.exp (12 * b)) ^ d)
      have ex : (Real.exp (12 * b)) ^ d * (1 + (b : ℝ)) ^ (2 * d) ≤ Real.exp (14 * d * b) := by
        have h5 := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b : ℝ)] : 1 + (b : ℝ) ≤ Real.exp b) (2 * d)
        rw [show 14 * (d : ℝ) * b = d * (12 * b) + ((2 * d : ℕ) : ℝ) * b by push_cast; ring, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
        gcongr
      have ex1 : (Real.exp (12 * b)) ^ d ≤ Real.exp (14 * d * b) := by
        refine le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))) ex
      have ex2 : Real.exp (14 * d * b) ≤ Real.exp ((B ^ d + R ^ d + R ^ d * B ^ d + 14 * d) * ε / a ^ 2) := by
        rw [mul_div_assoc, hb']
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ b0)
        have : 0 ≤ B ^ d + R ^ d + R ^ d * B ^ d := by positivity
        linarith
      have J0 := (pos x).le
      have t1 : |prodK a k x| ≤ R ^ d * Real.exp (14 * d * b) * Ja a x := by
        refine (bound x).trans (mul_le_mul_of_nonneg_right ?_ J0)
        rw [mul_pow]; gcongr
      have t2 : ∫ z, |prodK a k (x - z)| ∂multivariateGaussian 0 (ε • 1) ≤ R ^ d * B ^ d * Real.exp (14 * d * b) * Ja a x := by
        refine (s2.trans s3).trans ?_
        have : (R * Real.exp (12 * b)) ^ d * (B ^ d * (1 + (b : ℝ)) ^ (2 * d) * Ja a x) = R ^ d * B ^ d * (Real.exp (12 * b) ^ d * (1 + (b : ℝ)) ^ (2 * d)) * Ja a x := by
          rw [mul_pow]; ring
        rw [this]
        gcongr
      refine (add_le_add t1 t2).trans ?_
      rw [← add_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ex2 (Real.exp_pos _).le (by positivity)) J0
      have : 0 ≤ B ^ d + 14 * (d : ℝ) := by positivity
      linarith

end SGF.CancelText
