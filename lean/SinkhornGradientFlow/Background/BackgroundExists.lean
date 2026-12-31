module
public import SinkhornGradientFlow.Background.BackgroundDensity
import SinkhornGradientFlow.Strip.Nonzero
import SinkhornGradientFlow.Flow.Empirical

/-! # The background law exists for every factor

Manuscript, (eq:background), lines 6217–6224. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the heat average of a bounded continuous function keeps its bounds and its continuity -/
theorem heat_facts {u : V → ℝ} (hu : Continuous u) {c C : ℝ} (hc : ∀ x, c ≤ u x) (hC : ∀ x, |u x| ≤ C) (a : ℝ) :
    Continuous (heat a u) ∧ (∀ x, c ≤ heat a u x) ∧ ∀ x, |heat a u x| ≤ C := by
  have hi (x : V) : Integrable (fun g => u (x + √a • g)) (stdGaussian V) := Integrable.of_bound (by fun_prop) C (ae_of_all _ fun g => hC _)
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · exact continuous_of_dominated (bound := fun _ => C) (fun x => by fun_prop) (fun x => ae_of_all _ fun g => hC _) (integrable_const _) (ae_of_all _ fun g => by fun_prop)
  · have := integral_mono (integrable_const c) (hi x) fun g => hc _
    simpa [heat] using this
  · have := norm_integral_le_of_norm_le (integrable_const C) (ae_of_all (stdGaussian V) fun g => (Real.norm_eq_abs _).le.trans (hC (x + √a • g)))
    simpa [heat] using this

/-- a bounded continuous tilt of a law with second moment has a second moment -/
theorem exists_tilted_law (μ : Measure V) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {G : V → ℝ} (hG : Continuous G) {e : ℝ} (hGe : ∀ x, |G x| ≤ e) :
    ∃ b : PTwo V, b.meas = μ.tilted G ∧ 0 < ∫ x, Real.exp (G x) ∂μ := by
  have hi : Integrable (fun x => Real.exp (G x)) μ := Integrable.of_bound (by fun_prop) (Real.exp e) (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (abs_le.1 (hGe x)).2)
  have hP : IsProbabilityMeasure (μ.tilted G) := isProbabilityMeasure_tilted hi
  have hM : HasFiniteMoment 2 (μ.tilted G) := by
    refine hasFiniteMoment_iff_memLp_id.2 ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 ?_)
    have h3 : Integrable (fun x : V => ‖x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hμ
    rw [integrable_tilted_iff hi]
    refine (h3.const_mul (Real.exp e)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp only [id, norm_pow, norm_norm]
    gcongr
    exact (abs_le.1 (hGe x)).2
  exact ⟨WassersteinSpace.mk ⟨_, hP⟩ hM, PTwo.meas_mk _ _, integral_exp_pos hi⟩
end

variable {d : ℕ} {ε : Coeff} {lam α : Fin d → ℝ}

theorem lam_pos (hα : ∀ i, 0 < α i ∧ α i < 1) (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) (i : Fin d) : 0 < lam i := by
  have h1 : 0 < ε.1 * lam i := by
    rw [hlam]; exact div_pos (by nlinarith [(hα i).1, (hα i).2]) (hα i).1
  exact pos_of_mul_pos_right h1 ε.2.le

/-- the constant of the centred Gaussian density of precision `diag lam` -/
theorem gauss_constant (hl : ∀ i, 0 < lam i) : (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (Matrix.diagonal lam)⁻¹.det ^ (-(1 : ℝ) / 2) = √(∏ i, lam i / (2 * Real.pi)) := by
  have p0 : 0 < ∏ i, lam i := Finset.prod_pos fun i _ => hl i
  have p1 : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Matrix.det_nonsing_inv, Matrix.det_diagonal, Ring.inverse_eq_inv', Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Real.sqrt_eq_rpow, Real.div_rpow p0.le (by positivity),
    Real.inv_rpow p0.le, ← Real.rpow_neg p0.le, ← Real.rpow_natCast, ← Real.rpow_mul p1.le, div_eq_mul_inv (_ ^ (1 / 2 : ℝ)), ← Real.rpow_neg p1.le, mul_comm]
  congr 2 <;> ring

/-- the centred Gaussian law of precision `diag lam` has the density of the text -/
theorem gaussian_precision (hl : ∀ i, 0 < lam i) : multivariateGaussian 0 (Matrix.diagonal lam)⁻¹ =
    (volume : Measure (E d)).withDensity fun y => ENNReal.ofReal (√(∏ i, lam i / (2 * Real.pi)) * Real.exp (-⟪y, (WithLp.toLp 2 fun i => lam i * y i : E d)⟫ / 2)) := by
  have hS : (Matrix.diagonal lam)⁻¹.PosDef := (Matrix.PosDef.diagonal hl).inv
  have hSS : ((Matrix.diagonal lam)⁻¹)⁻¹ = Matrix.diagonal lam :=
    Matrix.nonsing_inv_nonsing_inv _ (by rw [Matrix.det_diagonal]; exact (Finset.prod_pos fun i _ => hl i).ne'.isUnit)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS]
  congr 1
  funext y
  rw [TauCeti.Probability.multivariateGaussianPDF_def, TauCeti.Probability.multivariateGaussianPDFReal_def, gauss_constant hl]
  simp only [sub_zero, hSS]
  have e : (Matrix.diagonal lam).toEuclideanLin y = (WithLp.toLp 2 fun i => lam i * y i : E d) := by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [e]

namespace TwoFactor

/-- `diag (a_i)` on `ℝ^d` -/
@[expose] def dg {d : ℕ} (a : Fin d → ℝ) (x : E d) : E d := WithLp.toLp 2 fun i => a i * x i

/-- **(eq:background)**, l. 6217–6224: the background density exists, with the normalising integral `Z_u` -/
theorem exists_background (hα : ∀ i, 0 < α i ∧ α i < 1) (hlam : ∀ i, ε.1 * lam i = (1 - α i ^ 2) / α i) {u : E d → ℝ} (hu : IsFactor u) :
    ∃ b : PTwo (E d), IsBackground ε lam α u b ∧ ∃ Z : ℝ, 0 < Z ∧ b.meas = (volume : Measure (E d)).withDensity fun y =>
      ENNReal.ofReal (Z⁻¹ * (√(∏ i, lam i / (2 * Real.pi)) * Real.exp (-⟪y, dg lam y⟫ / 2)) *
        (u (dg (fun i => (√(ε.1 * α i))⁻¹) y) * heat 1 u (dg α (dg (fun i => (√(ε.1 * α i))⁻¹) y)))) := by
  have hl := lam_pos hα hlam
  obtain ⟨cu, ⟨c, c0, hc⟩, ⟨C, hC⟩, -⟩ := Strip.exists_entire_of_isFactor hu
  obtain ⟨cH, hH, hHC⟩ := heat_facts cu hc hC 1
  have C0 : 0 < C := c0.trans_le ((hc 0).trans ((le_abs_self _).trans (hC 0)))
  obtain ⟨g, hg⟩ : ∃ g : E d → ℝ, g = fun y => u (dg (fun i => (√(ε.1 * α i))⁻¹) y) * heat 1 u (dg α (dg (fun i => (√(ε.1 * α i))⁻¹) y)) := ⟨_, rfl⟩
  have cd (a : Fin d → ℝ) : Continuous (dg a) := by unfold dg; fun_prop
  have cg : Continuous g := by rw [hg]; exact (cu.comp (cd _)).mul (cH.comp ((cd _).comp (cd _)))
  have g1 (y : E d) : c * c ≤ g y := by rw [hg]; exact mul_le_mul (hc _) (hH _) c0.le (c0.le.trans (hc _))
  have g0 (y : E d) : 0 < g y := (mul_pos c0 c0).trans_le (g1 y)
  have g2 (y : E d) : g y ≤ C * C := by
    rw [hg]
    exact mul_le_mul ((le_abs_self _).trans (hC _)) ((le_abs_self _).trans (hHC _)) (c0.le.trans (hH _)) C0.le
  have hS : (Matrix.diagonal lam)⁻¹.PosDef := (Matrix.PosDef.diagonal hl).inv
  obtain ⟨b, hb, hZ⟩ := exists_tilted_law (multivariateGaussian 0 (Matrix.diagonal lam)⁻¹) IsGaussian.memLp_two_id (G := fun y => Real.log (g y)) (cg.log fun y => (g0 y).ne')
    (e := max |Real.log (c * c)| |Real.log (C * C)|) fun y => by
      rw [abs_le]
      have k1 := Real.log_le_log (mul_pos c0 c0) (g1 y)
      have k2 := Real.log_le_log (g0 y) (g2 y)
      constructor
      · linarith [neg_abs_le (Real.log (c * c)), le_max_left |Real.log (c * c)| |Real.log (C * C)|]
      · linarith [le_abs_self (Real.log (C * C)), le_max_right |Real.log (c * c)| |Real.log (C * C)|]
  have e1 (y : E d) : (WithLp.toLp 2 fun i => y i / √(ε.1 * α i) : E d) = dg (fun i => (√(ε.1 * α i))⁻¹) y := by
    ext i; exact div_eq_inv_mul _ _
  refine ⟨b, ?_, _, hZ, ?_⟩
  · rw [IsBackground, hb]
    congr 1
    funext y
    change Real.log (g y) = Real.log (u (WithLp.toLp 2 fun i => y i / √(ε.1 * α i)) * heat 1 u (dg α (WithLp.toLp 2 fun i => y i / √(ε.1 * α i))))
    rw [e1, hg]
  · rw [hb, Measure.tilted, gaussian_precision hl, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    congr 1
    funext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), ← gaussian_precision hl, Real.exp_log (g0 y), hg]
    congr 1
    simp only [dg]
    ring

end TwoFactor
end SGF
