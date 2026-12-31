module
public import SinkhornGradientFlow.Defs.Shared
import SinkhornGradientFlow.Nested.TargetMinimiser

/-! # The density of a block of coordinates

Manuscript, l. 8694–8700: the Gaussian bound of the density of the target, integrated over the other coordinates. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.StartText
variable {d : ℕ}

/-- the coordinates in `I` and the other ones -/
private def blocks (I : Finset (Fin d)) (x : E d) : EuclideanSpace ℝ I × EuclideanSpace ℝ {i // i ∉ I} :=
  (WithLp.toLp 2 fun i => x i.1, WithLp.toLp 2 fun i => x i.1)

private theorem volume_preserving_blocks (I : Finset (Fin d)) : MeasurePreserving (blocks I) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin d)
  have h2 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) fun i => i ∈ I) volume
      ((volume : Measure (I → ℝ)).prod (volume : Measure ({i // i ∉ I} → ℝ))) := by
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun i => i ∈ I) using 1
    rw [Measure.volume_eq_prod]
    congr!
  have h3 := (PiLp.volume_preserving_toLp I).prod (PiLp.volume_preserving_toLp {i // i ∉ I})
  exact h3.comp (h2.comp h1)

private theorem norm_sq_blocks (I : Finset (Fin d)) (x y : E d) :
    ‖x - y‖ ^ 2 = ‖(blocks I x).1 - (blocks I y).1‖ ^ 2 + ‖(blocks I x).2 - (blocks I y).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine (Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ I) fun i => ‖(x - y) i‖ ^ 2).symm.trans ?_
  congr 1
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => (rfl : ‖(x - y) i.1‖ ^ 2 = ‖((blocks I x).1 - (blocks I y).1) i‖ ^ 2))
  congr!

private theorem lintegral_exp_sub {ι : Type} [Fintype ι] {b : ℝ} (hb : 0 < b) (v₀ : EuclideanSpace ℝ ι) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (-b * ‖v - v₀‖ ^ 2)) = ENNReal.ofReal ((Real.pi / b) ^ ((Fintype.card ι : ℝ) / 2)) := by
  have h1 : Integrable fun v : EuclideanSpace ℝ ι => Real.exp (-b * ‖v - v₀‖ ^ 2) := (integrable_exp_neg_mul_sq_norm hb).comp_sub_right v₀
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => (Real.exp_pos _).le),
    integral_sub_right_eq_self (fun v : EuclideanSpace ℝ ι => Real.exp (-b * ‖v‖ ^ 2)) v₀, GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace]

/-- **l. 8694–8700**: the density of `(π₁)_# p_*` is at most `(M₀/2π)^{d/2} (2π/m₀)^{(d-d₁)/2}` -/
theorem block_density_le {m₀ M₀ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) {p : PTwo (E d)} (hp : p ∈ targetClass ⊤ m₀ M₀)
    (I : Finset (Fin d)) :
    p.meas.map (fun x => (WithLp.toLp 2 fun i => x i.1 : EuclideanSpace ℝ I)) ≤
      ENNReal.ofReal ((M₀ / (2 * Real.pi)) ^ ((d : ℝ) / 2) * (2 * Real.pi / m₀) ^ (((d : ℝ) - I.card) / 2)) •
        (volume : Measure (EuclideanSpace ℝ I)) := by
  have hM : 0 < M₀ := hm.trans_le hmM
  have hpi := Real.pi_pos
  obtain ⟨U, hU, h1, h2, hpU⟩ := hp
  have hU2 : ContDiff ℝ 2 U := hU.of_le (show ((2 : ℕ∞) : ℕ∞ω) ≤ (⊤ : ℕ∞) from WithTop.coe_le_coe.2 le_top)
  obtain ⟨x₀, hx, -⟩ := existsUnique_isMinOn_target hm hU2 h1
  have hb := (target_density_le hm hM hU2 h1 h2 hx).2
  rw [finrank_euclideanSpace_fin] at hb
  set A := (M₀ / (2 * Real.pi)) ^ ((d : ℝ) / 2)
  have hA : 0 ≤ A := by positivity
  have hpm : p.meas = volume.withDensity fun y => ENNReal.ofReal (Real.exp (-U y) / ∫ z, Real.exp (-U z)) := hpU
  have hmeas : Measurable fun x : E d => (WithLp.toLp 2 fun i => x i.1 : EuclideanSpace ℝ I) := by fun_prop
  refine Measure.le_iff.2 fun s hs => ?_
  have hs' := hmeas hs
  rw [Measure.map_apply hmeas hs, hpm, withDensity_apply _ hs', smul_apply, smul_eq_mul]
  set v₀ := (blocks I x₀).2
  have hcard : (Fintype.card {i // i ∉ I} : ℝ) = (d : ℝ) - I.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Nat.cast_sub (by simpa using I.card_le_univ)]
  calc _ ≤ ∫⁻ x in (fun x : E d => (WithLp.toLp 2 fun i => x i.1 : EuclideanSpace ℝ I)) ⁻¹' s,
          ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(m₀ / 2) * ‖(blocks I x).2 - v₀‖ ^ 2)) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul hA]
        refine ENNReal.ofReal_le_ofReal ((hb x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA))
        rw [norm_sq_blocks I]
        nlinarith [show 0 ≤ m₀ * ‖(blocks I x).1 - (blocks I x₀).1‖ ^ 2 by positivity]
    _ = ∫⁻ x, (s ×ˢ (univ : Set (EuclideanSpace ℝ {i // i ∉ I}))).indicator
          (fun z => ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(m₀ / 2) * ‖z.2 - v₀‖ ^ 2))) (blocks I x) := by
        rw [← lintegral_indicator hs']
        refine lintegral_congr fun x => ?_
        by_cases hxs : (WithLp.toLp 2 fun i => x i.1 : EuclideanSpace ℝ I) ∈ s
        · rw [indicator_of_mem (show x ∈ (fun x : E d => (WithLp.toLp 2 fun i => x i.1 : EuclideanSpace ℝ I)) ⁻¹' s from hxs), indicator_of_mem (show blocks I x ∈ s ×ˢ univ from ⟨hxs, mem_univ _⟩)]
        · rw [indicator_of_notMem (show x ∉ (fun x : E d => (WithLp.toLp 2 fun i => x i.1 : EuclideanSpace ℝ I)) ⁻¹' s from hxs), indicator_of_notMem (show blocks I x ∉ s ×ˢ univ from fun h => hxs h.1)]
    _ = ∫⁻ z, (s ×ˢ (univ : Set (EuclideanSpace ℝ {i // i ∉ I}))).indicator
          (fun z => ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(m₀ / 2) * ‖z.2 - v₀‖ ^ 2))) z :=
        (volume_preserving_blocks I).lintegral_comp ((by fun_prop : Measurable _).indicator (hs.prod MeasurableSet.univ))
    _ = volume s * (ENNReal.ofReal A * ENNReal.ofReal ((2 * Real.pi / m₀) ^ (((d : ℝ) - I.card) / 2))) := by
        rw [lintegral_indicator (hs.prod MeasurableSet.univ), Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
        simp only [Measure.restrict_univ, lintegral_const, Measure.restrict_apply_univ]
        rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_sub (half_pos hm), hcard, mul_comm, show Real.pi / (m₀ / 2) = 2 * Real.pi / m₀ by field_simp]
    _ = _ := by rw [← ENNReal.ofReal_mul hA, mul_comm]

end SGF.StartText
