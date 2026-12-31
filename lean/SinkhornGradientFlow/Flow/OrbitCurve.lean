module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Order.ExtendFrom

/-! # The closure of an orbit of finite length as one curve

Manuscript, l. 18516–18519 with l. 18570: the variation of a differentiable curve is at most the integral of its speed; an orbit with
two limits becomes a continuous curve on `[0,1]` after the change of time `s ↦ log s - log (1 - s)`. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SGF

section variation
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {z : ℝ → V}

theorem edist_le_lintegral_deriv (hz : Differentiable ℝ z) (hK : ∫⁻ τ, ‖deriv z τ‖ₑ ≠ ⊤) {a b : ℝ} (hab : a ≤ b) :
    edist (z b) (z a) ≤ ∫⁻ τ in Ioc a b, ‖deriv z τ‖ₑ := by
  have hm : AEStronglyMeasurable (deriv z) volume := aestronglyMeasurable_deriv z volume
  have hi : Integrable (deriv z) := ⟨hm, lt_top_iff_ne_top.2 hK⟩
  rw [eDist_eq_eNorm_sub, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hz x).hasDerivAt) hi.intervalIntegrable,
    intervalIntegral.integral_of_le hab]
  exact eNorm_integral_le_lintegral_eNorm _

/-- the variation of a differentiable curve is at most the integral of its speed -/
theorem eVariationOn_univ_le_lintegral_deriv (hz : Differentiable ℝ z) : eVariationOn z univ ≤ ∫⁻ τ, ‖deriv z τ‖ₑ := by
  by_cases hK : ∫⁻ τ, ‖deriv z τ‖ₑ = ⊤
  · rw [hK]; exact le_top
  refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
  have h1 : ∀ n : ℕ, ∑ i ∈ Finset.range n, edist (z (u (i + 1))) (z (u i)) ≤ ∫⁻ τ in Iic (u n), ‖deriv z τ‖ₑ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← Iic_union_Ioc_eq_Iic (hu n.le_succ), lintegral_union measurableSet_Ioc
        (Set.disjoint_left.2 fun x (h1 : x ≤ u n) h2 => absurd h2.1 (not_lt.2 h1))]
      exact add_le_add ih (edist_le_lintegral_deriv hz hK (hu n.le_succ))
  exact (h1 n).trans (setLIntegral_le_lintegral _ _)

end variation

/-- the change of time -/
theorem tendsto_logit_zero : Tendsto (fun s : ℝ => Real.log s - Real.log (1 - s)) (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun s : ℝ => -Real.log (1 - s)) (𝓝[>] 0) (𝓝 (-Real.log (1 - 0))) := by
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    exact ((continuousAt_const.sub continuousAt_id).log (by norm_num)).neg
  simpa [sub_eq_add_neg] using Real.tendsto_log_nhdsGT_zero.atBot_add h1

theorem tendsto_logit_one : Tendsto (fun s : ℝ => Real.log s - Real.log (1 - s)) (𝓝[<] 1) atTop := by
  have h2 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.2 hs⟩
    have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) := (by fun_prop : Continuous fun s : ℝ => 1 - s).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_neg_atBot_iff.1 ((tendsto_logit_zero.comp h2).congr fun s => ?_)
  simp only [Function.comp_apply, sub_sub_cancel]; ring

theorem monotoneOn_logit : MonotoneOn (fun s : ℝ => Real.log s - Real.log (1 - s)) (Ioo 0 1) := fun a ha b hb hab =>
  sub_le_sub (Real.log_le_log ha.1 hab) (Real.log_le_log (sub_pos.2 hb.2) (by linarith))

theorem logit_sigmoid (τ : ℝ) : Real.log (Real.sigmoid τ) - Real.log (1 - Real.sigmoid τ) = τ := by
  rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg τ, Real.log_mul (Real.sigmoid_pos τ).ne' (Real.exp_pos _).ne', Real.log_exp]; ring

namespace EndText

/-- **l. 18516–18519 with l. 18570**, in the form of Proposition 7.1: the closure `{x₀, x₁} ∪ z(ℝ)` of an
orbit of finite length is one curve on `[0,1]`, no longer than the orbit -/
theorem curve_of_orbit {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {z : ℝ → V} {x₀ x₁ : V} {K : ℝ} (hz : Differentiable ℝ z) (h₀ : Tendsto z atBot (𝓝 x₀))
    (h₁ : Tendsto z atTop (𝓝 x₁)) (hK : ∫⁻ τ, ENNReal.ofReal ‖deriv z τ‖ ≤ ENNReal.ofReal K) :
    ∃ Γ : ℝ → V, ContinuousOn Γ (Icc 0 1) ∧ Γ '' Icc 0 1 = {x₀, x₁} ∪ range z ∧
      eVariationOn Γ (Icc 0 1) ≤ ENNReal.ofReal K := by
  set ψ : ℝ → ℝ := fun s => Real.log s - Real.log (1 - s)
  set Γ := extendFrom (Ioo (0 : ℝ) 1) (z ∘ ψ) with hΓ
  have hψ : ContinuousOn ψ (Ioo 0 1) := fun s hs =>
    ((Real.continuousAt_log hs.1.ne').sub ((continuousAt_const.sub continuousAt_id).log (sub_pos.2 hs.2).ne')).continuousWithinAt
  have hc : ContinuousOn (z ∘ ψ) (Ioo 0 1) := hz.continuous.comp_continuousOn hψ
  have c0 : Tendsto (z ∘ ψ) (𝓝[>] 0) (𝓝 x₀) := h₀.comp tendsto_logit_zero
  have c1 : Tendsto (z ∘ ψ) (𝓝[<] 1) (𝓝 x₁) := h₁.comp tendsto_logit_one
  have hcont : ContinuousOn Γ (Icc 0 1) := continuousOn_Icc_extendFrom_Ioo hc c0 c1
  have e0 : Γ 0 = x₀ := eq_lim_at_left_extendFrom_Ioo zero_lt_one c0
  have e1 : Γ 1 = x₁ := eq_lim_at_right_extendFrom_Ioo zero_lt_one c1
  have e : EqOn Γ (z ∘ ψ) (Ioo 0 1) := fun s hs => extendFrom_eq (subset_closure hs) (hc s hs)
  refine ⟨Γ, hcont, ?_, ?_⟩
  · rw [← Ioo_union_both zero_le_one, image_union, image_pair, e0, e1, e.image_eq, image_comp, union_comm]
    congr 1
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro _ ⟨τ, rfl⟩
    exact ⟨τ, ⟨Real.sigmoid τ, ⟨Real.sigmoid_pos τ, Real.sigmoid_lt_one τ⟩, logit_sigmoid τ⟩, rfl⟩
  · have n1 : (𝓝[Iic 1 ∩ Ioi 0] (0 : ℝ)).NeBot := by
      rw [inter_comm, Ioi_inter_Iic]
      exact left_nhdsWithin_Ioc_neBot zero_lt_one
    have n2 : (𝓝[Ioi 0 ∩ Iio 1] (1 : ℝ)).NeBot := by
      rw [Ioi_inter_Iio]
      exact right_nhdsWithin_Ioo_neBot zero_lt_one
    have h1 := eVariationOn.eVariationOn_inter_Ioi_eq_inter_Ici_of_continuousWithinAt (f := Γ) (s := Iic 1) (a := 0) n1
      (by rw [inter_comm, Ici_inter_Iic]; exact hcont 0 ⟨le_rfl, zero_le_one⟩)
    have h2 := eVariationOn.eVariationOn_inter_Iio_eq_inter_Iic_of_continuousWithinAt (f := Γ) (s := Ioi 0) (a := 1) n2
      (by rw [Ioi_inter_Iic]; exact (hcont 1 ⟨zero_le_one, le_rfl⟩).mono Ioc_subset_Icc_self)
    rw [inter_comm (Iic 1), inter_comm (Iic 1), Ioi_inter_Iic, Ici_inter_Iic] at h1
    rw [Ioi_inter_Iio, Ioi_inter_Iic] at h2
    rw [← h1, ← h2, eVariationOn.eq_of_eqOn e]
    refine (eVariationOn.comp_le_of_monotoneOn z ψ monotoneOn_logit (mapsTo_univ _ _)).trans
      ((eVariationOn_univ_le_lintegral_deriv hz).trans ?_)
    simpa only [ofReal_norm] using hK

end EndText
end SGF
