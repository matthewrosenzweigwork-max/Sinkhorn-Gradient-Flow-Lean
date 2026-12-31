module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Line.LogStep
public import SinkhornGradientFlow.Flow.LabelPlan
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport

/-!
# The logarithm is necessary for uniform descent (N073, lines 3626-3632)

If a step `c_N` never increases the divergence, for any configuration of `N` particles on the line
and any finitely supported target, then `limsup c_N log N ≤ 6`.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Line

/-- a finitely supported law close to a given one -/
lemma exists_finite_support_dist_lt (μ : PTwo ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ν : PTwo ℝ, ν.meas.support.Finite ∧ dist ν μ < r := by
  obtain ⟨ν, hd, s, hs⟩ := Metric.dense_iff.1
    (WassersteinSpace.dense_setOfPred_ae_mem_finset (p := 2) (X := ℝ) (by simp)) μ r hr
  refine ⟨ν, s.finite_toSet.subset ?_, hd⟩
  exact Measure.support_subset_of_isClosed s.finite_toSet.isClosed (mem_ae_iff.2 hs)

theorem log_step_bound (ε : Coeff) (c : ℕ → ℝ)
    (hc : ∀ (N : ℕ) [NeZero N] (X : Fin N → ℝ) (ν : PTwo ℝ), ν.meas.support.Finite →
      sinkhornDiv ε (empirical (particleStep ε ν (c N) X)) ν ≤ sinkhornDiv ε (empirical X) ν) :
    limsup (fun N : ℕ => ((c N * Real.log N : ℝ) : EReal)) atTop ≤ 6 := by
  by_contra hcon
  obtain ⟨c0, h60, h0⟩ := EReal.exists_between_coe_real (not_le.1 hcon)
  have h6 : (6 : ℝ) < c0 := EReal.coe_lt_coe_iff.1 h60
  have hfreq : ∃ᶠ N : ℕ in atTop, c0 < c N * Real.log N :=
    (frequently_lt_of_lt_limsup (h := h0)).mono fun N h => EReal.coe_lt_coe_iff.1 h
  -- the steps along the subsequence, completed to all `N`
  set h' : ℕ → ℝ := fun N => if c0 < c N * Real.log N then c N else c0 / Real.log N with hh
  have hlog : (6 : EReal) < liminf (fun N : ℕ => ((h' N * Real.log N : ℝ) : EReal)) atTop := by
    refine h60.trans_le (le_liminf_of_le (h := ?_))
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    refine EReal.coe_le_coe_iff.2 ?_
    by_cases h : c0 < c N * Real.log N
    · simp only [hh, ite_eq_left h]; exact h.le
    · simp only [hh, ite_eq_right h]; rw [div_mul_cancel₀ _ hl.ne']
  have hm : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 (Coeff.nn ε / 2)) := memLp_id_gaussianReal 2
  set γ : PTwo ℝ := lawOf (hm.toLp _) with hγ
  have hγm : γ.meas = gaussianReal 0 (Coeff.nn ε / 2) := by
    rw [hγ, lawOf_meas, Measure.map_congr hm.coeFn_toLp]
    exact Measure.map_id
  have hstep := log_step_necessary_aux ε h' hlog hγm
  obtain ⟨N, hN, hS, hN1⟩ :=
    (hfreq.and_eventually (hstep.and (eventually_ge_atTop 1))).exists
  have : NeZero N := ⟨by omega⟩
  obtain ⟨X, -, ρ, hρ, hX⟩ := hS
  obtain ⟨ν, hν, hd⟩ := exists_finite_support_dist_lt γ hρ
  have h1 := hX ν hν hd
  have e : h' N = c N := by simp only [hh, ite_eq_left hN]
  rw [e] at h1
  exact (hc N X ν hν).not_gt h1

end SGF.Line
