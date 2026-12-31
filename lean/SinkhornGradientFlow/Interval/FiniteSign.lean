module
public import SinkhornGradientFlow.Interval.SiteSetup
import SinkhornGradientFlow.Interval.Sites
import SinkhornGradientFlow.Interval.SelfTail
import Mathlib.Tactic

/-! # The sign in the finite case

Manuscript lines 11673-11701. -/

public section
open MeasureTheory Set Matrix Filter Topology
noncomputable section
namespace SGF
variable {U : ℝ → ℝ} {s p : PTwo ℝ} {f g fs : ℝ → ℝ}

/-- `(M⁻¹)_{2i,2j} > 0` and `-a_i = ∑_j (M⁻¹)_{2i,2j} z_1'(x_j)`, if `x₁ < ⋯ < x_N` are all the occupied sites -/
theorem finite_sites_identity (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs)
    {F : Finset ℝ} (hF : (F : Set ℝ) = s.meas.support) {m : ℕ} {t : Fin (m + 1) → ℝ × ℕ} (ht : IsSiteTuple F t) {k : Fin (m + 1)} (hk : (t k).2 = 1) :
    (∀ l, (t l).2 = 1 → 0 < (tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k l) ∧
      ∑ j with (t j).2 = 1, (tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k j * deriv (heatZ U s f fs) (t j).1 = -(selfA s fs).real {(t k).1} := by
  obtain ⟨m₀, C₀, K, C', M, hK0, hC', hM, H⟩ := exists_site_bounds h
  obtain ⟨w, -, H2⟩ := H f g hd
  rw [bridgeKernel_heatV_eq_weightV h hd]
  set W := lineW U s f with hWdef
  have hzval := integral_srcAt h hd hs
  have hFmem (y : ℝ) : y ∈ F ↔ y ∈ s.meas.support := by rw [← hF, Finset.mem_coe]
  obtain ⟨R₀, hR₀⟩ := (F.finite_toSet.isBounded).exists_norm_le
  have hR₀' (y) (hy : y ∈ F) : |y| ≤ max 2 R₀ := (hR₀ y hy).trans (le_max_right _ _)
  obtain ⟨-, H3⟩ := H2 (max 2 R₀) (le_max_left _ _) F (fun x hx => ⟨(hFmem x).1 hx, abs_le.1 (hR₀' x hx)⟩) m t ht
  obtain ⟨hm, ls, hr, hodd⟩ := ht
  have ot (i) : (t i).2 ≤ 1 := ((hr (t i)).1 ⟨i, rfl⟩).2
  have hmem (i) : (t i).1 ∈ s.meas.support := (hFmem _).1 ((hr (t i)).1 ⟨i, rfl⟩).1
  obtain ⟨hdet, hApos, -⟩ := H3 _ (le_max_left _ _) fun i => hR₀' _ ((hr (t i)).1 ⟨i, rfl⟩).1
  refine ⟨fun l hl => hApos k l ((hodd l hl).add_odd (hodd k hk)) (isRunTuple_site_succAbove ls hr hk) (isRunTuple_site_succAbove ls hr hl), ?_⟩
  set A := (tupMat (bridgeKernel (weightV W)) t t)⁻¹
  have hSi (j) : Integrable (srcAt W (t j)) (selfA s fs) ∧
      ∫ y, srcAt W (t j) y ∂selfA s fs = -(if (t j).2 = 1 then deriv (heatZ U s f fs) (t j).1 else 0) := by
    have := ot j
    rcases (by lia : (t j).2 = 0 ∨ (t j).2 = 1) with h1 | h1
    · rw [ite_eq_right (by rw [h1]; exact zero_ne_one), show t j = ((t j).1, 0) from Prod.ext rfl h1]
      refine ⟨(hzval _).1.1, ?_⟩
      rw [(hzval _).1.2, heatZ_eq h hd hs, h.stationary _ (hmem j)]; simp
    · rw [ite_eq_left h1, show t j = ((t j).1, 1) from Prod.ext rfl h1]
      exact ⟨(hzval _).2.1, (hzval _).2.2⟩
  have e1 : ∫ y, ∑ j, A k j * srcAt W (t j) y ∂selfA s fs = -∑ j, A k j * (if (t j).2 = 1 then deriv (heatZ U s f fs) (t j).1 else 0) := by
    rw [integral_finsetSum _ fun j _ => (hSi j).1.const_mul _, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, (hSi j).2]; ring
  have e2 : ∫ y, ∑ j, A k j * srcAt W (t j) y ∂selfA s fs = (selfA s fs).real {(t k).1} := by
    rw [← integral_indicator_one (measurableSet_singleton _)]
    refine integral_congr_ae ?_
    filter_upwards [ae_selfA_mem_support s fs] with y hy
    obtain ⟨l₀, h₀⟩ := (hr (y, 0)).2 ⟨(hFmem y).2 hy, zero_le_one⟩
    obtain ⟨l₁, h₁⟩ := (hr (y, 1)).2 ⟨(hFmem y).2 hy, le_rfl⟩
    rw [w.srcL_site ot hdet hk h₀ h₁]
    by_cases hkl : k = l₁
    · rw [ite_eq_left hkl, indicator_of_mem (by rw [hkl, h₁]; exact rfl)]; rfl
    · rw [ite_eq_right hkl, indicator_of_notMem]
      intro hy'
      refine hkl (injective_of_lex ls ?_)
      rw [h₁]; exact Prod.ext hy'.symm hk
  rw [Finset.sum_filter, ← e2, e1, neg_neg]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- some site has `V' > 0`, for a stationary law with finite support -/
theorem finite_support_expanding (h : IsLineStationary U s p) (hfin : s.meas.support.Finite) :
    ∃ x ∈ s.meas.support, 0 < s.meas {x} ∧ 0 < deriv (velocity unitCoeff s p) x := by
  obtain ⟨f, g, hd⟩ := exists_isDualPair unitCoeff s p
  obtain ⟨fs, hs⟩ := exists_isDualPair_self unitCoeff s
  have hF : (hfin.toFinset : Set ℝ) = s.meas.support := hfin.coe_toFinset
  have hne : hfin.toFinset.Nonempty := by
    rw [hfin.toFinset_nonempty]
    exact Measure.nonempty_support (IsProbabilityMeasure.ne_zero s.meas)
  obtain ⟨m, t, ht⟩ := exists_siteTuple _ hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨k, hk⟩ := (ht.2.2.1 (x, 1)).2 ⟨hx, le_rfl⟩
  have hk1 : (t k).2 = 1 := by rw [hk]
  have hmem (i) : (t i).1 ∈ s.meas.support := by rw [← hF]; exact ((ht.2.2.1 (t i)).1 ⟨i, rfl⟩).1
  obtain ⟨hpos, hid⟩ := finite_sites_identity h hd hs hF ht hk1
  have ha : 0 < (selfA s fs).real {(t k).1} := by
    obtain ⟨c, hc, hi⟩ := h.exists_selfA_tail
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (selfA s fs) := (hi fs hs).mono' aestronglyMeasurable_const (.of_forall fun y => by
      rw [norm_one]; exact Real.one_le_exp (by positivity))
    have : IsFiniteMeasure (selfA s fs) := (integrable_const_iff.1 h1).resolve_left one_ne_zero
    exact ENNReal.toReal_pos (site_isolated h hs (hmem k)).2.2.ne' (measure_ne_top _ _)
  have hneg : ∑ j with (t j).2 = 1, (tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k j * deriv (heatZ U s f fs) (t j).1 < 0 := by
    rw [hid]; linarith
  obtain ⟨j, hj, hj'⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ.filter fun j => (t j).2 = 1) (g := fun _ => (0 : ℝ)) (by simpa using hneg)
  have hj1 : (t j).2 = 1 := (Finset.mem_filter.1 hj).2
  have h1 : deriv (heatZ U s f fs) (t j).1 < 0 := by
    by_contra hcon
    exact absurd (mul_nonneg (hpos j hj1).le (not_lt.1 hcon)) (not_le.2 hj')
  rw [(hasDerivAt_heatZ_of_mem_support h hd hs (hmem j)).deriv, neg_lt_zero] at h1
  exact ⟨_, hmem j, (site_isolated h hs (hmem j)).2.1, (pos_iff_pos_of_mul_pos h1).1 (heatOne_pos hs _)⟩

end SGF
