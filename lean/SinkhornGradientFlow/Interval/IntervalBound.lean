module
public import SinkhornGradientFlow.Interval.SiteTuple
public import SinkhornGradientFlow.Interval.SiteInterp
public import SinkhornGradientFlow.Interval.ColumnUniform
public import SinkhornGradientFlow.Interval.Sites
import SinkhornGradientFlow.Interval.OmittedSites
import SinkhornGradientFlow.Interval.Growth
import Mathlib.Tactic

/-! # Assembly of the estimate for a finite interval

(sc:eq:det-dkernel) and the proof of Lemma `sc:lem:det-local`, manuscript lines 11845-11925. -/

public section
open MeasureTheory Set Matrix Filter Topology
noncomputable section
namespace SGF

/-- the size `exp(C (L + √(n log(2+n+L))))` of the losses -/
@[expose] def lossE (C : ℝ) (n : ℕ) (L : ℝ) : ℝ := Real.exp (C * (L + √(n * Real.log (2 + n + L))))

theorem lossE_mono {C : ℝ} (hC : 0 ≤ C) (n : ℕ) {L L' : ℝ} (hL : 0 ≤ L) (h : L ≤ L') : lossE C n L ≤ lossE C n L' := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold lossE
  have : Real.log (2 + n + L) ≤ Real.log (2 + n + L') := Real.log_le_log (by positivity) (by linarith)
  gcongr

theorem one_le_lossE {C : ℝ} (hC : 0 ≤ C) (n : ℕ) {L : ℝ} (hL : 0 ≤ L) : 1 ≤ lossE C n L := Real.one_le_exp (by positivity)

section
variable {W : ℝ → ℝ} {m₀ C₀ : ℝ} (w : IsHeatWeight W m₀ C₀) {C' K : ℝ} (hC' : 0 ≤ C') (hK : ∀ y, |weightB W 0 y| ≤ K * (1 + |y|))
  {m : ℕ} {t : Fin (m + 1) → ℝ × ℕ} {F : Finset ℝ} (ls : ∀ i j, i < j → LexLT (t i) (t j)) (hr : ∀ a, (∃ k, t k = a) ↔ a.1 ∈ F ∧ a.2 ≤ 1)
  {R : ℝ} (hR : 2 ≤ R) (hF : ∀ x ∈ F, |x| ≤ R)
  (hint : ∀ L : ℝ, 2 ≤ L → (∀ i, |(t i).1| ≤ L) → (tupMat (bridgeKernel (weightV W)) t t).det ≠ 0 ∧
      (∀ k l : Fin (m + 1), Even (l + k : ℕ) → IsRunTuple (t ∘ k.succAbove) → IsRunTuple (t ∘ l.succAbove) →
        0 < (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k l) ∧
      (∀ x y, |x| ≤ L → |y| ≤ L → (∀ i, (t i).1 ≠ x) → (∀ i, (t i).1 ≠ y) →
        |interpH (bridgeKernel (weightV W)) t x y| ≤ heatKernel 1 0 * lossE C' (m + 2) L) ∧
      ∀ k, IsRunTuple (t ∘ k.succAbove) → ∀ y, |y| ≤ L → (∀ i, (t i).1 ≠ y) →
        |interpL (bridgeKernel (weightV W)) t y k| ≤ √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) * √(heatKernel 1 0) * lossE C' (m + 2) L ∧
          |interpP (bridgeKernel (weightV W)) t y k| ≤ √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) * √(heatKernel 1 0) * lossE C' (m + 2) L)
include w hC' hK ls hr hR hF hint

/-- **(sc:eq:det-dkernel)** for `L_i`, with the losses written out -/
theorem abs_srcL_le {k : Fin (m + 1)} (hk : (t k).2 = 1) (y : ℝ) :
    |∑ j, (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j * srcAt W (t j) y| ≤ √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) *
      (Real.exp 1 * (2 + 3 * K) * (R + 2 + |y|) * (3 * (m + 2) : ℕ) ^ 2 * (√(heatKernel 1 0) * lossE C' (m + 2) (R + 2 + |y|))) := by
  have hy := abs_nonneg y
  have hK0 : 0 ≤ K := by have := (abs_nonneg _).trans (hK 0); simpa using this
  have hL : 2 ≤ R + 2 + |y| := by linarith
  have ot (i) : (t i).2 ≤ 1 := ((hr (t i)).1 ⟨i, rfl⟩).2
  have hF' (i) : |(t i).1| ≤ R + 2 + |y| := (hF _ ((hr (t i)).1 ⟨i, rfl⟩).1).trans (by linarith)
  obtain ⟨hdet, -, -, hLP⟩ := hint _ hL hF'
  have hS0 : 0 ≤ √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) * √(heatKernel 1 0) * lossE C' (m + 2) (R + 2 + |y|) := by
    unfold lossE; positivity
  refine (w.abs_sum_srcAt_le hK t ot _ hL (by linarith) (S := √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) * √(heatKernel 1 0) * lossE C' (m + 2) (R + 2 + |y|))
    fun y' hy' => ?_).trans ?_
  · change |interpL (bridgeKernel (weightV W)) t y' k| ≤ _
    by_cases hs : y' ∈ F
    · obtain ⟨l, hl⟩ := (hr (y', 0)).2 ⟨hs, zero_le_one⟩
      have := IsHeatWeight.interpL_site (W := W) hdet hk (l := l) (by rw [hl])
      rw [hl] at this
      rw [this, abs_zero]; exact hS0
    · refine (hLP k (isRunTuple_site_succAbove ls hr hk) y' ?_ fun i hi => hs (hi ▸ ((hr (t i)).1 ⟨i, rfl⟩).1)).1
      have h1 : 1 / (R + 2 + |y|) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have h2 : |y'| ≤ |y' - y| + |y| := by have := abs_add_le (y' - y) y; rwa [sub_add_cancel] at this
      linarith
  · have h1 : ((3 * (m + 1) : ℕ) : ℝ) ≤ (3 * (m + 2) : ℕ) := by exact_mod_cast (by lia)
    calc _ ≤ Real.exp 1 * (2 + 3 * K) * (R + 2 + |y|) * (3 * (m + 2) : ℕ) ^ 2 * (√((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) * √(heatKernel 1 0) * lossE C' (m + 2) (R + 2 + |y|)) := by gcongr
      _ = _ := by ring

/-- **(sc:eq:det-dkernel)** for `H_x`, with the losses written out -/
theorem abs_srcH_le {x : ℝ} (hx : |x| ≤ R) (hxF : x ∉ F) (y : ℝ) :
    |srcAt W (x, 0) y - ∑ j, interpP (bridgeKernel (weightV W)) t x j * srcAt W (t j) y| ≤
      Real.exp 1 * (2 + 3 * K) * (R + 2 + |y|) * (3 * (m + 2) : ℕ) ^ 2 * (heatKernel 1 0 * lossE C' (m + 2) (R + 2 + |y|)) := by
  have hy := abs_nonneg y
  have hκ : 0 ≤ heatKernel 1 0 := by unfold heatKernel; positivity
  have hL : 2 ≤ R + 2 + |y| := by linarith
  have ot (i) : (t i).2 ≤ 1 := ((hr (t i)).1 ⟨i, rfl⟩).2
  have hF' (i) : |(t i).1| ≤ R + 2 + |y| := (hF _ ((hr (t i)).1 ⟨i, rfl⟩).1).trans (by linarith)
  obtain ⟨hdet, -, hH, -⟩ := hint _ hL hF'
  let u : Fin (m + 2) → ℝ × ℕ := Fin.cons (x, 0) t
  let c : Fin (m + 2) → ℝ := Fin.cons 1 fun j => -interpP (bridgeKernel (weightV W)) t x j
  have ou (i) : (u i).2 ≤ 1 := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact zero_le_one
    · exact ot i
  have e1 : ∑ i, c i * srcAt W (u i) y = srcAt W (x, 0) y - ∑ j, interpP (bridgeKernel (weightV W)) t x j * srcAt W (t j) y := by
    rw [Fin.sum_univ_succ]
    simp only [c, u, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, Finset.sum_neg_distrib]; ring
  have e2 (y' : ℝ) : ∑ i, c i * mixedDeriv (bridgeKernel (weightV W)) (u i).2 0 (u i).1 y' = interpH (bridgeKernel (weightV W)) t x y' := by
    rw [Fin.sum_univ_succ, interpH, interpL, dotProduct_mulVec]
    simp only [c, u, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, Finset.sum_neg_distrib, mixedDeriv, iteratedDeriv_zero]
    rfl
  rw [← e1]
  refine w.abs_sum_srcAt_le hK u ou c hL (by linarith) fun y' hy' => ?_
  rw [e2]
  by_cases hs : y' ∈ F
  · obtain ⟨l, hl⟩ := (hr (y', 0)).2 ⟨hs, zero_le_one⟩
    have := IsHeatWeight.interpH_site (W := W) hdet x (l := l) (by rw [hl])
    rw [hl] at this
    rw [this, abs_zero]; unfold lossE; positivity
  · refine hH x y' (by linarith) ?_ (fun i hi => hxF (hi ▸ ((hr (t i)).1 ⟨i, rfl⟩).1)) fun i hi => hs (hi ▸ ((hr (t i)).1 ⟨i, rfl⟩).1)
    have h1 : 1 / (R + 2 + |y|) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h2 : |y'| ≤ |y' - y| + |y| := by have := abs_add_le (y' - y) y; rwa [sub_add_cancel] at this
    linarith

end

section
variable {U : ℝ → ℝ} {s p : PTwo ℝ} {f g fs : ℝ → ℝ} (h : IsLineStationary U s p) (hd : IsDualPair unitCoeff s p f g)
  (hs : IsDualPair unitCoeff s s fs fs)
include h hd hs

/-- `z_1 = -∫ (∂_y + b_0) K(x, ·) da` and `z_1' = -∫ (∂_y + b_0) ∂_x K(x, ·) da` -/
theorem integral_srcAt (x : ℝ) :
    (Integrable (srcAt (lineW U s f) (x, 0)) (selfA s fs) ∧ ∫ y, srcAt (lineW U s f) (x, 0) y ∂selfA s fs = -heatZ U s f fs x) ∧
      Integrable (srcAt (lineW U s f) (x, 1)) (selfA s fs) ∧ ∫ y, srcAt (lineW U s f) (x, 1) y ∂selfA s fs = -deriv (heatZ U s f fs) x := by
  obtain ⟨m, C, hm, hC, hW⟩ := h.exists_isHeatWeight
  have w := hW f g hd
  have eB (x : ℝ) : condMean unitCoeff s p x = x + weightB (lineW U s f) 1 x := by
    rw [condMean_cross_eq h hd, (heatU_eq hd h.potential w zero_le_one).2.1]
  have e0 : srcAt (lineW U s f) (x, 0) = fun y => -((y - condMean unitCoeff s p x) * heatKernel 1 (x - y)) := by
    funext y; simp only [srcAt, ite_true]; rw [eB]; ring
  have h1 := hasDerivAt_condMean h hd w x
  obtain ⟨i1, d1⟩ := hasDerivAt_heatZ_aux hs h hd x
  have e1 : srcAt (lineW U s f) (x, 1) = fun y => -(-((deriv (condMean unitCoeff s p) x + (y - x) * (condMean unitCoeff s p x - y)) * heatKernel 1 (x - y))) := by
    funext y; simp only [srcAt, one_ne_zero, ite_false, sourceX]; rw [eB, h1.deriv]; ring
  refine ⟨?_, ?_⟩
  · rw [e0, integral_neg, ← heatZ_eq_integral h hd hs]
    exact ⟨(integrable_column h hd hs x).fun_neg, rfl⟩
  · rw [e1, integral_neg, d1.deriv]
    exact ⟨i1.fun_neg, rfl⟩

end

theorem ae_selfA_mem_support (s : PTwo ℝ) (fs : ℝ → ℝ) : ∀ᵐ y ∂selfA s fs, y ∈ s.meas.support := by
  rw [selfA_eq]
  exact (withDensity_absolutelyContinuous _ _).ae_le Measure.support_mem_ae

end SGF
