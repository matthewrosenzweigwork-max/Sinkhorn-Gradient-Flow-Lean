module
public import SinkhornGradientFlow.Interval.SiteSetup
import SinkhornGradientFlow.Interval.Growth
import Mathlib.Tactic

/-! # The estimates for `L_i`, `P_i`, `H_x`

(sc:eq:det-kernel) and (sc:eq:det-dkernel), manuscript lines 11807 and 11895, for every finite set of sites in `[-R, R]`. The list
`X = (x₁, x₁, …, x_N, x_N)` is a tuple `t` of pairs (point, order); the index `2i` of the text is an index `k` of order one. -/

public section
open MeasureTheory Set Matrix Filter Topology
noncomputable section
namespace SGF

section
variable {W : ℝ → ℝ} {m₀ C₀ : ℝ} (w : IsHeatWeight W m₀ C₀) {n : ℕ} {t : Fin n → ℝ × ℕ}

theorem interpP_site (hdet : (tupMat (bridgeKernel (weightV W)) t t).det ≠ 0) {l : Fin n} (hl : (t l).2 = 0) (j : Fin n) :
    interpP (bridgeKernel (weightV W)) t (t l).1 j = if l = j then 1 else 0 := by
  have h1 : rowAt (bridgeKernel (weightV W)) t (t l).1 = Pi.single l 1 ᵥ* tupMat (bridgeKernel (weightV W)) t t := by
    funext i
    rw [single_one_vecMul]
    simp only [rowAt, tupMat, row, of_apply, hl]
  rw [interpP, h1, vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), vecMul_one, Pi.single_apply]
  simp only [eq_comm]

/-- `H_x = 0` if `x` is a site -/
theorem interpH_site_left (hdet : (tupMat (bridgeKernel (weightV W)) t t).det ≠ 0) {l : Fin n} (hl : (t l).2 = 0) (y : ℝ) :
    interpH (bridgeKernel (weightV W)) t (t l).1 y = 0 := by
  rw [interpH, interpL, dotProduct_mulVec]
  change _ - ∑ j, interpP (bridgeKernel (weightV W)) t (t l).1 j * colAt (bridgeKernel (weightV W)) t y j = 0
  simp only [interpP_site hdet hl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, colAt, hl]
  simp [mixedDeriv]

include w in
theorem hasDerivAt_interpL (ht : ∀ i, (t i).2 ≤ 1) (k : Fin n) (y : ℝ) :
    HasDerivAt (fun y => interpL (bridgeKernel (weightV W)) t y k)
      (∑ j, (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j * srcAt W (t j) y - weightB W 0 y * interpL (bridgeKernel (weightV W)) t y k) y := by
  have h1 : HasDerivAt (fun y => ∑ j, (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j * mixedDeriv (bridgeKernel (weightV W)) (t j).2 0 (t j).1 y)
      (∑ j, (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j * mixedDeriv (bridgeKernel (weightV W)) (t j).2 1 (t j).1 y) y :=
    HasDerivAt.fun_sum fun j _ => (w.hasDerivAt_mixedDeriv (ht j) y).const_mul _
  refine h1.congr_deriv ?_
  change _ = _ - weightB W 0 y * ∑ j, (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j * mixedDeriv (bridgeKernel (weightV W)) (t j).2 0 (t j).1 y
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [w.mixedDeriv_one_eq (ht j)]; ring

include w in
theorem hasDerivAt_interpH (ht : ∀ i, (t i).2 ≤ 1) (x y : ℝ) :
    HasDerivAt (fun y => interpH (bridgeKernel (weightV W)) t x y)
      (srcAt W (x, 0) y - ∑ j, interpP (bridgeKernel (weightV W)) t x j * srcAt W (t j) y - weightB W 0 y * interpH (bridgeKernel (weightV W)) t x y) y := by
  have e (y : ℝ) : interpH (bridgeKernel (weightV W)) t x y = mixedDeriv (bridgeKernel (weightV W)) 0 0 x y -
      ∑ j, interpP (bridgeKernel (weightV W)) t x j * mixedDeriv (bridgeKernel (weightV W)) (t j).2 0 (t j).1 y := by
    rw [interpH, interpL, dotProduct_mulVec]
    simp only [mixedDeriv, iteratedDeriv_zero]; rfl
  have h1 := (w.hasDerivAt_mixedDeriv (a := (x, 0)) zero_le_one y).fun_sub
    (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (w.hasDerivAt_mixedDeriv (ht j) y).const_mul (interpP (bridgeKernel (weightV W)) t x j))
  rw [show (fun y => interpH (bridgeKernel (weightV W)) t x y) = _ from funext e]
  refine h1.congr_deriv ?_
  rw [e, w.mixedDeriv_one_eq (a := (x, 0)) zero_le_one]
  have h2 : ∑ j, interpP (bridgeKernel (weightV W)) t x j * mixedDeriv (bridgeKernel (weightV W)) (t j).2 1 (t j).1 y =
      ∑ j, interpP (bridgeKernel (weightV W)) t x j * srcAt W (t j) y -
        weightB W 0 y * ∑ j, interpP (bridgeKernel (weightV W)) t x j * mixedDeriv (bridgeKernel (weightV W)) (t j).2 0 (t j).1 y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [w.mixedDeriv_one_eq (ht j)]; ring
  rw [h2]; ring

end

theorem exists_const_loss {C' M : ℝ} (hC' : 0 ≤ C') (hM : 1 ≤ M) {a : ℝ} (ha : 0 ≤ a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (L : ℝ), 2 ≤ L →
    (n : ℝ) ≤ M * L ^ 2 → a * lossE C' n L ≤ Real.exp (C * L * √(Real.log (2 + L))) := by
  have hM0 : 0 ≤ Real.log M := Real.log_nonneg hM
  refine ⟨a + C' * (1 + √(M * (Real.log M + 2))), by positivity, fun n L hL hn => ?_⟩
  have h1 := loss_le hM hL hn
  have h2 : 1 ≤ L * √(Real.log (2 + L)) := by
    have := Real.one_le_sqrt.2 (one_le_log hL); nlinarith
  have h3 : a ≤ Real.exp (a * (L * √(Real.log (2 + L)))) := by
    have : a ≤ a * (L * √(Real.log (2 + L))) := le_mul_of_one_le_right ha h2
    linarith [Real.add_one_le_exp (a * (L * √(Real.log (2 + L))))]
  calc _ ≤ Real.exp (a * (L * √(Real.log (2 + L)))) * Real.exp (C' * ((1 + √(M * (Real.log M + 2))) * (L * √(Real.log (2 + L))))) := by
        unfold lossE; gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **(sc:eq:det-kernel)** -/
theorem det_kernel_le {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) : ∃ C : ℝ, ∀ f g, IsDualPair unitCoeff s p f g →
    ∀ R ≥ (2 : ℝ), ∀ F : Finset ℝ, (∀ x ∈ F, x ∈ s.meas.support ∩ Icc (-R) R) → ∀ (m : ℕ) (t : Fin (m + 1) → ℝ × ℕ), IsSiteTuple F t →
      ∀ k, (t k).2 = 1 → 0 < (tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k k ∧ ∀ L ≥ R + 2, ∀ x y : ℝ, |x| ≤ L → |y| ≤ L →
        (|interpL (bridgeKernel (heatV U s f)) t y k| + |interpP (bridgeKernel (heatV U s f)) t x k|) /
            √((tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k k) + |interpH (bridgeKernel (heatV U s f)) t x y| ≤
          Real.exp (C * L * √(Real.log (2 + L))) := by
  obtain ⟨m₀, C₀, K, C', M, hK0, hC', hM, H⟩ := exists_site_bounds h
  have hκ := heatKernel_zero_nonneg
  obtain ⟨C, hC, hloss⟩ := exists_const_loss hC' hM (a := 2 * √(heatKernel 1 0) + heatKernel 1 0) (by positivity)
  refine ⟨C, fun f g hd R hR F hF m t ht k hk => ?_⟩
  obtain ⟨w, hb, H2⟩ := H f g hd
  rw [bridgeKernel_heatV_eq_weightV h hd]
  set W := lineW U s f
  obtain ⟨hn, H3⟩ := H2 R hR F hF m t ht
  obtain ⟨hm, ls, hr, hodd⟩ := ht
  have hbt {L : ℝ} (hL : R ≤ L) (i) : |(t i).1| ≤ L := (abs_le.2 (hF _ ((hr (t i)).1 ⟨i, rfl⟩).1).2).trans hL
  have hkr := isRunTuple_site_succAbove ls hr hk
  have hd0 : 0 < (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k :=
    (H3 R hR (hbt le_rfl)).2.1 k k (Even.add_self _) hkr hkr
  refine ⟨hd0, fun L hL x y hx hy => ?_⟩
  have hL2 : 2 ≤ L := by linarith
  obtain ⟨hdet, -, hH, hLP⟩ := H3 L hL2 (hbt (by linarith))
  have hsq := Real.sqrt_pos.2 hd0
  have hE0 : 0 ≤ lossE C' (m + 2) L := (Real.exp_pos _).le
  have hsite {z : ℝ} (hz : ¬ ∀ i, (t i).1 ≠ z) : ∃ l, t l = (z, 0) := by
    push Not at hz
    obtain ⟨i, hi⟩ := hz
    exact (hr (z, 0)).2 ⟨hi ▸ ((hr (t i)).1 ⟨i, rfl⟩).1, zero_le_one⟩
  have h1 : |interpL (bridgeKernel (weightV W)) t y k| ≤ √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) * √(heatKernel 1 0) * lossE C' (m + 2) L := by
    by_cases hs : ∀ i, (t i).1 ≠ y
    · exact (hLP k hkr y hy hs).1
    · obtain ⟨l, hl⟩ := hsite hs
      have := IsHeatWeight.interpL_site (W := W) hdet hk (l := l) (by rw [hl])
      rw [hl] at this; rw [this, abs_zero]; positivity
  have h2 : |interpP (bridgeKernel (weightV W)) t x k| ≤ √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) * √(heatKernel 1 0) * lossE C' (m + 2) L := by
    by_cases hs : ∀ i, (t i).1 ≠ x
    · exact (hLP k hkr x hx hs).2
    · obtain ⟨l, hl⟩ := hsite hs
      have := interpP_site (W := W) hdet (l := l) (by rw [hl]) k
      rw [ite_eq_right (fun hlk => by rw [← hlk, hl] at hk; exact zero_ne_one hk), hl] at this
      rw [this, abs_zero]; positivity
  have h3 : |interpH (bridgeKernel (weightV W)) t x y| ≤ heatKernel 1 0 * lossE C' (m + 2) L := by
    by_cases hs : ∀ i, (t i).1 ≠ x
    · by_cases hs' : ∀ i, (t i).1 ≠ y
      · exact hH x y hx hy hs hs'
      · obtain ⟨l, hl⟩ := hsite hs'
        have := IsHeatWeight.interpH_site (W := W) hdet x (l := l) (by rw [hl])
        rw [hl] at this; rw [this, abs_zero]; positivity
    · obtain ⟨l, hl⟩ := hsite hs
      have := interpH_site_left (W := W) hdet (l := l) (by rw [hl]) y
      rw [hl] at this; rw [this, abs_zero]; positivity
  refine le_trans ?_ (hloss (m + 2) L hL2 (hn.trans (by gcongr; linarith)))
  have h4 : (|interpL (bridgeKernel (weightV W)) t y k| + |interpP (bridgeKernel (weightV W)) t x k|) /
      √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) ≤ 2 * √(heatKernel 1 0) * lossE C' (m + 2) L := by
    rw [div_le_iff₀ hsq]
    linarith
  linarith

/-- **(sc:eq:det-dkernel)**, `𝒟_y = ∂_y + b_0` -/
theorem det_dkernel_le {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) : ∃ C : ℝ, ∀ f g, IsDualPair unitCoeff s p f g →
    ∀ R ≥ (2 : ℝ), ∀ F : Finset ℝ, (∀ x ∈ F, x ∈ s.meas.support ∩ Icc (-R) R) → ∀ (m : ℕ) (t : Fin (m + 1) → ℝ × ℕ), IsSiteTuple F t →
      ∀ k, (t k).2 = 1 → ∀ x y : ℝ, |x| ≤ R →
        |deriv (fun y => interpL (bridgeKernel (heatV U s f)) t y k) y + heatB U s f 0 y * interpL (bridgeKernel (heatV U s f)) t y k| /
            √((tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k k) +
          |deriv (fun y => interpH (bridgeKernel (heatV U s f)) t x y) y + heatB U s f 0 y * interpH (bridgeKernel (heatV U s f)) t x y| ≤
          Real.exp (C * (R + |y|) * √(Real.log (2 + R + |y|))) := by
  obtain ⟨m₀, C₀, K, C', M, hK0, hC', hM, H⟩ := exists_site_bounds h
  have hκ := heatKernel_zero_nonneg
  obtain ⟨C, hC, habs⟩ := exists_absorb hC' hK0 hM (A := 1) le_rfl
  refine ⟨C, fun f g hd R hR F hF m t ht k hk x y hx => ?_⟩
  obtain ⟨w, hb', H2⟩ := H f g hd
  have hb := hb' 0 ⟨le_rfl, zero_le_one⟩
  rw [bridgeKernel_heatV_eq_weightV h hd, (heatU_eq hd h.potential w le_rfl).2.1]
  set W := lineW U s f
  obtain ⟨hn, H3⟩ := H2 R hR F hF m t ht
  obtain ⟨hm, ls, hr, hodd⟩ := ht
  have ot (i) : (t i).2 ≤ 1 := ((hr (t i)).1 ⟨i, rfl⟩).2
  have hF' (z) (hz : z ∈ F) : |z| ≤ R := abs_le.2 (hF z hz).2
  have hbt (i) : |(t i).1| ≤ R := hF' _ ((hr (t i)).1 ⟨i, rfl⟩).1
  have hkr := isRunTuple_site_succAbove ls hr hk
  obtain ⟨hdet, hpos, -⟩ := H3 R hR hbt
  have hsq := Real.sqrt_pos.2 (hpos k k (Even.add_self _) hkr hkr)
  have hE0 : 0 ≤ lossE C' (m + 2) (R + 2 + |y|) := (Real.exp_pos _).le
  have hB0 : 0 ≤ Real.exp 1 * (2 + 3 * K) * (R + 2 + |y|) * (3 * (m + 2) : ℕ) ^ 2 := by positivity
  have h1 : |deriv (fun y => interpL (bridgeKernel (weightV W)) t y k) y + weightB W 0 y * interpL (bridgeKernel (weightV W)) t y k| /
      √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) ≤
        Real.exp 1 * (2 + 3 * K) * (R + 2 + |y|) * (3 * (m + 2) : ℕ) ^ 2 * (√(heatKernel 1 0) * lossE C' (m + 2) (R + 2 + |y|)) := by
    rw [(hasDerivAt_interpL w ot k y).deriv, sub_add_cancel, div_le_iff₀ hsq, mul_comm]
    exact abs_srcL_le w hC' hb ls hr hR hF' H3 hk y
  have h2 : |deriv (fun y => interpH (bridgeKernel (weightV W)) t x y) y + weightB W 0 y * interpH (bridgeKernel (weightV W)) t x y| ≤
        Real.exp 1 * (2 + 3 * K) * (R + 2 + |y|) * (3 * (m + 2) : ℕ) ^ 2 * (heatKernel 1 0 * lossE C' (m + 2) (R + 2 + |y|)) := by
    by_cases hxF : x ∈ F
    · obtain ⟨l, hl⟩ := (hr (x, 0)).2 ⟨hxF, zero_le_one⟩
      have h3 (y : ℝ) : interpH (bridgeKernel (weightV W)) t x y = 0 := by
        have := interpH_site_left (W := W) hdet (l := l) (by rw [hl]) y
        rwa [hl] at this
      simp only [h3, deriv_const, mul_zero, add_zero, abs_zero]; positivity
    · rw [(hasDerivAt_interpH w ot x y).deriv, sub_add_cancel]
      exact abs_srcH_le w hC' hb ls hr hR hF' H3 hx hxF y
  have h3 := habs R hR (m + 2) hn y
  rw [one_mul] at h3
  refine (add_le_add h1 h2).trans (le_trans ?_ h3)
  have h4 : 0 ≤ lossG C' K (m + 2) R y := lossG_nonneg hK0 _ _ (by linarith) _
  have h5 : 0 ≤ ((m + 2 : ℕ) : ℝ) * (√(heatKernel 1 0) * lossE C' (m + 2) (R + 2)) := by unfold lossE; positivity
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_right h4 (le_add_of_nonneg_right h5))
  rw [lossG]; ring

end SGF
