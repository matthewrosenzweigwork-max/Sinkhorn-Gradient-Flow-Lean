module
public import SinkhornGradientFlow.Interval.IntervalReal
import SinkhornGradientFlow.Interval.Growth
import Mathlib.Tactic

/-! # The constants in the interpolation estimates

Manuscript lines 11807-11880: constants that depend only on `s` and `p`, for every finite set of sites in `[-R, R]`. -/

public section
open MeasureTheory Set Matrix Filter Topology
noncomputable section
namespace SGF

/-- the list `(x₁, x₁, …, x_N, x_N)` of the points of `F`, as pairs (point, order) -/
@[expose] def IsSiteTuple {m : ℕ} (F : Finset ℝ) (t : Fin (m + 1) → ℝ × ℕ) : Prop :=
  m + 1 = 2 * F.card ∧ (∀ i j, i < j → LexLT (t i) (t j)) ∧ (∀ a, (∃ k, t k = a) ↔ a.1 ∈ F ∧ a.2 ≤ 1) ∧ ∀ k, (t k).2 = 1 → Odd (k : ℕ)

/-- the bounds of `exists_interp_le` for one list -/
@[expose] def HasInterpBounds (W : ℝ → ℝ) (C' : ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ × ℕ) (L : ℝ) : Prop :=
  (tupMat (bridgeKernel (weightV W)) t t).det ≠ 0 ∧
      (∀ k l : Fin (m + 1), Even (l + k : ℕ) → IsRunTuple (t ∘ k.succAbove) → IsRunTuple (t ∘ l.succAbove) →
        0 < (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k l) ∧
      (∀ x y, |x| ≤ L → |y| ≤ L → (∀ i, (t i).1 ≠ x) → (∀ i, (t i).1 ≠ y) →
        |interpH (bridgeKernel (weightV W)) t x y| ≤ heatKernel 1 0 * lossE C' (m + 2) L) ∧
      ∀ k, IsRunTuple (t ∘ k.succAbove) → ∀ y, |y| ≤ L → (∀ i, (t i).1 ≠ y) →
        |interpL (bridgeKernel (weightV W)) t y k| ≤ √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) * √(heatKernel 1 0) * lossE C' (m + 2) L ∧
          |interpP (bridgeKernel (weightV W)) t y k| ≤ √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) * √(heatKernel 1 0) * lossE C' (m + 2) L

theorem exists_site_bounds {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) :
    ∃ m₀ C₀ K C' M : ℝ, 0 ≤ K ∧ 0 ≤ C' ∧ 1 ≤ M ∧ ∀ f g, IsDualPair unitCoeff s p f g →
      IsHeatWeight (lineW U s f) m₀ C₀ ∧ (∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, |weightB (lineW U s f) τ y| ≤ K * (1 + |y|)) ∧
      ∀ R ≥ (2 : ℝ), ∀ F : Finset ℝ, (∀ x ∈ F, x ∈ s.meas.support ∩ Icc (-R) R) → ∀ (m : ℕ) (t : Fin (m + 1) → ℝ × ℕ), IsSiteTuple F t →
        ((m + 2 : ℕ) : ℝ) ≤ M * R ^ 2 ∧ ∀ L : ℝ, 2 ≤ L → (∀ i, |(t i).1| ≤ L) → HasInterpBounds (lineW U s f) C' t L := by
  obtain ⟨m₀, C₀, hm₀, hC₀, hW⟩ := h.exists_isHeatWeight
  obtain ⟨K, hK0, hK⟩ := IsHeatWeight.exists_weightB_le hm₀ hC₀
  obtain ⟨D₀, hD₀, hD⟩ := IsHeatWeight.exists_isBridgePotential hm₀ hC₀
  obtain ⟨C', hC', hI⟩ := exists_interp_le D₀
  obtain ⟨Cs, hCs, hcount⟩ := site_count h
  refine ⟨m₀, C₀, K, C', 4 * Cs + 1, hK0, hC', by linarith, fun f g hd => ?_⟩
  have w := hW f g hd
  refine ⟨w, fun τ hτ => hK _ w τ hτ, fun R hR F hF m t ⟨hm, ls, hr, _⟩ => ⟨?_, fun L hL hbL => ?_⟩⟩
  · obtain ⟨hsub, hfin, hc1, hc2⟩ := hcount R
    have hFcard : (F.card : ℝ) ≤ Cs * (1 + R ^ 2) := by
      refine le_trans ?_ (hc1.trans hc2)
      rw [← Set.ncard_coe_finset]
      exact_mod_cast Set.ncard_le_ncard (fun x hx => hF x hx) (hfin.subset hsub)
    have h1 : ((m + 2 : ℕ) : ℝ) = 2 * F.card + 1 := by
      have : m + 2 = 2 * F.card + 1 := by lia
      exact_mod_cast this
    rw [h1]
    nlinarith [mul_nonneg hCs (by nlinarith : 0 ≤ R ^ 2 - 1)]
  · exact hI _ (hD _ w) (fun r hr c hc x y => w.hasMixedDerivs hr hc x y) L m t hL (isRunTuple_site ls hr) ls
      (fun i => ((hr (t i)).1 ⟨i, rfl⟩).2) hbL

/-- the bound of (sc:eq:det-dkernel) with the losses written out -/
@[expose] def lossG (C' K : ℝ) (n : ℕ) (R y : ℝ) : ℝ := Real.exp 1 * (2 + 3 * K) * (R + 2 + |y|) * (3 * n : ℕ) ^ 2 *
  ((√(heatKernel 1 0) + heatKernel 1 0) * lossE C' n (R + 2 + |y|))

theorem heatKernel_zero_nonneg : 0 ≤ heatKernel 1 0 := by unfold heatKernel; positivity

theorem lossG_nonneg {K : ℝ} (hK : 0 ≤ K) (C' : ℝ) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : 0 ≤ lossG C' K n R y := by
  have := heatKernel_zero_nonneg
  unfold lossG lossE; positivity

/-- the losses are absorbed in the weight, for `|x| ≤ A R` -/
theorem exists_absorb {C' K M : ℝ} (hC' : 0 ≤ C') (hK : 0 ≤ K) (hM : 1 ≤ M) {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ R ≥ (2 : ℝ), ∀ n : ℕ, (n : ℝ) ≤ M * R ^ 2 → ∀ y,
      lossG C' K n (A * R) y * (1 + n * (√(heatKernel 1 0) * lossE C' n (A * R + 2))) ≤ outerWeight C R y := by
  have hκ := heatKernel_zero_nonneg
  set κ := heatKernel 1 0
  set B := Real.exp 1 * (2 + 3 * K) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨C, hC, hgrow⟩ := exists_growth C' (B * 9 * (√κ + κ) * (1 + √κ)) M hC' (by positivity) hM
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  refine ⟨C * A * (Real.log A + 1), by positivity, fun R hR n hn y => ?_⟩
  have hy := abs_nonneg y
  have hRA : R ≤ A * R := le_mul_of_one_le_left (by linarith) hA
  have h2 := hgrow (A * R) y n (hR.trans hRA) (hn.trans (by gcongr))
  have e2 : Real.exp (2 * (C' * (A * R + 2 + |y| + √((n : ℝ) * Real.log (2 + n + (A * R + 2 + |y|)))))) =
      lossE C' n (A * R + 2 + |y|) * lossE C' n (A * R + 2 + |y|) := by
    rw [lossE, ← Real.exp_add]; congr 1; ring
  rw [e2] at h2
  refine le_trans ?_ (h2.trans ?_)
  · rw [lossG, show ((3 * n : ℕ) : ℝ) = 3 * (n : ℝ) from Nat.cast_mul 3 n]
    exact absorb_le (b := √κ) hB0 (Real.sqrt_nonneg _) (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl (by unfold lossE; positivity)
      (mul_le_mul_of_nonneg_left (lossE_mono hC' _ (by linarith) (by linarith)) (Real.sqrt_nonneg _))
      (one_le_lossE hC' _ (by linarith)) (by positivity) le_rfl le_rfl
  · refine Real.exp_le_exp.2 ?_
    have h3 := one_le_log (L := R + |y|) (by linarith)
    rw [← add_assoc] at h3
    have h4 : Real.log (2 + A * R + |y|) ≤ (Real.log A + 1) * Real.log (2 + R + |y|) := by
      calc _ ≤ Real.log (A * (2 + R + |y|)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log A + Real.log (2 + R + |y|) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by nlinarith
    have h5 : √(Real.log (2 + A * R + |y|)) ≤ (Real.log A + 1) * √(Real.log (2 + R + |y|)) := by
      refine (Real.sqrt_le_sqrt h4).trans ?_
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have h6 : A * R + |y| ≤ A * (R + |y|) := by nlinarith
    calc _ ≤ C * (A * (R + |y|)) * ((Real.log A + 1) * √(Real.log (2 + R + |y|))) := by gcongr
      _ = _ := by ring

end SGF
