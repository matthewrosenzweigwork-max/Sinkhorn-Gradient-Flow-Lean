module
public import SinkhornGradientFlow.Interval.IntervalBound
import SinkhornGradientFlow.Interval.OmittedSites
import SinkhornGradientFlow.Interval.Growth
import Mathlib.Tactic

/-! # The estimate for a finite interval when the right-hand side is finite

Proof of Lemma `sc:lem:det-local`, manuscript lines 11700-11925. -/

public section
open MeasureTheory Set Matrix Filter Topology
noncomputable section
namespace SGF

/-- the integrand on the right of (sc:eq:det-local) -/
@[expose] def outerWeight (C R y : ℝ) : ℝ := Real.exp (C * (R + |y|) * √(Real.log (2 + R + |y|)))

theorem interval_estimate_real {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) :
    ∃ C : ℝ, ∀ f g fs : ℝ → ℝ, IsDualPair unitCoeff s p f g → IsDualPair unitCoeff s s fs fs → ∀ R ≥ (2 : ℝ),
      (∀ x ∈ s.meas.support ∩ Icc (-R) R, deriv (velocity unitCoeff s p) x ≤ 0) →
      IntegrableOn (outerWeight C R) (Icc (-R) R)ᶜ (selfA s fs) → ∀ x ∈ Icc (-R) R,
        |heatZ U s f fs x| ≤ ∫ y in (Icc (-R) R)ᶜ, outerWeight C R y ∂selfA s fs := by
  obtain ⟨m₀, C₀, hm₀, hC₀, hW⟩ := h.exists_isHeatWeight
  obtain ⟨K, hK0, hK⟩ := IsHeatWeight.exists_weightB_le hm₀ hC₀
  obtain ⟨D₀, hD₀, hD⟩ := IsHeatWeight.exists_isBridgePotential hm₀ hC₀
  obtain ⟨C', hC', hI⟩ := exists_interp_le D₀
  obtain ⟨Cs, hCs, hcount⟩ := site_count h
  set κ := heatKernel 1 0 with hκdef
  have hκ : 0 ≤ κ := by rw [hκdef]; unfold heatKernel; positivity
  set B₀ := Real.exp 1 * (2 + 3 * K) with hB₀
  have hB₀0 : 0 ≤ B₀ := by positivity
  set A := B₀ * 9 * (√κ + κ) * (1 + √κ) + κ * (K + 2) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨C, hC, hgrow⟩ := exists_growth C' A (4 * Cs + 1) hC' hA0 (by linarith)
  refine ⟨C, fun f g fs hd hs R hR hV hint x hx => ?_⟩
  have w := hW f g hd
  set W := lineW U s f with hWdef
  have hR0 : 0 ≤ R := by linarith
  have hG0 (y : ℝ) : 0 ≤ outerWeight C R y := (Real.exp_pos _).le
  have hxR : |x| ≤ R := abs_le.2 hx
  obtain ⟨hsub, hfin, hc1, hc2⟩ := hcount R
  have hfin' := hfin.subset hsub
  set F := hfin'.toFinset with hFdef
  have hFmem (y : ℝ) : y ∈ F ↔ y ∈ s.meas.support ∩ Icc (-R) R := by rw [hFdef, Set.Finite.mem_toFinset]
  have hFcard : (F.card : ℝ) ≤ Cs * (1 + R ^ 2) := by
    rw [hFdef, ← Set.ncard_eq_toFinset_card _ hfin']; exact hc1.trans hc2
  have hzval := integral_srcAt h hd hs
  by_cases hxF : x ∈ F
  · rw [heatZ_eq h hd hs, h.stationary x ((hFmem x).1 hxF).1, mul_zero, neg_zero, abs_zero]
    exact integral_nonneg hG0
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · -- no sites in the interval
    have hnull : ∀ᵐ y ∂selfA s fs, y ∈ Icc (-R) R → srcAt W (x, 0) y = 0 := by
      filter_upwards [ae_selfA_mem_support s fs] with y hy hyI
      exact absurd ((hFmem y).2 ⟨hy, hyI⟩) (by rw [hFe]; exact Finset.notMem_empty y)
    obtain ⟨⟨i0, e0⟩, -⟩ := hzval x
    have h1 := integral_add_compl measurableSet_Icc (μ := selfA s fs) (s := Icc (-R) R) i0
    rw [integral_congr_ae ((ae_restrict_iff' measurableSet_Icc).2 hnull), integral_zero, zero_add, e0] at h1
    rw [← abs_neg, ← h1, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint (.of_forall fun y => ?_)
    have hy := abs_nonneg y
    have h2 := hgrow R y 0 hR (by simp only [Nat.cast_zero]; positivity)
    have h3 := hK W w 1 ⟨zero_le_one, le_rfl⟩ x
    have h4 : heatKernel 1 (x - y) ≤ κ := by
      rw [hκdef, heatKernel, heatKernel]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have : 0 ≤ (x - y) ^ 2 / (2 * 1) := by positivity
      rw [neg_div]; linarith
    have h5 : |x + weightB W 1 x - y| ≤ (K + 2) * (R + 2 + |y|) := by
      have h6 : |x + weightB W 1 x - y| ≤ R + K * (1 + R) + |y| := by
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hxR (h3.trans ?_))) le_rfl)
        gcongr
      nlinarith
    rw [Real.norm_eq_abs]
    simp only [srcAt, ite_true]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ heatKernel 1 (x - y) by unfold heatKernel; positivity)]
    calc _ ≤ ((K + 2) * (R + 2 + |y|)) * κ :=
          mul_le_mul h5 h4 (by unfold heatKernel; positivity) ((abs_nonneg _).trans h5)
      _ = κ * (K + 2) * ((R + 2 + |y|) * (1 + ((0 : ℕ) : ℝ)) ^ 3 * 1) := by push_cast; ring
      _ ≤ A * ((R + 2 + |y|) * (1 + ((0 : ℕ) : ℝ)) ^ 3 * Real.exp (2 * (C' * (R + 2 + |y| + √(((0 : ℕ) : ℝ) * Real.log (2 + ((0 : ℕ) : ℝ) + (R + 2 + |y|))))))) := by
          gcongr
          · rw [hA]; exact le_add_of_nonneg_left (by positivity)
          · exact Real.one_le_exp (by positivity)
      _ ≤ _ := h2
  · obtain ⟨m, t, hm, ls, hr, hodd⟩ := exists_siteTuple F hFne
    have ot (i) : (t i).2 ≤ 1 := ((hr (t i)).1 ⟨i, rfl⟩).2
    have hmem (i) : (t i).1 ∈ s.meas.support ∩ Icc (-R) R := (hFmem _).1 ((hr (t i)).1 ⟨i, rfl⟩).1
    have hF (y) (hy : y ∈ F) : |y| ≤ R := abs_le.2 ((hFmem y).1 hy).2
    have hint' := fun L (hL : (2 : ℝ) ≤ L) => hI (weightV W) (hD W w) (fun r hr c hc x y => w.hasMixedDerivs hr hc x y) L m t hL (isRunTuple_site ls hr) ls ot
    have hK' (y : ℝ) := hK W w 0 ⟨le_rfl, zero_le_one⟩ y
    have hxne (i) : (t i).1 ≠ x := fun hi => hxF (hi ▸ ((hr (t i)).1 ⟨i, rfl⟩).1)
    obtain ⟨hdet, hApos, -, hLP⟩ := hint' (R + 2) (by linarith) fun i => (hF _ ((hr (t i)).1 ⟨i, rfl⟩).1).trans (by linarith)
    set q := √κ * lossE C' (m + 2) (R + 2) with hq
    have hE (y : ℝ) : 1 ≤ lossE C' (m + 2) (R + 2 + |y|) := one_le_lossE hC' _ (by positivity)
    have hq0 : 0 ≤ q := by rw [hq]; unfold lossE; positivity
    have hden : 0 < 1 + ((m + 1 : ℕ) : ℝ) * q := by positivity
    -- the losses are absorbed in the weight
    have habs (y : ℝ) (κ' : ℝ) (hκ0' : 0 ≤ κ') (hκ' : κ' ≤ √κ + κ) : B₀ * (R + 2 + |y|) * (3 * (m + 2) : ℕ) ^ 2 * (κ' * lossE C' (m + 2) (R + 2 + |y|)) ≤
        (1 + ((m + 1 : ℕ) : ℝ) * q)⁻¹ * outerWeight C R y := by
      have hy := abs_nonneg y
      have hn : ((m + 2 : ℕ) : ℝ) ≤ (4 * Cs + 1) * R ^ 2 := by
        have h1 : ((m + 2 : ℕ) : ℝ) = 2 * F.card + 1 := by have : m + 2 = 2 * F.card + 1 := by lia
                                                           exact_mod_cast this
        rw [h1]
        nlinarith [mul_nonneg hCs (by nlinarith : 0 ≤ R ^ 2 - 1)]
      have h2 := hgrow R y (m + 2) hR hn
      rw [← div_eq_inv_mul, le_div_iff₀ hden]
      refine le_trans ?_ h2
      have e2 : Real.exp (2 * (C' * (R + 2 + |y| + √(((m + 2 : ℕ) : ℝ) * Real.log (2 + ((m + 2 : ℕ) : ℝ) + (R + 2 + |y|)))))) =
          lossE C' (m + 2) (R + 2 + |y|) * lossE C' (m + 2) (R + 2 + |y|) := by
        rw [lossE, ← Real.exp_add]; congr 1; ring
      rw [e2, show ((3 * (m + 2) : ℕ) : ℝ) = 3 * ((m + 2 : ℕ) : ℝ) from Nat.cast_mul 3 (m + 2)]
      exact absorb_le (b := √κ) hB₀0 (Real.sqrt_nonneg _) (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_le.2 (Nat.le_succ _)) hq0 (mul_le_mul_of_nonneg_left (lossE_mono hC' _ (by linarith) (by linarith)) (Real.sqrt_nonneg _))
        (hE y) hκ0' hκ' (by rw [hA]; exact le_add_of_nonneg_right (by positivity))
    have hsite {y : ℝ} (hy : y ∈ s.meas.support) (hyI : y ∈ Icc (-R) R) : ∃ l₀ l₁, t l₀ = (y, 0) ∧ t l₁ = (y, 1) := by
      have := (hFmem y).2 ⟨hy, hyI⟩
      obtain ⟨l₀, h₀⟩ := (hr (y, 0)).2 ⟨this, zero_le_one⟩
      obtain ⟨l₁, h₁⟩ := (hr (y, 1)).2 ⟨this, le_rfl⟩
      exact ⟨l₀, l₁, h₀, h₁⟩
    have hG := (hint.const_mul (1 + ((m + 1 : ℕ) : ℝ) * q)⁻¹)
    have key := abs_le_of_omitted (μ := selfA s fs) (I := Icc (-R) R) measurableSet_Icc (A := (tupMat (bridgeKernel (weightV W)) t t)⁻¹)
      (P := interpP (bridgeKernel (weightV W)) t x) (S := fun j => srcAt W (t j)) (S₀ := srcAt W (x, 0))
      (z := fun j => if (t j).2 = 0 then 0 else deriv (heatZ U s f fs) (t j).1) (z₀ := heatZ U s f fs x)
      (fun j => by
        have ha : t j = ((t j).1, 0) ∨ t j = ((t j).1, 1) := by
          have := ot j
          rcases (by lia : (t j).2 = 0 ∨ (t j).2 = 1) with h1 | h1
          · exact .inl (Prod.ext rfl h1)
          · exact .inr (Prod.ext rfl h1)
        rcases ha with ha | ha <;> rw [ha]
        · exact (hzval _).1.1
        · exact (hzval _).2.1)
      (fun j => by
        have := ot j
        rcases (by lia : (t j).2 = 0 ∨ (t j).2 = 1) with h1 | h1
        · rw [show t j = ((t j).1, 0) from Prod.ext rfl h1, (hzval _).1.2, heatZ_eq h hd hs, h.stationary _ (hmem j).1]; simp
        · rw [show t j = ((t j).1, 1) from Prod.ext rfl h1, (hzval _).2.2]; simp)
      (hzval x).1.1 (hzval x).1.2 (J := fun j => (t j).2 = 1)
      (fun j hj => by have := ot j; exact ite_eq_left (by lia))
      (fun j => by
        split_ifs with h1
        · exact le_rfl
        · rw [(hasDerivAt_heatZ_of_mem_support h hd hs (hmem j).1).deriv]
          have h2 := hV _ (hmem j)
          have h3 := heatOne_pos hs (t j).1
          rw [neg_nonneg]
          exact mul_nonpos_of_nonneg_of_nonpos h3.le h2)
      (fun k l hk hl => hApos k l ((hodd l hl).add_odd (hodd k hk)) (isRunTuple_site_succAbove ls hr hk) (isRunTuple_site_succAbove ls hr hl))
      (fun k hk => by
        filter_upwards [ae_selfA_mem_support s fs] with y hy hyI
        obtain ⟨l₀, l₁, h₀, h₁⟩ := hsite hy hyI
        rw [w.srcL_site ot hdet hk h₀ h₁]
        split_ifs
        · exact zero_le_one
        · exact le_rfl)
      (by
        filter_upwards [ae_selfA_mem_support s fs] with y hy hyI
        obtain ⟨l₀, l₁, h₀, h₁⟩ := hsite hy hyI
        exact w.srcH_site ot hdet x h₀ h₁)
      hG (fun y => mul_nonneg (inv_nonneg.2 hden.le) (hG0 y))
      (fun k hk y _ => (abs_srcL_le w hC' hK' ls hr hR hF hint' hk y).trans
        (mul_le_mul_of_nonneg_left (habs y _ (Real.sqrt_nonneg _) (le_add_of_nonneg_right hκ)) (Real.sqrt_nonneg _)))
      (fun y _ => (abs_srcH_le w hC' hK' ls hr hR hF hint' hxR hxF y).trans (habs y _ hκ (le_add_of_nonneg_left (Real.sqrt_nonneg _))))
      hq0 (fun j hj => by
        have := (hLP j (isRunTuple_site_succAbove ls hr hj) x (by linarith) hxne).2
        rw [hq, ← mul_assoc]; exact this)
    refine key.trans_eq ?_
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul]

end SGF
