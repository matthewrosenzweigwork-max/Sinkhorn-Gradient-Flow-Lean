module
public import SinkhornGradientFlow.Interval.SiteSetup
import SinkhornGradientFlow.Interval.Growth
import SinkhornGradientFlow.Interval.OmittedSites
import Mathlib.Tactic

/-! # The weights of the sites, and the estimate for `|x| ≤ A R`

Manuscript lines 11915 (`0 ≤ √(d_i) z_1'(x_i) ≤ T_R`) and 11940 (the bound of Lemma A.3 for `|x| ≤ A R`). -/

public section
open MeasureTheory Set Matrix Filter Topology
noncomputable section
namespace SGF

/-- `0 ≤ √(d_i) z_i ≤ T`, as a statement on integrals; notation of `abs_le_of_omitted` -/
theorem weight_le_of_omitted {n : ℕ} {μ : Measure ℝ} {I : Set ℝ} (hI : MeasurableSet I) {A : Matrix (Fin n) (Fin n) ℝ}
    {S : Fin n → ℝ → ℝ} {z : Fin n → ℝ} (hS : ∀ j, Integrable (S j) μ) (hz : ∀ j, ∫ y, S j y ∂μ = -z j)
    {J : Fin n → Prop} (hz0 : ∀ j, ¬J j → z j = 0) (hz1 : ∀ j, 0 ≤ z j)
    {k : Fin n} (hk : J k) (hA : ∀ l, J l → 0 < A k l) (hLI : ∀ᵐ y ∂μ, y ∈ I → 0 ≤ ∑ j, A k j * S j y)
    {G : ℝ → ℝ} (hG : IntegrableOn G Iᶜ μ) (hLb : ∀ y ∈ Iᶜ, |∑ j, A k j * S j y| ≤ √(A k k) * G y) :
    √(A k k) * z k ≤ ∫ y in Iᶜ, G y ∂μ := by
  classical
  have hd := hA k hk
  have i1 : Integrable (fun y => ∑ j, A k j * S j y) μ := integrable_finsetSum _ fun j _ => (hS j).const_mul _
  have e1 : ∫ y, ∑ j, A k j * S j y ∂μ = -∑ j, A k j * z j := by
    rw [integral_finsetSum _ fun j _ => (hS j).const_mul _, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hz]; ring
  have h2 : A k k * z k ≤ ∑ j, A k j * z j := by
    refine Finset.single_le_sum (f := fun j => A k j * z j) (fun j _ => ?_) (Finset.mem_univ k)
    by_cases hj : J j
    · exact mul_nonneg (hA j hj).le (hz1 j)
    · simp only [hz0 j hj, mul_zero, le_refl]
  have h3 : 0 ≤ ∫ y in I, ∑ j, A k j * S j y ∂μ := setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' hI).2 hLI)
  have h4 : -∫ y in Iᶜ, ∑ j, A k j * S j y ∂μ ≤ √(A k k) * ∫ y in Iᶜ, G y ∂μ := by
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hG.const_mul _) ((ae_restrict_iff' hI.compl).2 (.of_forall fun y hy => hLb y hy))
  have h5 := integral_add_compl hI i1
  have h7 : 0 < √(A k k) := Real.sqrt_pos.2 hd
  refine le_of_mul_le_mul_left ?_ h7
  rw [← mul_assoc, Real.mul_self_sqrt hd.le]
  linarith

theorem kernel_le_lossG {C' K L y : ℝ} (hK : 0 ≤ K) (hκ : 0 ≤ heatKernel 1 0) (hL : 0 ≤ L) (hy : 0 ≤ |y|) (h : 1 ≤ lossE C' 1 (L + 2 + |y|)) :
    (K + 2) * (L + 2 + |y|) * heatKernel 1 0 ≤ lossG C' K 1 L y := by
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : K + 2 ≤ Real.exp 1 * (2 + 3 * K) := by nlinarith
  have h2 : (1 : ℝ) ≤ (3 * 1 : ℕ) ^ 2 := by norm_num
  have h3 : heatKernel 1 0 ≤ (√(heatKernel 1 0) + heatKernel 1 0) * lossE C' 1 (L + 2 + |y|) := by
    have := Real.sqrt_nonneg (heatKernel 1 0)
    nlinarith
  rw [lossG]
  calc _ = (K + 2) * (L + 2 + |y|) * 1 * heatKernel 1 0 := by ring
    _ ≤ _ := by gcongr

theorem interval_bounds_real {U : ℝ → ℝ} {s p : PTwo ℝ} (h : IsLineStationary U s p) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, ∀ f g fs : ℝ → ℝ, IsDualPair unitCoeff s p f g → IsDualPair unitCoeff s s fs fs → ∀ R ≥ (2 : ℝ),
      (∀ x ∈ s.meas.support ∩ Icc (-R) R, deriv (velocity unitCoeff s p) x ≤ 0) →
      IntegrableOn (outerWeight C R) (Icc (-R) R)ᶜ (selfA s fs) →
        (∀ F : Finset ℝ, (F : Set ℝ) = s.meas.support ∩ Icc (-R) R → ∀ (m : ℕ) (t : Fin (m + 1) → ℝ × ℕ), IsSiteTuple F t →
          ∀ k, (t k).2 = 1 → √((tupMat (bridgeKernel (heatV U s f)) t t)⁻¹ k k) * deriv (heatZ U s f fs) (t k).1 ≤
            ∫ y in (Icc (-R) R)ᶜ, outerWeight C R y ∂selfA s fs) ∧
        ∀ x, |x| ≤ A * R → |heatZ U s f fs x| ≤ ∫ y in (Icc (-R) R)ᶜ, outerWeight C R y ∂selfA s fs := by
  obtain ⟨m₀, C₀, K, C', M, hK0, hC', hM, H⟩ := exists_site_bounds h
  obtain ⟨Cs, hCs, hcount⟩ := site_count h
  obtain ⟨C, hC, habs⟩ := exists_absorb hC' hK0 hM hA
  have hκ := heatKernel_zero_nonneg
  refine ⟨C, fun f g fs hd hs R hR hV hint => ?_⟩
  obtain ⟨w, hb', H2⟩ := H f g hd
  have hb := hb' 0 ⟨le_rfl, zero_le_one⟩
  rw [bridgeKernel_heatV_eq_weightV h hd]
  set W := lineW U s f with hWdef
  have hzval := integral_srcAt h hd hs
  have hRA : R ≤ A * R := le_mul_of_one_le_left (by linarith) hA
  have hG0 (y : ℝ) : 0 ≤ outerWeight C R y := (Real.exp_pos _).le
  -- the data for a list of all sites in the interval
  have main {F : Finset ℝ} (hF : (F : Set ℝ) = s.meas.support ∩ Icc (-R) R) {m : ℕ} {t : Fin (m + 1) → ℝ × ℕ} (ht : IsSiteTuple F t) :
      (∀ k, (t k).2 = 1 → √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) * deriv (heatZ U s f fs) (t k).1 ≤
            ∫ y in (Icc (-R) R)ᶜ, outerWeight C R y ∂selfA s fs) ∧
        ∀ x, |x| ≤ A * R → x ∉ F → |heatZ U s f fs x| ≤ ∫ y in (Icc (-R) R)ᶜ, outerWeight C R y ∂selfA s fs := by
    have hFmem (y : ℝ) : y ∈ F ↔ y ∈ s.meas.support ∩ Icc (-R) R := by rw [← hF, Finset.mem_coe]
    obtain ⟨hn, H3⟩ := H2 R hR F (fun x hx => (hFmem x).1 hx) m t ht
    obtain ⟨hm, ls, hr, hodd⟩ := ht
    have ot (i) : (t i).2 ≤ 1 := ((hr (t i)).1 ⟨i, rfl⟩).2
    have hmem (i) : (t i).1 ∈ s.meas.support ∩ Icc (-R) R := (hFmem _).1 ((hr (t i)).1 ⟨i, rfl⟩).1
    have hFb (y) (hy : y ∈ F) : |y| ≤ A * R := (abs_le.2 ((hFmem y).1 hy).2).trans hRA
    obtain ⟨hdet, hApos, -, hLP⟩ := H3 (A * R + 2) (by linarith) fun i => (hFb _ ((hr (t i)).1 ⟨i, rfl⟩).1).trans (by linarith)
    set q := √(heatKernel 1 0) * lossE C' (m + 2) (A * R + 2) with hq
    have hq0 : 0 ≤ q := by rw [hq]; unfold lossE; positivity
    have hden : 0 < 1 + ((m + 1 : ℕ) : ℝ) * q := by positivity
    have hG1 (y : ℝ) : lossG C' K (m + 2) (A * R) y ≤ (1 + ((m + 1 : ℕ) : ℝ) * q)⁻¹ * outerWeight C R y := by
      rw [← div_eq_inv_mul, le_div_iff₀ hden]
      refine le_trans ?_ (habs R hR (m + 2) hn y)
      refine mul_le_mul_of_nonneg_left ?_ (lossG_nonneg hK0 _ _ (by linarith) _)
      have : ((m + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) := Nat.cast_le.2 (Nat.le_succ _)
      gcongr
    have hG2 (y : ℝ) : (1 + ((m + 1 : ℕ) : ℝ) * q)⁻¹ * outerWeight C R y ≤ outerWeight C R y :=
      mul_le_of_le_one_left (hG0 y) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
    have hsplit (y κ' : ℝ) (hκ' : κ' ≤ √(heatKernel 1 0) + heatKernel 1 0) :
        Real.exp 1 * (2 + 3 * K) * (A * R + 2 + |y|) * (3 * (m + 2) : ℕ) ^ 2 * (κ' * lossE C' (m + 2) (A * R + 2 + |y|)) ≤ lossG C' K (m + 2) (A * R) y := by
      have : 0 ≤ A * R := by linarith
      rw [lossG]; unfold lossE; gcongr
    have hsite {y : ℝ} (hy : y ∈ s.meas.support) (hyI : y ∈ Icc (-R) R) : ∃ l₀ l₁, t l₀ = (y, 0) ∧ t l₁ = (y, 1) := by
      have := (hFmem y).2 ⟨hy, hyI⟩
      obtain ⟨l₀, h₀⟩ := (hr (y, 0)).2 ⟨this, zero_le_one⟩
      obtain ⟨l₁, h₁⟩ := (hr (y, 1)).2 ⟨this, le_rfl⟩
      exact ⟨l₀, l₁, h₀, h₁⟩
    have hor (j) : t j = ((t j).1, 0) ∨ t j = ((t j).1, 1) := by
      have := ot j
      rcases (by lia : (t j).2 = 0 ∨ (t j).2 = 1) with h1 | h1
      · exact .inl (Prod.ext rfl h1)
      · exact .inr (Prod.ext rfl h1)
    have hSi (j) : Integrable (srcAt W (t j)) (selfA s fs) := by
      rcases hor j with ha | ha <;> rw [ha]
      · exact (hzval _).1.1
      · exact (hzval _).2.1
    have hSz (j) : ∫ y, srcAt W (t j) y ∂selfA s fs = -(if (t j).2 = 0 then 0 else deriv (heatZ U s f fs) (t j).1) := by
      have := ot j
      rcases (by lia : (t j).2 = 0 ∨ (t j).2 = 1) with h1 | h1
      · rw [show t j = ((t j).1, 0) from Prod.ext rfl h1, (hzval _).1.2, heatZ_eq h hd hs, h.stationary _ (hmem j).1]; simp
      · rw [show t j = ((t j).1, 1) from Prod.ext rfl h1, (hzval _).2.2]; simp
    have hz0 (j) (hj : ¬(t j).2 = 1) : (if (t j).2 = 0 then 0 else deriv (heatZ U s f fs) (t j).1) = 0 := by
      have := ot j; exact ite_eq_left (by lia)
    have hz1 (j) : 0 ≤ if (t j).2 = 0 then 0 else deriv (heatZ U s f fs) (t j).1 := by
      split_ifs with h1
      · exact le_rfl
      · rw [(hasDerivAt_heatZ_of_mem_support h hd hs (hmem j).1).deriv, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos (heatOne_pos hs (t j).1).le (hV _ (hmem j))
    have hAk (k l) (hk : (t k).2 = 1) (hl : (t l).2 = 1) : 0 < (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k l :=
      hApos k l ((hodd l hl).add_odd (hodd k hk)) (isRunTuple_site_succAbove ls hr hk) (isRunTuple_site_succAbove ls hr hl)
    have hLI (k) (hk : (t k).2 = 1) : ∀ᵐ y ∂selfA s fs, y ∈ Icc (-R) R → 0 ≤ ∑ j, (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j * srcAt W (t j) y := by
      filter_upwards [ae_selfA_mem_support s fs] with y hy hyI
      obtain ⟨l₀, l₁, h₀, h₁⟩ := hsite hy hyI
      rw [w.srcL_site ot hdet hk h₀ h₁]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    have hLb (k) (hk : (t k).2 = 1) (y : ℝ) : |∑ j, (tupMat (bridgeKernel (weightV W)) t t)⁻¹ k j * srcAt W (t j) y| ≤
        √((tupMat (bridgeKernel (weightV W)) t t)⁻¹ k k) * ((1 + ((m + 1 : ℕ) : ℝ) * q)⁻¹ * outerWeight C R y) :=
      (abs_srcL_le w hC' hb ls hr (hR.trans hRA) hFb H3 hk y).trans
        (mul_le_mul_of_nonneg_left ((hsplit y _ (le_add_of_nonneg_right hκ)).trans (hG1 y)) (Real.sqrt_nonneg _))
    refine ⟨fun k hk => ?_, fun x hx hxF => ?_⟩
    · have := weight_le_of_omitted (μ := selfA s fs) (I := Icc (-R) R) measurableSet_Icc (A := (tupMat (bridgeKernel (weightV W)) t t)⁻¹)
        hSi hSz (J := fun j => (t j).2 = 1) hz0 hz1 hk (fun l hl => hAk k l hk hl) (hLI k hk) hint
        fun y _ => (hLb k hk y).trans (mul_le_mul_of_nonneg_left (hG2 y) (Real.sqrt_nonneg _))
      rwa [ite_eq_right (by rw [hk]; exact one_ne_zero)] at this
    · have hxne (i) : (t i).1 ≠ x := fun hi => hxF (hi ▸ ((hr (t i)).1 ⟨i, rfl⟩).1)
      have key := abs_le_of_omitted (μ := selfA s fs) (I := Icc (-R) R) measurableSet_Icc (A := (tupMat (bridgeKernel (weightV W)) t t)⁻¹)
        (P := interpP (bridgeKernel (weightV W)) t x) (S₀ := srcAt W (x, 0)) (z₀ := heatZ U s f fs x)
        hSi hSz (hzval x).1.1 (hzval x).1.2 (J := fun j => (t j).2 = 1) hz0 hz1 hAk hLI
        (by
          filter_upwards [ae_selfA_mem_support s fs] with y hy hyI
          obtain ⟨l₀, l₁, h₀, h₁⟩ := hsite hy hyI
          exact w.srcH_site ot hdet x h₀ h₁)
        (hint.const_mul (1 + ((m + 1 : ℕ) : ℝ) * q)⁻¹) (fun y => mul_nonneg (inv_nonneg.2 hden.le) (hG0 y))
        (fun k hk y _ => hLb k hk y)
        (fun y _ => (abs_srcH_le w hC' hb ls hr (hR.trans hRA) hFb H3 hx hxF y).trans
          ((hsplit y _ (le_add_of_nonneg_left (Real.sqrt_nonneg _))).trans (hG1 y)))
        hq0 (fun j hj => by
          have := (hLP j (isRunTuple_site_succAbove ls hr hj) x (by linarith) hxne).2
          rw [hq, ← mul_assoc]; exact this)
      refine key.trans_eq ?_
      rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul]
  refine ⟨fun F hF m t ht k hk => (main hF ht).1 k hk, fun x hx => ?_⟩
  obtain ⟨hsub, hfin, -, -⟩ := hcount R
  have hfin' := hfin.subset hsub
  have hFc : (hfin'.toFinset : Set ℝ) = s.meas.support ∩ Icc (-R) R := hfin'.coe_toFinset
  by_cases hxF : x ∈ hfin'.toFinset
  · rw [heatZ_eq h hd hs, h.stationary x (hfin'.mem_toFinset.1 hxF).1, mul_zero, neg_zero, abs_zero]
    exact integral_nonneg hG0
  rcases hfin'.toFinset.eq_empty_or_nonempty with hFe | hFne
  · -- no sites in the interval
    have hnull : ∀ᵐ y ∂selfA s fs, y ∈ Icc (-R) R → srcAt W (x, 0) y = 0 := by
      filter_upwards [ae_selfA_mem_support s fs] with y hy hyI
      exact absurd (hfin'.mem_toFinset.2 ⟨hy, hyI⟩) (by rw [hFe]; exact Finset.notMem_empty y)
    obtain ⟨⟨i0, e0⟩, -⟩ := hzval x
    have h1 := integral_add_compl measurableSet_Icc (μ := selfA s fs) (s := Icc (-R) R) i0
    rw [integral_congr_ae ((ae_restrict_iff' measurableSet_Icc).2 hnull), integral_zero, zero_add, e0] at h1
    rw [← abs_neg, ← h1, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint (.of_forall fun y => ?_)
    have hy := abs_nonneg y
    have hAR0 : 0 ≤ A * R := by linarith
    have h2 := habs R hR 1 (by push_cast; nlinarith) y
    -- the bound with `n = 1` contains the bound of the kernel
    have h3 := hb' 1 ⟨zero_le_one, le_rfl⟩ x
    have h4 : heatKernel 1 (x - y) ≤ heatKernel 1 0 := by
      rw [heatKernel, heatKernel]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have : 0 ≤ (x - y) ^ 2 / (2 * 1) := by positivity
      rw [neg_div]; linarith
    have h5 : |x + weightB W 1 x - y| ≤ (K + 2) * (A * R + 2 + |y|) := by
      have h6 : |x + weightB W 1 x - y| ≤ A * R + K * (1 + A * R) + |y| := by
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx (h3.trans ?_))) le_rfl)
        gcongr
      nlinarith
    refine le_trans ?_ h2
    rw [Real.norm_eq_abs]
    simp only [srcAt, ite_true]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ heatKernel 1 (x - y) by unfold heatKernel; positivity)]
    have h7 := one_le_lossE hC' 1 (L := A * R + 2 + |y|) (by positivity)
    calc _ ≤ ((K + 2) * (A * R + 2 + |y|)) * heatKernel 1 0 :=
          mul_le_mul h5 h4 (by unfold heatKernel; positivity) ((abs_nonneg _).trans h5)
      _ ≤ lossG C' K 1 (A * R) y := kernel_le_lossG hK0 hκ hAR0 hy h7
      _ ≤ _ := le_mul_of_one_le_right (lossG_nonneg hK0 _ _ hAR0 _) (le_add_of_nonneg_right (by unfold lossE; positivity))
  · obtain ⟨m, t, hm, ls, hr, hodd⟩ := exists_siteTuple _ hFne
    exact (main hFc ⟨hm, ls, hr, hodd⟩).2 x hx hxF

end SGF
