module
public import SinkhornGradientFlow.Comparison.MeshCompare
import Mathlib.Tactic

/-! # Choice of the mesh times

Appendix A.2 of the manuscript: in each cell of the mesh of size `1/m` there is a time at which both the spatial
variation of the potential and `min(A, 1/τ)` are controlled by their integrals. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace SGF

/-- one time in each cell -/
theorem exists_tag {a b : ℝ} (hab : a < b) {f : ℝ → ℝ≥0∞} (hf : ∫⁻ τ in Ioo a b, f τ ≠ ⊤) :
    ∃ s ∈ Ioo a b, ENNReal.ofReal (b - a) * f s ≤ (∫⁻ τ in Ioo a b, f τ) + ENNReal.ofReal (b - a) := by
  by_contra hcon
  push Not at hcon
  set e := ENNReal.ofReal (b - a) with he
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  have het : e ≠ ⊤ := ENNReal.ofReal_ne_top
  set J := ∫⁻ τ in Ioo a b, f τ with hJ
  have h1 : ∫⁻ _τ in Ioo a b, (J + e) ≤ ∫⁻ τ in Ioo a b, e * f τ :=
    lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun τ hτ => (hcon τ hτ).le))
  rw [lintegral_const_mul' _ _ het, setLIntegral_const, Real.volume_Ioo, ← he, ← hJ, mul_comm e J] at h1
  have h2 := (ENNReal.mul_le_mul_iff_left he0 het).1 h1
  exact absurd h2 (not_le.2 (ENNReal.lt_add_right hf he0))

/-- the cells of the mesh -/
@[expose] def InCells (m : ℕ) (t : ℕ → ℝ) : Prop := ∀ j < m, t j ∈ Ioo ((j : ℝ) / m) ((j + 1 : ℝ) / m)

theorem exists_mesh {m : ℕ} (hm : 0 < m) {f : ℝ → ℝ≥0∞} (hf : ∫⁻ τ in Icc (0 : ℝ) 1, f τ ≤ 2) :
    ∃ t : ℕ → ℝ, IsMesh t ∧ InCells m t ∧ ∑ j ∈ Finset.range m, ENNReal.ofReal (1 / m) * f (t j) ≤ 3 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcell (j : ℕ) : (j : ℝ) / m < (j + 1 : ℝ) / m := by gcongr; linarith
  have hsub (j : ℕ) (hj : j < m) : Ioo ((j : ℝ) / m) ((j + 1 : ℝ) / m) ⊆ Icc 0 1 := fun x hx => by
    have h1 : (j + 1 : ℝ) / m ≤ 1 := by rw [div_le_one hm0]; exact_mod_cast hj
    exact ⟨le_trans (by positivity) hx.1.le, hx.2.le.trans h1⟩
  have hfin (j : ℕ) (hj : j < m) : ∫⁻ τ in Ioo ((j : ℝ) / m) ((j + 1 : ℝ) / m), f τ ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) ((lintegral_mono_set (hsub j hj)).trans hf)
  have hex (j : ℕ) : ∃ s, s ∈ Ioo ((j : ℝ) / m) ((j + 1 : ℝ) / m) ∧ (j < m → ENNReal.ofReal (1 / m) * f s ≤
      (∫⁻ τ in Ioo ((j : ℝ) / m) ((j + 1 : ℝ) / m), f τ) + ENNReal.ofReal (1 / m)) := by
    by_cases hj : j < m
    · obtain ⟨s, hs, h⟩ := exists_tag (hcell j) (hfin j hj)
      have e : (j + 1 : ℝ) / m - j / m = 1 / m := by ring
      rw [e] at h
      exact ⟨s, hs, fun _ => h⟩
    · obtain ⟨s, hs⟩ := exists_between (hcell j)
      exact ⟨s, hs, fun h => absurd h hj⟩
  choose s hs hsf using hex
  have hs1 : s (m - 1) < 1 := by
    have := (hs (m - 1)).2
    have e : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub hm]; simp
    rwa [e, div_self hm0.ne'] at this
  have hs0 (j) : 0 < s j := lt_of_le_of_lt (by positivity) (hs j).1
  have hss (j) : s j < s (j + 1) := by
    refine (hs j).2.trans (lt_of_eq_of_lt ?_ (hs (j + 1)).1)
    push_cast; rfl
  let t : ℕ → ℝ := fun j => if j < m then s j else 1 - (1 - s (m - 1)) / ((j - m : ℕ) + 2 : ℝ)
  have tlt (j) (hj : j < m) : t j = s j := ite_eq_left hj
  have tge (j) (hj : ¬ j < m) : t j = 1 - (1 - s (m - 1)) / ((j - m : ℕ) + 2 : ℝ) := ite_eq_right hj
  have hpos : 0 < 1 - s (m - 1) := sub_pos.2 hs1
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun j => by
    by_cases h1 : j + 1 < m
    · rw [tlt _ h1, tlt _ ((Nat.lt_succ_self j).trans h1)]; exact hss j
    · by_cases h2 : j < m
      · have e : j = m - 1 := by lia
        rw [tlt _ h2, tge _ h1, e, show m - 1 + 1 - m = 0 by lia]
        push_cast; linarith
      · rw [tge _ h2, tge _ h1, show j + 1 - m = (j - m) + 1 by lia]
        push_cast
        have : (1 - s (m - 1)) / (((j - m : ℕ) : ℝ) + 1 + 2) < (1 - s (m - 1)) / (((j - m : ℕ) : ℝ) + 2) :=
          div_lt_div_of_pos_left hpos (by positivity) (by linarith)
        linarith
  refine ⟨t, ⟨hmono, fun j => ?_⟩, fun j hj => by rw [tlt j hj]; exact hs j, ?_⟩
  · refine ⟨lt_of_lt_of_le (by rw [tlt 0 hm]; exact hs0 0) (hmono.monotone (Nat.zero_le j)), ?_⟩
    have h1 : t (j + m) < 1 := by
      rw [tge _ (by lia)]
      have : 0 < (1 - s (m - 1)) / (((j + m - m : ℕ) : ℝ) + 2) := by positivity
      linarith
    exact (hmono.monotone (Nat.le_add_right j m)).trans_lt h1
  · calc _ ≤ ∑ j ∈ Finset.range m, ((∫⁻ τ in Ioo ((j : ℝ) / m) ((j + 1 : ℝ) / m), f τ) + ENNReal.ofReal (1 / m)) :=
          Finset.sum_le_sum fun j hj => by rw [tlt j (Finset.mem_range.1 hj)]; exact hsf j (Finset.mem_range.1 hj)
      _ = (∫⁻ τ in ⋃ j ∈ Finset.range m, Ioo ((j : ℝ) / m) ((j + 1 : ℝ) / m), f τ) + 1 := by
          rw [Finset.sum_add_distrib, lintegral_biUnion_finset]
          · congr 1
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              mul_one_div_cancel hm0.ne', ENNReal.ofReal_one]
          · intro i _ j _ hij
            refine disjoint_left.2 fun x hx hy => hij ?_
            have h1 : (i : ℝ) < j + 1 := (div_lt_div_iff_of_pos_right hm0).1 (hx.1.trans hy.2)
            have h2 : (j : ℝ) < i + 1 := (div_lt_div_iff_of_pos_right hm0).1 (hy.1.trans hx.2)
            have h3 : i < j + 1 := by exact_mod_cast h1
            have h4 : j < i + 1 := by exact_mod_cast h2
            lia
          · exact fun j _ => measurableSet_Ioo
      _ ≤ (∫⁻ τ in Icc (0 : ℝ) 1, f τ) + 1 := by
          gcongr
          exact iUnion₂_subset fun j hj => hsub j (Finset.mem_range.1 hj)
      _ ≤ 2 + 1 := by gcongr
      _ = 3 := by norm_num

theorem lintegral_min_inv_le {A : ℝ} (hA : 1 ≤ A) :
    ∫⁻ τ in Icc (0 : ℝ) 1, ENNReal.ofReal (min A (1 / τ)) ≤ ENNReal.ofReal (1 + Real.log A) := by
  have hA0 : 0 < A := by linarith
  have h1 : 1 / A ≤ 1 := by rw [div_le_one hA0]; exact hA
  have hA' : 0 < 1 / A := by positivity
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 (1 / A) ∪ Ioc (1 / A) 1 := fun x hx => by
    rcases le_or_gt x (1 / A) with h | h
    · exact .inl ⟨hx.1, h⟩
    · exact .inr ⟨h, hx.2⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [ENNReal.ofReal_add zero_le_one (Real.log_nonneg hA)]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∫⁻ _τ in Icc 0 (1 / A), ENNReal.ofReal A := lintegral_mono fun τ => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hA0.le, mul_one_div_cancel hA0.ne']
  · have hii : IntervalIntegrable (fun τ : ℝ => 1 / τ) volume (1 / A) 1 :=
      intervalIntegral.intervalIntegrable_one_div (fun x hx => by
        rw [uIcc_of_le h1] at hx; exact (hA'.trans_le hx.1).ne') continuousOn_id
    have h2 : ∫⁻ τ in Ioc (1 / A) 1, ENNReal.ofReal (1 / τ) = ENNReal.ofReal (Real.log A) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 hii)
        ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun τ hτ => by
          have : 0 < τ := hA'.trans hτ.1
          positivity)), ← intervalIntegral.integral_of_le h1, integral_one_div_of_pos hA' one_pos]
      congr 2; field_simp
    rw [← h2]
    exact lintegral_mono fun τ => ENNReal.ofReal_le_ofReal (min_le_right _ _)

theorem IsBridgePotential.continuous_apply {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : Continuous (D τ) := by
  have h : ContinuousOn (fun x : ℝ => (τ, x)) univ := by fun_prop
  have := hD.continuousOn.comp h fun x _ => ⟨hτ, mem_univ _⟩
  exact continuousOn_univ.1 this

theorem IsBridgePotential.isMeshPotential {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {t : ℕ → ℝ}
    (ht : IsMesh t) : IsMeshPotential C t fun j => D (t j) where
  continuous j := hD.continuous_apply ⟨(ht.mem j).1.le, (ht.mem j).2.le⟩
  le j := hD.le _ ⟨(ht.mem j).1.le, (ht.mem j).2.le⟩
  ge_sq j := hD.ge_sq _ ⟨(ht.mem j).1.le, (ht.mem j).2.le⟩
  ge_inv j := hD.ge_inv _ ⟨(ht.mem j).1, (ht.mem j).2.le⟩

/-- **the mesh times**: one choice serves both sums -/
theorem exists_good_mesh {C : ℝ} (hC : 0 < C) {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {A R : ℝ} (hA : 1 ≤ A) (hR : 1 ≤ R)
    {m : ℕ} (hm : 0 < m) : ∃ t : ℕ → ℝ, IsMesh t ∧ InCells m t ∧
      ∑ j ∈ Finset.range m, (1 / m : ℝ) * min A (1 / t j) ≤ 3 * (1 + Real.log A) ∧
      ∃ V : ℕ → ℝ, (∀ j, 0 ≤ V j) ∧ (∀ j < m, eVariationOn (D (t j)) (Icc (-R) R) ≤ ENNReal.ofReal (V j)) ∧
        ∑ j ∈ Finset.range m, (1 / m : ℝ) * V j ≤ 3 * (C * R) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : 0 < 1 + Real.log A := by linarith [Real.log_nonneg hA]
  have hCR : 0 < C * R := by positivity
  set a := ENNReal.ofReal (C * R) with ha
  set l := ENNReal.ofReal (1 + Real.log A) with hld
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 hCR).ne'
  have hl0 : l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlt : l ≠ ⊤ := ENNReal.ofReal_ne_top
  let W : ℝ → ℝ≥0∞ := fun τ => eVariationOn (D τ) (Icc (-R) R)
  let f : ℝ → ℝ≥0∞ := fun τ => a⁻¹ * W τ + l⁻¹ * ENNReal.ofReal (min A (1 / τ))
  have hf : ∫⁻ τ in Icc (0 : ℝ) 1, f τ ≤ 2 := by
    have hmeas : Measurable fun τ : ℝ => l⁻¹ * ENNReal.ofReal (min A (1 / τ)) := by fun_prop
    rw [lintegral_add_right _ hmeas, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 ha0),
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hl0)]
    calc _ ≤ a⁻¹ * a + l⁻¹ * l := by
          gcongr
          · exact hD.variation R hR
          · exact lintegral_min_inv_le hA
      _ = 2 := by rw [ENNReal.inv_mul_cancel ha0 hat, ENNReal.inv_mul_cancel hl0 hlt]; norm_num
  obtain ⟨t, ht, hc, hs⟩ := exists_mesh hm hf
  set e := ENNReal.ofReal (1 / (m : ℝ)) with he
  have hsplit : ∑ j ∈ Finset.range m, e * f (t j) =
      a⁻¹ * ∑ j ∈ Finset.range m, e * W (t j) + l⁻¹ * ∑ j ∈ Finset.range m, e * ENNReal.ofReal (min A (1 / t j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [f]; ring
  rw [hsplit] at hs
  have hs1 : ∑ j ∈ Finset.range m, e * W (t j) ≤ 3 * a := by
    have := le_self_add.trans hs
    rw [mul_comm, ← div_eq_mul_inv] at this
    exact (ENNReal.div_le_iff ha0 hat).1 this
  have hs2 : ∑ j ∈ Finset.range m, e * ENNReal.ofReal (min A (1 / t j)) ≤ 3 * l := by
    have := le_add_self.trans hs
    rw [mul_comm, ← div_eq_mul_inv] at this
    exact (ENNReal.div_le_iff hl0 hlt).1 this
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hWt (j : ℕ) (hj : j < m) : W (t j) ≠ ⊤ := fun h => by
    have h1 : e * W (t j) ≤ 3 * a :=
      (Finset.single_le_sum (f := fun j => e * W (t j)) (fun _ _ => zero_le) (Finset.mem_range.2 hj)).trans hs1
    rw [h, ENNReal.mul_top he0] at h1
    exact absurd h1 (not_le.2 (ENNReal.mul_lt_top (by finiteness) hat.lt_top))
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  refine ⟨t, ht, hc, ?_, fun j => (W (t j)).toReal, fun j => ENNReal.toReal_nonneg,
    fun j hj => (ENNReal.ofReal_toReal (hWt j hj)).ge, ?_⟩
  · have hnn (j : ℕ) : 0 ≤ min A (1 / t j) := le_min (by linarith) (by have := (ht.mem j).1; positivity)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (by positivity) (hnn j), ← h3]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) hs2
    rw [ENNReal.ofReal_mul (by positivity)]
  · rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg, ← h3]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j hj => ?_) hs1
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hWt j (Finset.mem_range.1 hj))]

end SGF
