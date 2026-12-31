module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Defs.Flow
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Flow.MeanDivergence
import SinkhornGradientFlow.Flow.Oscillation

/-! # The maximum `m_φ(p)` and the choice of an index

Manuscript, Section 7.2, lines 8863–8870 (the maximum), 9177–9196 (the retained indices and the average over them). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff}

theorem IsTest.abs_gap_sub_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {φ : V → ℝ} (h : IsTest φ) (q q' p : PTwo V) :
    |gap φ q p - gap φ q' p| ≤ dist q q' := by
  obtain ⟨a, b, hab, -, hb⟩ := h
  have hb1 : b ≤ 1 := le_trans (by simp) hab
  have := abs_integral_sub_le_dist (hb.weaken hb1) q q'
  rwa [gap, gap, sub_sub_sub_cancel_right]

theorem IsTest.continuous_gap {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {φ : V → ℝ} (h : IsTest φ) (p : PTwo V) : Continuous fun q => gap φ q p :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun q q' => by
    rw [NNReal.coe_one, one_mul]; exact h.abs_gap_sub_le q q' p).continuous

/-- **l. 8863–8870 and 8925–8926**: the maximum that defines `m_φ(p)` exists and is nonnegative -/
theorem test_max {p : PTwo (E d)} {U : E d → ℝ} (h : IsMatchedTarget ε p U) {φ : E d → ℝ} (hφ : IsTest φ) :
    p ∈ stationaryAbove ε p ∧ IsCompact (stationaryAbove ε p) ∧
      ∃ μ : ℝ, IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ ∧ 0 ≤ μ := by
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  obtain ⟨hp, -, hs⟩ := H p U h
  have hG := hasGaussianMoment_of_mem_gaussianSet ha hp
  have h1 : p ∈ stationaryAbove ε p := by
    refine ⟨(isStationary_iff ε hG).2 (ae_of_all _ fun x => ?_), le_rfl⟩
    rw [velocity, sub_self]
  have h2 : IsCompact (stationaryAbove ε p) := isCompact_stationaryAbove hG ha hs
  obtain ⟨μ, hμ⟩ := (h2.image (hφ.continuous_gap p)).exists_isGreatest ⟨_, p, h1, rfl⟩
  refine ⟨h1, h2, μ, hμ, ?_⟩
  have := hμ.2 ⟨p, h1, rfl⟩
  simpa only [gap, sub_self] using this

/-- **l. 9177–9188**: the speed is small at most indices -/
theorem most_indices {v : ℕ → ℝ} (hv : ∀ j, 0 ≤ v j) {n : ℕ} (hn : 1 ≤ n) (K : ℕ) {τ a : ℝ} (hτ : 0 < τ)
    (ha : a = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, v j) :
    1 - (((Finset.Ico K n).filter fun j => v j ≤ √a + τ).card : ℝ) / n ≤ K / n + a / (√a + τ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √a + τ := by positivity
  set I := (Finset.Ico K n).filter fun j => v j ≤ √a + τ with hI
  set B := (Finset.range n).filter fun j => ¬ v j ≤ √a + τ with hB
  have h1 : Finset.range n ⊆ Finset.range K ∪ (I ∪ B) := by
    intro j hj
    simp only [Finset.mem_union, Finset.mem_range, hI, hB, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
    by_cases h1 : j < K
    · exact Or.inl h1
    · by_cases h2 : v j ≤ √a + τ
      · exact Or.inr (Or.inl ⟨⟨by omega, hj⟩, h2⟩)
      · exact Or.inr (Or.inr ⟨hj, h2⟩)
  have h2 : (n : ℝ) ≤ K + (I.card + B.card) := by
    have := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [Finset.card_range, Finset.card_range] at this
    exact_mod_cast this
  have h3 : (B.card : ℝ) * (√a + τ) ≤ n * a := by
    have e : n * a = ∑ j ∈ Finset.range n, v j := by rw [ha]; field_simp
    rw [e, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hv j)
    exact (not_le.1 (Finset.mem_filter.1 hj).2).le
  have h4 : (B.card : ℝ) / n ≤ a / (√a + τ) := by
    rw [div_le_div_iff₀ hn0 hs]; linarith
  have h5 : 1 ≤ (K : ℝ) / n + ((I.card : ℝ) / n + (B.card : ℝ) / n) := by
    rw [← add_div, ← add_div, le_div_iff₀ hn0]; linarith
  linarith

/-- **l. 9189–9196**: the average over the retained indices -/
theorem retained_average {g : ℕ → ℝ} {C : ℝ} (hg : ∀ j, |g j| ≤ C) {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.range n) (h0 : I.Nonempty) :
    (∃ j ∈ I, (∀ i ∈ I, g j ≤ g i) ∧ g j ≤ (I.card : ℝ)⁻¹ * ∑ i ∈ I, g i) ∧
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, g i ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g i + 2 * C * (1 - (I.card : ℝ) / n) := by
  have hm : (0 : ℝ) < I.card := by exact_mod_cast h0.card_pos
  have hmn : (I.card : ℝ) ≤ n := by
    have := Finset.card_le_card hI; rw [Finset.card_range] at this; exact_mod_cast this
  have hn : (0 : ℝ) < n := hm.trans_le hmn
  constructor
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image I g h0
    refine ⟨j, hj, hmin, ?_⟩
    rw [inv_mul_eq_div, le_div_iff₀ hm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hmin
  · set A := ∑ i ∈ I, g i with hA
    have h1 : A ≤ I.card * C := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun i _ => (abs_le.1 (hg i)).2
    have h2 : ∑ i ∈ Finset.range n, g i = ∑ i ∈ Finset.range n \ I, g i + A := (Finset.sum_sdiff hI).symm
    have h3 : -((n - I.card) * C) ≤ ∑ i ∈ Finset.range n \ I, g i := by
      have hc : ((Finset.range n \ I).card : ℝ) = n - I.card := by
        rw [Finset.card_sdiff_of_subset hI, Finset.card_range, Nat.cast_sub (by exact_mod_cast hmn)]
      rw [← hc, ← mul_neg, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ => (abs_le.1 (hg i)).1
    have h4 : (I.card : ℝ)⁻¹ * A - (n : ℝ)⁻¹ * A ≤ C * (1 - (I.card : ℝ) / n) := by
      have e : (I.card : ℝ)⁻¹ * A - (n : ℝ)⁻¹ * A = (n - I.card) / (I.card * n) * A := by field_simp
      have e2 : C * (1 - (I.card : ℝ) / n) = (n - I.card) / (I.card * n) * (I.card * C) := by field_simp
      rw [e, e2]
      have : 0 ≤ (n - I.card : ℝ) / (I.card * n) := div_nonneg (by linarith) (by positivity)
      gcongr
    have h5 : (n : ℝ)⁻¹ * (-((n - I.card) * C)) ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n \ I, g i := by gcongr
    have e3 : (n : ℝ)⁻¹ * (-((n - I.card) * C)) = -(C * (1 - (I.card : ℝ) / n)) := by field_simp
    rw [h2, mul_add]
    linarith

/-- the two estimates together: if `K/n` and the two averages are small then some index `K ≤ j < n` has both quantities small -/
theorem exists_index_lt {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) : ∃ κ > 0, ∀ (v g : ℕ → ℝ), (∀ j, 0 ≤ v j) → (∀ j, |g j| ≤ C) →
    ∀ (n K : ℕ), 1 ≤ n → (K : ℝ) / n ≤ κ → (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, v j ≤ κ → (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, g j ≤ κ →
      ∃ j, K ≤ j ∧ v j < τ ∧ g j < τ := by
  set A := 1 + 4 / τ with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min (τ ^ 2 / 16) (min (1 / (2 * A)) (τ / (2 * (1 + 2 * C * A)))), by positivity, fun v g hv hg n K hn hK hav hag => ?_⟩
  set κ := min (τ ^ 2 / 16) (min (1 / (2 * A)) (τ / (2 * (1 + 2 * C * A)))) with hκ
  have k1 : κ ≤ τ ^ 2 / 16 := min_le_left _ _
  have k2 : κ * A ≤ 1 / 2 := by
    have : κ ≤ 1 / (2 * A) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have k3 : κ * (1 + 2 * C * A) ≤ τ / 2 := by
    have : κ ≤ τ / (2 * (1 + 2 * C * A)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set a := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, v j with ha
  have ha0 : 0 ≤ a := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hv j)
  have hsq : √a ≤ τ / 4 := by
    rw [Real.sqrt_le_left (by positivity)]; exact (hav.trans k1).trans_eq (by ring)
  have m := most_indices hv hn K (τ := τ / 4) (by positivity) ha
  set I := (Finset.Ico K n).filter fun j => v j ≤ √a + τ / 4 with hI
  have m1 : a / (√a + τ / 4) ≤ κ * (4 / τ) := by
    calc a / (√a + τ / 4) ≤ κ / (τ / 4) := by
          gcongr; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
      _ = _ := by field_simp
  have m2 : 1 - (I.card : ℝ) / n ≤ κ * A := by rw [hA]; linarith
  have hne : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at m2
    simp at m2
    linarith
  have hsub : I ⊆ Finset.range n := fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).2
  obtain ⟨⟨j, hj, -, h1⟩, h2⟩ := retained_average hg hsub hne
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
  refine ⟨j, (Finset.mem_Ico.1 hj1).1, by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left m2 (by positivity : 0 ≤ 2 * C)
  linarith

end SGF
