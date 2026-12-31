module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Iteration.LogDet
import SinkhornGradientFlow.Iteration.DefectSum
import SinkhornGradientFlow.Iteration.DefectForm
import SinkhornGradientFlow.Iteration.LocalBounds
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.Speed
import SinkhornGradientFlow.Iteration.DivProduct

/-! # The average of the defect

Manuscript, Section 7.2, lines 9404–9430: (ng:avg) from (ng:sum), (ng:det), (ng:localV) and (ng:localDV), the passage from the
average to the last iterate, and the sharp constant in the product case, (ng:sharp). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff}

/-- l. 9406–9418: a bound of the divergence as in (ng:det) at the index `n` gives (ng:avg) at `n`; the constants do not depend on
`δ` -/
theorem defect_average_of_divergence (d : ℕ) [NeZero d] (ε : Coeff) {A : ℝ} (hA : 0 < A) : ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ) (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ),
      γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsEigenbasis p e β → (∀ i, IsCorrelation ε (β i) (ρ i)) →
      ∀ h δ : ℝ, 0 < h → 0 < δ → δ ^ 2 ≤ θ → h ≤ δ ^ 2 → ∀ (c : ℝ) (n : ℕ), 1 ≤ n →
      h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤
        A + A * n * h * Real.exp (-c / h) + h ^ 2 * ∑ j ∈ Finset.range n, ∫ x in Metric.closedBall 0 (δ / √h),
          hsSq (fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x) ∂(iterate ε p (fun _ => h) γ j).meas →
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (defect ε (iterate ε p (fun _ => h) γ j) p e ρ (relativeScore e β U) +
          sinkhornDiv ε (iterate ε p (fun _ => h) γ j) p) ≤
        C * (∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas + 1 / (n * h) + Real.exp (-c / h)) := by
  have hε := ε.2
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  obtain ⟨C₁, h1, H1⟩ := defect_sum d ε
  obtain ⟨K, hK, HK⟩ := exists_local_bound d ε ha M
  set L := 2 * ε.1 * K + C₁ * K with hL
  have hL0 : 0 < L := by positivity
  set C₃ := 2 * (ε.1 ^ 2 / 4 + 1 / 2 + C₁ + ε.1 * A) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨(1 + 2 / ε.1) * C₃ + ε.1 ^ 2 / 4, min 1 (1 / (2 * L)), by positivity, by positivity, min_le_left _ _,
    fun γ p U e β ρ hγ hU he hρ h δ h0 hδ hδθ hhδ c n hn hdiv => ?_⟩
  have hδ1 : δ ^ 2 ≤ 1 := hδθ.trans (min_le_left _ _)
  have hδL : L * δ ^ 2 ≤ 1 / 2 := by
    have := hδθ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hh1 := hhδ.trans hδ1
  obtain ⟨hp, hQ, -⟩ := H p U hU
  have hQ := hQ γ hγ (fun _ => h) fun _ => ⟨h0.le, hh1⟩
  have m1 := H1 γ p U e β ρ hγ hU he hρ h h0.le hh1 n
  set Q := iterate ε p (fun _ => h) γ with hQd
  set J := ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas with hJ
  set X := ∑ j ∈ Finset.range n, defect ε (Q j) p e ρ (relativeScore e β U) with hX
  set Ex := Real.exp (-c / h) with hEx
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hE0 : 0 < Ex := Real.exp_pos _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 (j : ℕ) : 0 ≤ defect ε (Q j) p e ρ (relativeScore e β U) := defect_nonneg ε (Q j) p fun i => (hρ i).1.le
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun j _ => hD0 j
  have hs : √h ^ 2 = h := Real.sq_sqrt h0.le
  have hR : 1 ≤ δ / √h := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 h0), one_mul, Real.sqrt_le_left hδ.le]; exact hhδ
  have eX : ∑ j ∈ Finset.range n, (defect ε (Q j) p e ρ (relativeScore e β U) + J) = X + n * J := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have m2 : ∑ j ∈ Finset.range n, ∫ x, ‖velocity ε (Q j) p x‖ ^ 2 ∂(Q j).meas ≤ K * (X + n * J) := by
    rw [← eX, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (HK _ (hQ j) p hp U hU e β ρ he hρ).1
  have m3 : ∑ j ∈ Finset.range n, ∫ x in Metric.closedBall 0 (δ / √h), hsSq (fderiv ℝ (velocity ε (Q j) p) x) ∂(Q j).meas ≤
      K * (1 + δ ^ 2 / h) * (X + n * J) := by
    rw [← eX, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (HK _ (hQ j) p hp U hU e β ρ he hρ).2 _ hR
    rwa [div_pow, hs] at this
  have hXJ : 0 ≤ X + n * J := by positivity
  have m4 : h ^ 2 * (K * (1 + δ ^ 2 / h) * (X + n * J)) ≤ 2 * K * δ ^ 2 * (h * (X + n * J)) := by
    have e1 : h ^ 2 * (K * (1 + δ ^ 2 / h) * (X + n * J)) = (h + δ ^ 2) * (K * (h * (X + n * J))) := by field_simp
    have h2 : 0 ≤ K * (h * (X + n * J)) := by positivity
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right hhδ h2]
  have m5 : C₁ * h ^ 2 * (K * (X + n * J)) ≤ C₁ * K * δ ^ 2 * (h * (X + n * J)) := by
    have h2 : 0 ≤ C₁ * K * (h * (X + n * J)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hhδ h2]
  have m6 := mul_le_mul_of_nonneg_left (hdiv.trans (add_le_add_right ((mul_le_mul_of_nonneg_left m3 (sq_nonneg h)).trans m4) _))
    hε.le
  have m7 := (mul_le_mul_of_nonneg_left m2 (by positivity : (0 : ℝ) ≤ C₁ * h ^ 2)).trans m5
  have m8 : L * δ ^ 2 * (h * (X + n * J)) ≤ 1 / 2 * (h * (X + n * J)) := mul_le_mul_of_nonneg_right hδL (by positivity)
  have m9 : h * X ≤ C₃ * (n * h * J + 1 + n * h * Ex) := by
    have a1 : 0 ≤ (C₁ + ε.1 * A) * (n * h * J) := by positivity
    have a2 : 0 ≤ (ε.1 ^ 2 / 4 + 1 / 2) * (1 + n * h * Ex) := by positivity
    have a3 : 0 ≤ C₁ * (n * h * Ex) := by positivity
    rw [hC₃]
    rw [hL] at m8
    linarith
  have m10 : (n : ℝ)⁻¹ * X ≤ C₃ * (J + 1 / (n * h) + Ex) := by
    have : C₃ * (J + 1 / (n * h) + Ex) = (n * h : ℝ)⁻¹ * (C₃ * (n * h * J + 1 + n * h * Ex)) := by field_simp
    rw [this]
    calc (n : ℝ)⁻¹ * X = (n * h : ℝ)⁻¹ * (h * X) := by field_simp
      _ ≤ _ := by gcongr
  have m11 : ∑ j ∈ Finset.range n, sinkhornDiv ε (Q j) p ≤ 2 / ε.1 * X + n * (ε.1 ^ 2 / 4 * J) := by
    calc _ ≤ ∑ j ∈ Finset.range n, (2 / ε.1 * defect ε (Q j) p e ρ (relativeScore e β U) + ε.1 ^ 2 / 4 * J) :=
          Finset.sum_le_sum fun j _ => (defect_eigen hU he hρ (Q j)).2
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  calc _ ≤ (n : ℝ)⁻¹ * (X + (2 / ε.1 * X + n * (ε.1 ^ 2 / 4 * J))) := by gcongr
    _ = (1 + 2 / ε.1) * ((n : ℝ)⁻¹ * X) + ε.1 ^ 2 / 4 * J := by field_simp; ring
    _ ≤ (1 + 2 / ε.1) * (C₃ * (J + 1 / (n * h) + Ex)) + ε.1 ^ 2 / 4 * (J + 1 / (n * h) + Ex) := by
        have : J ≤ J + 1 / (n * h) + Ex := by have : 0 ≤ 1 / (n * h) := by positivity
                                              linarith
        gcongr
    _ = _ := by ring

/-- l. 9421–9430: from the average to the last iterate -/
theorem last_le_of_average {S : ℕ → ℝ} {C C₁ b c₀ c₁ h J : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (h0 : 0 < h) (h1 : h ≤ 1)
    (hb0 : b ≤ c₀) (hb1 : 2 * b ≤ c₁) (hS : ∀ j, S (j + 1) - S j ≤ C₁ * h ^ 2 * Real.exp (-c₁ / h)) {n : ℕ} (hn : 1 ≤ n)
    (hnb : (n : ℝ) ≤ Real.exp (b / h))
    (hav : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, S j ≤ C * (J + 1 / (n * h) + Real.exp (-c₀ / h))) (hJ : 0 ≤ J) :
    S n ≤ (2 * C + C₁) * (J + 1 / (n * h)) := by
  set Ex := C₁ * h ^ 2 * Real.exp (-c₁ / h) with hE
  have hE0 : 0 ≤ Ex := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have k1 (m : ℕ) : ∀ i, S (m + i) ≤ S m + i * Ex := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => have := hS (m + i); push_cast; rw [← add_assoc]; linarith
  have k2 : S n ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, S j + n * Ex := by
    have k3 : ∑ _j ∈ Finset.range n, S n ≤ ∑ j ∈ Finset.range n, (S j + n * Ex) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := (Finset.mem_range.1 hj).le
      have := k1 j (n - j)
      rw [Nat.add_sub_cancel' hj', Nat.cast_sub hj'] at this
      have h3 : 0 ≤ (j : ℝ) * Ex := by positivity
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at k3
    calc S n = (n : ℝ)⁻¹ * (n * S n) := by field_simp
      _ ≤ (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, S j + n * (n * Ex)) := by gcongr
      _ = _ := by field_simp
  have k4 : Real.exp (-c₀ / h) ≤ 1 / (n * h) := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-c₀ / h) * (n * h) ≤ Real.exp (-c₀ / h) * (Real.exp (b / h) * 1) := by gcongr
      _ = Real.exp ((b - c₀) / h) := by rw [mul_one, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le)
  have k5 : n * Ex ≤ C₁ * (1 / (n * h)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), hE]
    calc n * (C₁ * h ^ 2 * Real.exp (-c₁ / h)) * (n * h) = C₁ * (h ^ 3 * ((n : ℝ) * n * Real.exp (-c₁ / h))) := by ring
      _ ≤ C₁ * (1 * (Real.exp (b / h) * Real.exp (b / h) * Real.exp (-c₁ / h))) := by
          gcongr; exact pow_le_one₀ h0.le h1
      _ = C₁ * Real.exp ((2 * b - c₁) / h) := by rw [one_mul, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ C₁ * 1 := by
          gcongr; exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le)
      _ = C₁ := mul_one _
  have k6 : 0 ≤ (C + C₁) * J := by positivity
  have k7 := mul_le_mul_of_nonneg_left k4 hC
  linarith

/-- l. 9402–9405: in the product case, the average of the defect with the constant `ε²/4` -/
theorem defect_average_sharp (d : ℕ) [NeZero d] (ε : Coeff) : ∃ C h₁ : ℝ, 0 < C ∧ 0 < h₁ ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ) (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ),
      γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsEigenbasis p e β → (∀ i, IsCorrelation ε (β i) (ρ i)) →
      IsProductOfLineOrRadial p → ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, defect ε (iterate ε p (fun _ => h) γ j) p e ρ (relativeScore e β U) ≤
        ε.1 ^ 2 / 4 * ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas + C * (1 / (n * h)) + C * h := by
  have hε := ε.2
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  obtain ⟨C₁, h1, H1⟩ := defect_sum d ε
  obtain ⟨a', A, η, ha', hA, hη, hη1, HA⟩ := divergence_average_product d ε
  obtain ⟨K, hK, HK⟩ := velocity_growth (E d) ε ha M
  obtain ⟨C₂, h2, H2⟩ := exists_second_moment_bound (E d) ha M
  set c := a' * √η ^ 2 / (8 * d) with hc
  have hc0 : 0 < c := by positivity
  have hsη : √η ^ 2 = η := Real.sq_sqrt hη.le
  refine ⟨C₁ + ε.1 * A + ε.1 * A * (1 + 1 / c) + C₁ * (2 * K ^ 2 * (1 + C₂)), min η (η / d), by positivity, by positivity,
    fun γ p U e β ρ hγ hU he hρ hprod h h0 hh n hn => ?_⟩
  have hhη := hh.trans (min_le_left _ _)
  have hh1 := hhη.trans hη1
  have hdh : d * h ≤ √η ^ 2 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ hd] at this
    rw [hsη]; linarith
  obtain ⟨hp, hQ, -⟩ := H p U hU
  have hQ := hQ γ hγ (fun _ => h) fun _ => ⟨h0.le, hh1⟩
  have m1 := H1 γ p U e β ρ hγ hU he hρ h h0.le hh1 n
  have m2 := (HA γ p U hγ hU hprod h (√η) h0 hhη (Real.sqrt_pos.2 hη) hsη.le hdh n).2 hn
  rw [← hc] at m2
  set Q := iterate ε p (fun _ => h) γ with hQd
  set J := ∫ y, ‖relativeScore e β U y‖ ^ 2 ∂p.meas with hJ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m3 (j : ℕ) : ∫ x, ‖velocity ε (Q j) p x‖ ^ 2 ∂(Q j).meas ≤ 2 * K ^ 2 * (1 + C₂) := by
    have i1 := (Q j).memLp_id.integrable_norm_pow two_ne_zero
    simp only [id] at i1
    calc _ ≤ ∫ x, (2 * K ^ 2 * 1 + 2 * K ^ 2 * ‖x‖ ^ 2) ∂(Q j).meas := by
          refine integral_mono ((memLp_velocity ε (Q j) p).integrable_norm_pow two_ne_zero)
            ((integrable_const _).add (i1.const_mul _)) fun x => ?_
          have k := (HK _ (hQ j) p hp x).1
          have : ‖velocity ε (Q j) p x‖ ^ 2 ≤ (K * (1 + ‖x‖)) ^ 2 := by gcongr
          simp only
          nlinarith [sq_nonneg (1 - ‖x‖), sq_nonneg K, mul_nonneg (sq_nonneg K) (sq_nonneg (1 - ‖x‖))]
      _ = 2 * K ^ 2 * (1 + ∫ x, ‖x‖ ^ 2 ∂(Q j).meas) := by
          have k2 : Integrable (fun x : E d => 2 * K ^ 2 * ‖x‖ ^ 2) (Q j).meas := i1.const_mul _
          have k3 : ∫ x : E d, 2 * K ^ 2 * ‖x‖ ^ 2 ∂(Q j).meas = 2 * K ^ 2 * ∫ x : E d, ‖x‖ ^ 2 ∂(Q j).meas := integral_const_mul _ _
          rw [integral_add (integrable_const _) k2, k3, integral_const, probReal_univ]
          simp only [smul_eq_mul]; ring
      _ ≤ _ := by gcongr; exact H2 _ (hQ j)
  have m4 : ∑ j ∈ Finset.range n, ∫ x, ‖velocity ε (Q j) p x‖ ^ 2 ∂(Q j).meas ≤ n * (2 * K ^ 2 * (1 + C₂)) := by
    refine (Finset.sum_le_sum fun j _ => m3 j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have m5 : Real.exp (-c / h) ≤ 1 / c * h := by
    have k1 := Real.add_one_le_exp (c / h)
    have k2 : c / h ≤ Real.exp (c / h) := by linarith
    rw [neg_div, Real.exp_neg, one_div_mul_eq_div]
    calc (Real.exp (c / h))⁻¹ ≤ (c / h)⁻¹ := inv_anti₀ (by positivity) k2
      _ = h / c := inv_div _ _
  set X := ∑ j ∈ Finset.range n, defect ε (Q j) p e ρ (relativeScore e β U) with hX
  set Y := ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (Q j) p) x ∂(Q j).meas with hY
  have m6 : h * X ≤ n * h * (ε.1 ^ 2 / 4 * J) + C₁ + ε.1 * (h * Y) + C₁ * h ^ 2 * (n * (2 * K ^ 2 * (1 + C₂))) :=
    m1.trans (by gcongr)
  have m7 : (n : ℝ)⁻¹ * X ≤ ε.1 ^ 2 / 4 * J + C₁ * (1 / (n * h)) + ε.1 * ((n : ℝ)⁻¹ * Y) + C₁ * h * (2 * K ^ 2 * (1 + C₂)) := by
    calc (n : ℝ)⁻¹ * X = (n * h : ℝ)⁻¹ * (h * X) := by field_simp
      _ ≤ (n * h : ℝ)⁻¹ * (n * h * (ε.1 ^ 2 / 4 * J) + C₁ + ε.1 * (h * Y) + C₁ * h ^ 2 * (n * (2 * K ^ 2 * (1 + C₂)))) := by gcongr
      _ = _ := by field_simp
  have m8 : ε.1 * ((n : ℝ)⁻¹ * Y) ≤ ε.1 * (A * (1 / (n * h) + h + 1 / c * h)) := by
    exact mul_le_mul_of_nonneg_left (m2.trans (mul_le_mul_of_nonneg_left (by linarith) hA.le)) hε.le
  have hnh : 0 < 1 / (n * h) := by positivity
  have r1 : 0 ≤ (ε.1 * A * (1 + 1 / c) + C₁ * (2 * K ^ 2 * (1 + C₂))) * (1 / (n * h)) := by positivity
  have r2 : 0 ≤ (C₁ + ε.1 * A) * h := by positivity
  linarith

/-- the iterated upper limit in (ng:sharp) -/
theorem limsup_limsup_le {F : ℝ → ℕ → ℝ} {J C h₁ : ℝ} (h1 : 0 < h₁)
    (hF : ∀ h, 0 < h → h ≤ h₁ → ∀ n : ℕ, 1 ≤ n → F h n ≤ J + C * (1 / (n * h)) + C * h) :
    limsup (fun h : ℝ => limsup (fun n : ℕ => ((F h n : ℝ) : EReal)) atTop) (𝓝[>] 0) ≤ ((J : ℝ) : EReal) := by
  have k1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), limsup (fun n : ℕ => ((F h n : ℝ) : EReal)) atTop ≤ ((J + C * h : ℝ) : EReal) := by
    filter_upwards [Ioc_mem_nhdsGT h1] with h hh
    have t1 : Tendsto (fun n : ℕ => J + C * (1 / ((n : ℝ) * h)) + C * h) atTop (𝓝 (J + C * 0 + C * h)) := by
      refine ((tendsto_const_nhds.add (Tendsto.const_mul C ?_)).add tendsto_const_nhds)
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hh.1)
    have t2 := ((continuous_coe_real_ereal.tendsto _).comp t1).limsup_eq
    rw [mul_zero, add_zero] at t2
    rw [← t2]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact EReal.coe_le_coe_iff.2 (hF h hh.1 hh.2 n hn)
  have t3 : Tendsto (fun h : ℝ => J + C * h) (𝓝[>] 0) (𝓝 (J + C * 0)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
  have t4 := ((continuous_coe_real_ereal.tendsto _).comp t3).limsup_eq
  rw [mul_zero, add_zero] at t4
  rw [← t4]
  exact limsup_le_limsup k1

end SGF
