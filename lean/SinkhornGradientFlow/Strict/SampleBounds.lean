module
public import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Empirical.SelfSystem

/-! # Uniform laws of large numbers from fourth moments

For independent samples, the averages of a function with a bounded fourth moment stay close to the mean for all sample
sizes from `N₀` on, except on an event of probability `C/N₀`; manuscript l. 5922–5936. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

section real
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {M : ℝ}

theorem integrable_pow_of_memLp_four {Y : Ω → ℝ} (hY : MemLp Y 4 P) {k : ℕ} (hk : k ≤ 4) : Integrable (fun w => Y w ^ k) P := by
  have h1 : MemLp Y k P := hY.mono_exponent (by exact_mod_cast hk)
  have h2 := h1.integrable_norm_pow'
  exact (integrable_norm_iff (h1.aestronglyMeasurable.pow k)).1 (by simpa [norm_pow] using h2)

/-- fourth moment of a sum of independent centered variables -/
theorem integral_sum_pow_four_le (hi : iIndepFun X P) (h4 : ∀ i, MemLp (X i) 4 P)
    (h0 : ∀ i, ∫ w, X i w ∂P = 0) (hM : ∀ i, ∫ w, X i w ^ 4 ∂P ≤ M) (n : ℕ) :
    ∫ w, (∑ i ∈ Finset.range n, X i w) ^ 2 ∂P ≤ n * √M ∧ ∫ w, (∑ i ∈ Finset.range n, X i w) ^ 4 ∂P ≤ 3 * n ^ 2 * M := by
  have hM0 : 0 ≤ M := (integral_nonneg fun w => by positivity).trans (hM 0)
  have h2 : ∀ i, ∫ w, X i w ^ 2 ∂P ≤ √M := fun i => by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (hM i))
    have h5 := (integrable_pow_of_memLp_four (h4 i) (by norm_num : 2 ≤ 4))
    have h6 := (integrable_pow_of_memLp_four (h4 i) le_rfl)
    have h7 := ConvexOn.map_integral_le (μ := P) (f := fun w => X i w ^ 2) (g := fun t : ℝ => t ^ 2) (s := univ)
      (Even.convexOn_pow (by norm_num)) (by fun_prop) isClosed_univ (ae_of_all _ fun _ => mem_univ _) h5
      (by simpa [Function.comp_def, ← pow_mul] using h6)
    simpa [← pow_mul] using h7
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih2, ih4⟩ := ih
    set S : Ω → ℝ := fun w => ∑ i ∈ Finset.range n, X i w with hS
    have hS4 : MemLp S 4 P := memLp_finsetSum _ fun i _ => h4 i
    have hind : IndepFun S (X n) P := by
      have := hi.indepFun_finsetSum_of_notMem₀ (fun i => (h4 i).aestronglyMeasurable.aemeasurable) (s := Finset.range n) (i := n) (by simp)
      convert this using 1
      funext w; simp [hS]
    have key : ∀ j k : ℕ, j ≤ 4 → k ≤ 4 → Integrable (fun w => S w ^ j * X n w ^ k) P ∧
        ∫ w, S w ^ j * X n w ^ k ∂P = (∫ w, S w ^ j ∂P) * ∫ w, X n w ^ k ∂P := fun j k hj hk => by
      have h8 : IndepFun (fun w => S w ^ j) (fun w => X n w ^ k) P :=
        hind.comp (φ := fun t : ℝ => t ^ j) (ψ := fun t : ℝ => t ^ k) (by fun_prop) (by fun_prop)
      exact ⟨h8.integrable_mul (integrable_pow_of_memLp_four hS4 hj) (integrable_pow_of_memLp_four (h4 n) hk),
        h8.integral_mul_eq_mul_integral (integrable_pow_of_memLp_four hS4 hj).1 (integrable_pow_of_memLp_four (h4 n) hk).1⟩
    have e1 : ∫ w, X n w ^ 1 ∂P = 0 := by simpa using h0 n
    have es : ∀ w, ∑ i ∈ Finset.range (n + 1), X i w = S w + X n w := fun w => Finset.sum_range_succ _ _
    simp only [es]
    have hs2 : 0 ≤ ∫ w, S w ^ 2 ∂P := integral_nonneg fun w => by positivity
    have hx2 : 0 ≤ ∫ w, X n w ^ 2 ∂P := integral_nonneg fun w => by positivity
    constructor
    · have e : ∀ w, (S w + X n w) ^ 2 = S w ^ 2 + 2 * (S w ^ 1 * X n w ^ 1) + X n w ^ 2 := fun w => by ring
      have k1 := (key 1 1 (by norm_num) (by norm_num))
      have i1 := integrable_pow_of_memLp_four hS4 (by norm_num : 2 ≤ 4)
      have i2 := integrable_pow_of_memLp_four (h4 n) (by norm_num : 2 ≤ 4)
      simp only [e]
      have j1 : Integrable (fun w => S w ^ 2 + 2 * (S w ^ 1 * X n w ^ 1)) P := i1.add (k1.1.const_mul 2)
      rw [integral_add j1 i2, integral_add i1 (k1.1.const_mul 2), integral_const_mul, k1.2, e1]
      push_cast
      linarith [h2 n]
    · have e : ∀ w, (S w + X n w) ^ 4 = S w ^ 4 + 4 * (S w ^ 3 * X n w ^ 1) + 6 * (S w ^ 2 * X n w ^ 2) +
          4 * (S w ^ 1 * X n w ^ 3) + X n w ^ 4 := fun w => by ring
      have k1 := (key 3 1 (by norm_num) (by norm_num))
      have k2 := (key 2 2 (by norm_num) (by norm_num))
      have k3 := (key 1 3 (by norm_num) (by norm_num))
      have i1 := integrable_pow_of_memLp_four hS4 le_rfl
      have i2 := integrable_pow_of_memLp_four (h4 n) le_rfl
      have e2 : ∫ w, S w ^ 1 ∂P = 0 := by
        simp only [pow_one, hS]
        rw [integral_finsetSum _ fun i _ => (h4 i).integrable (by norm_num)]
        exact Finset.sum_eq_zero fun i _ => h0 i
      simp only [e]
      have j1 : Integrable (fun w => S w ^ 4 + 4 * (S w ^ 3 * X n w ^ 1)) P := i1.add (k1.1.const_mul 4)
      have j2 : Integrable (fun w => S w ^ 4 + 4 * (S w ^ 3 * X n w ^ 1) + 6 * (S w ^ 2 * X n w ^ 2)) P :=
        j1.add (k2.1.const_mul 6)
      have j3 : Integrable (fun w => S w ^ 4 + 4 * (S w ^ 3 * X n w ^ 1) + 6 * (S w ^ 2 * X n w ^ 2) +
        4 * (S w ^ 1 * X n w ^ 3)) P := j2.add (k3.1.const_mul 4)
      rw [integral_add j3 i2, integral_add j2 (k3.1.const_mul 4), integral_add j1 (k2.1.const_mul 6), integral_add i1 (k1.1.const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul, k1.2, k2.2, k3.2, e1, e2]
      have h9 : (∫ w, S w ^ 2 ∂P) * ∫ w, X n w ^ 2 ∂P ≤ n * √M * √M := mul_le_mul ih2 (h2 n) hx2 (by positivity)
      rw [mul_assoc, Real.mul_self_sqrt hM0] at h9
      push_cast
      nlinarith [hM n, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hM0]

theorem sum_inv_sq_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ∑ j ∈ Finset.range m, 1 / ((N + j : ℕ) : ℝ) ^ 2 ≤ 2 / N - 2 / ((N + m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + m)
    have e : ((N + (m + 1) : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e]
    set x := ((N + m : ℕ) : ℝ)
    have h2 : 1 / x ^ 2 ≤ 2 / x - 2 / (x + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (by positivity : 0 ≤ x) (sub_nonneg.2 h1)]
    linarith

/-- the averages stay close to zero from `N₀` on -/
theorem measure_exists_average_ge_le (hi : iIndepFun X P) (h4 : ∀ i, MemLp (X i) 4 P)
    (h0 : ∀ i, ∫ w, X i w ∂P = 0) (hM : ∀ i, ∫ w, X i w ^ 4 ∂P ≤ M) {t : ℝ} (ht : 0 < t) {N₀ : ℕ} (hN : 1 ≤ N₀) :
    P {w | ∃ N : ℕ, N₀ ≤ N ∧ t ≤ |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i w|} ≤ ENNReal.ofReal (6 * M / t ^ 4 / N₀) := by
  have hM0 : 0 ≤ M := (integral_nonneg fun w => by positivity).trans (hM 0)
  have h1 : ∀ N : ℕ, 1 ≤ N → P {w | t ≤ |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i w|} ≤
      ENNReal.ofReal (3 * M / t ^ 4 * (1 / (N : ℝ) ^ 2)) := fun N hN => by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hS4 : MemLp (fun w => ∑ i ∈ Finset.range N, X i w) 4 P := memLp_finsetSum _ fun i _ => h4 i
    have h2 := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun w => by positivity)
      (integrable_pow_of_memLp_four hS4 le_rfl) ((t * N) ^ 4)
    have h3 := h2.trans (integral_sum_pow_four_le hi h4 h0 hM N).2
    have h5 : {w | t ≤ |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i w|} ⊆ {w | (t * N) ^ 4 ≤ (∑ i ∈ Finset.range N, X i w) ^ 4} := fun w hw => by
      have h6 : t ≤ |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i w| := hw
      rw [abs_mul, abs_of_pos (inv_pos.2 hN0), le_inv_mul_iff₀ hN0, mul_comm] at h6
      have h7 := pow_le_pow_left₀ (by positivity) h6 4
      rwa [Even.pow_abs (by norm_num)] at h7
    refine (measure_mono h5).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : 0 < (t * N) ^ 4 := by positivity
    rw [← le_div_iff₀' h8] at h3
    refine h3.trans (le_of_eq ?_)
    field_simp
  have h2 : {w | ∃ N : ℕ, N₀ ≤ N ∧ t ≤ |(N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, X i w|} ⊆
      ⋃ j : ℕ, {w | t ≤ |((N₀ + j : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (N₀ + j), X i w|} := by
    rintro w ⟨N, hNN, hw⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hNN
    exact mem_iUnion.2 ⟨j, hw⟩
  refine (measure_mono h2).trans ((measure_iUnion_le _).trans ?_)
  refine (tsum_le_tsum fun j => h1 (N₀ + j) (by omega)).trans (ENNReal.tsum_le_of_sum_range_le fun m => ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := sum_inv_sq_le hN m
  have h4 : ∑ j ∈ Finset.range m, 1 / ((N₀ + j : ℕ) : ℝ) ^ 2 ≤ 2 / (N₀ : ℝ) := h3.trans (sub_le_self _ (by positivity))
  calc _ ≤ 3 * M / t ^ 4 * (2 / N₀) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end real

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **uniform law of large numbers**: the bound depends on the law only through the fourth moment `B` -/
theorem measure_exists_empirical_ge_le {q : PTwo V} {ξ : ℕ → Ω → V} (hξ : ∀ i, HasLaw (ξ i) q.meas P) (hi : iIndepFun ξ P)
    {g : V → ℝ} (hg : Measurable g) {B : ℝ} (hgi : Integrable (fun x => g x ^ 4) q.meas) (hB : ∫ x, g x ^ 4 ∂q.meas ≤ B)
    {t : ℝ} (ht : 0 < t) {N₀ : ℕ} (hN : 1 ≤ N₀) :
    P {w | ∃ (N : ℕ) (_ : NeZero N), N₀ ≤ N ∧ t ≤ |∫ x, g x ∂(empirical fun i : Fin N => ξ i w).meas - ∫ x, g x ∂q.meas|} ≤
      ENNReal.ofReal (96 * B / t ^ 4 / N₀) := by
  have hprob : IsProbabilityMeasure q.meas := inferInstance
  have hm4 : MemLp g 4 q.meas := by
    refine (integrable_norm_rpow_iff hg.aestronglyMeasurable (by norm_num) (by norm_num)).1 (hgi.congr (ae_of_all _ fun x => ?_))
    simp only
    rw [show ((4 : ℝ≥0∞)).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, Even.pow_abs (by norm_num)]
  have hg1 : Integrable g q.meas := hm4.integrable (by norm_num)
  set c := ∫ x, g x ∂q.meas with hc
  let X : ℕ → Ω → ℝ := fun i w => g (ξ i w) - c
  have hX4 : MemLp (fun x => g x - c) 4 q.meas := hm4.sub (memLp_const c)
  have hXl : ∀ i, MemLp (X i) 4 P := fun i => (hξ i).memLp_comp hX4
  have hX0 : ∀ i, ∫ w, X i w ∂P = 0 := fun i => by
    have h1 := (hξ i).integral_comp (f := fun x => g x - c) (by fun_prop)
    simp only [Function.comp_def] at h1
    rw [h1, integral_sub hg1 (integrable_const c)]
    simp [hc]
  have hXM : ∀ i, ∫ w, X i w ^ 4 ∂P ≤ 16 * B := fun i => by
    have h1 := (hξ i).integral_comp (f := fun x => (g x - c) ^ 4) (by fun_prop)
    simp only [Function.comp_def] at h1
    rw [h1]
    have h2 : c ^ 4 ≤ ∫ x, g x ^ 4 ∂q.meas :=
      ConvexOn.map_integral_le (μ := q.meas) (f := g) (g := fun t : ℝ => t ^ 4) (s := univ)
        (Even.convexOn_pow (by norm_num)) (by fun_prop) isClosed_univ (ae_of_all _ fun _ => mem_univ _) hg1 hgi
    have h3 : ∀ x, (g x - c) ^ 4 ≤ 8 * (g x ^ 4 + c ^ 4) := fun x => by
      nlinarith [sq_nonneg (g x - c), sq_nonneg (g x + c), sq_nonneg ((g x + c) ^ 2), sq_nonneg (g x ^ 2 - c ^ 2),
        sq_nonneg ((g x - c) ^ 2 - (g x + c) ^ 2), mul_nonneg (sq_nonneg (g x - c)) (sq_nonneg (g x + c))]
    calc _ ≤ ∫ x, 8 * (g x ^ 4 + c ^ 4) ∂q.meas :=
          integral_mono (integrable_pow_of_memLp_four hX4 le_rfl) ((hgi.add (integrable_const _)).const_mul 8) h3
      _ = 8 * (∫ x, g x ^ 4 ∂q.meas + c ^ 4) := by
          rw [integral_const_mul, integral_add hgi (integrable_const _)]; simp
      _ ≤ _ := by linarith
  have hXi : iIndepFun X P := hi.comp (fun _ x => g x - c) fun _ => by fun_prop
  have h1 := measure_exists_average_ge_le hXi hXl hX0 hXM ht hN
  refine (measure_mono ?_).trans (h1.trans (le_of_eq (by ring_nf)))
  rintro w ⟨N, hN', hNN, hw⟩
  refine ⟨N, hNN, hw.trans (le_of_eq ?_)⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN'.out
  rw [integral_empirical, Finset.sum_range]
  simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sub, inv_mul_cancel_left₀ hN0]

end SGF
