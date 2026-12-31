module
public import SinkhornGradientFlow.Flow.StartDefs
import SinkhornGradientFlow.Flow.CurveTube
import SinkhornGradientFlow.Flow.BlockDensity

/-! # The mass of the tube about the curves

Manuscript, l. 8628–8630 and 8704–8709: the tube is covered by balls in the coordinates of the block, and the density of the block is
bounded. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StartText
variable {d : ℕ}

/-- the coordinates in `I` -/
private def block (I : Finset (Fin d)) (x : E d) : EuclideanSpace ℝ I := WithLp.toLp 2 fun i => x i.1

private theorem dist_block (I : Finset (Fin d)) (x y : E d) : dist (block I x) (block I y) ≤ dist (proj I x) y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc _ = ∑ i ∈ I, dist (proj I x i) (y i) ^ 2 := by
        rw [← Finset.sum_coe_sort I]
        exact Finset.sum_congr rfl fun i _ => by simp [block, proj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

/-- the constant of one block -/
private def blockConst (m₀ M₀ : ℝ) (I : Finset (Fin d)) : ℝ :=
  (M₀ / (2 * Real.pi)) ^ ((d : ℝ) / 2) * (2 * Real.pi / m₀) ^ (((d : ℝ) - I.card) / 2) *
    (3 ^ I.card * volume.real (Metric.ball (0 : EuclideanSpace ℝ I) 1))

private theorem blockConst_nonneg {m₀ M₀ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) (I : Finset (Fin d)) : 0 ≤ blockConst m₀ M₀ I := by
  have hM : 0 < M₀ := hm.trans_le hmM
  have hpi := Real.pi_pos
  unfold blockConst; positivity

private theorem block_ball_le {m₀ M₀ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) {p : PTwo (E d)} (hp : p ∈ targetClass ⊤ m₀ M₀)
    (I : Finset (Fin d)) (z : EuclideanSpace ℝ I) {r : ℝ} (hr : 0 < r) :
    p.meas.real (block I ⁻¹' Metric.closedBall z (3 * r)) ≤ blockConst m₀ M₀ I * r ^ I.card := by
  have hM : 0 < M₀ := hm.trans_le hmM
  have hpi := Real.pi_pos
  have h1 := block_density_le hm hmM hp I (Metric.closedBall z (3 * r))
  have hmeas : Measurable fun x : E d => (WithLp.toLp 2 fun i => x i.1 : EuclideanSpace ℝ I) := by fun_prop
  rw [Measure.map_apply hmeas Metric.isClosed_closedBall.measurableSet, smul_apply, smul_eq_mul] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  refine h2.trans (le_of_eq ?_)
  change _ * volume.real (Metric.closedBall z (3 * r)) = _
  rw [Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace, Fintype.card_coe, blockConst, mul_pow]
  ring

/-- **l. 8628–8630 and 8704–8709**: the mass of the `2r`-neighbourhood is at most `C (1 + 1/r) r^{d₁} ≤ C r^{d₁-1}`, with `C` independent
of `r`, of the target in the class and of the curves -/
theorem tube_mass (d : ℕ) {m₀ M₀ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) (n : ℕ) (l : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset (Fin d)), 2 ≤ I.card → ∀ p ∈ targetClass (V := E d) ⊤ m₀ M₀,
      ∀ Γ : Fin n → ℝ → E d, IsCurveFamily I l Γ → ∀ r : ℝ, 0 < r → r < 1 →
        p.meas.real (tube I Γ (2 * r)) ≤ C * (1 + r⁻¹) * r ^ I.card ∧
          p.meas.real (tube I Γ (2 * r)) ≤ C * r ^ (I.card - 1) := by
  classical
  set B : ℝ := ∑ I : Finset (Fin d), blockConst m₀ M₀ I
  have hB : 0 ≤ B := Finset.sum_nonneg fun I _ => blockConst_nonneg hm hmM I
  set A : ℝ := n * (2 + l) * B
  have hA : 0 ≤ A := by positivity
  refine ⟨1 + 2 * A, by positivity, fun I hI p hp Γ hΓ r hr hr1 => ?_⟩
  have key : p.meas.real (tube I Γ (2 * r)) ≤ A * (1 + r⁻¹) * r ^ I.card := by
    have hl : ∀ i, eVariationOn (Γ i) (Icc 0 1) ≤ l := fun i =>
      (Finset.single_le_sum (f := fun i => eVariationOn (Γ i) (Icc 0 1)) (fun _ _ => zero_le) (Finset.mem_univ i)).trans hΓ.2
    choose S _ hS2 _ hS using fun i => curve_cover (hΓ.1 i).1 (hl i) hr
    have h1 : tube I Γ (2 * r) ⊆ ⋃ i, ⋃ u ∈ S i, block I ⁻¹' Metric.closedBall (block I (Γ i u)) (3 * r) := fun x ⟨i, s, hs, h⟩ => by
      obtain ⟨u, hu, h2⟩ := hS i (proj I x) ⟨s, hs, h⟩
      exact mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨u, hu, (dist_block I x _).trans h2⟩⟩
    have h2 : ∀ i, ((S i).card : ℝ) ≤ (2 + l) * (1 + r⁻¹) := fun i => by
      have a1 : ((S i).card : ℝ) ≤ 1 + (⌈(l : ℝ) / r⌉₊ : ℝ) := by exact_mod_cast hS2 i
      have a2 := Nat.ceil_lt_add_one (show 0 ≤ (l : ℝ) / r by positivity)
      have a3 : (l : ℝ) / r = l * r⁻¹ := div_eq_mul_inv _ _
      have a4 : 0 < r⁻¹ := inv_pos.2 hr
      have a5 : (0 : ℝ) ≤ l := l.2
      nlinarith
    have hBI : blockConst m₀ M₀ I ≤ B := Finset.single_le_sum (fun I _ => blockConst_nonneg hm hmM I) (Finset.mem_univ I)
    calc p.meas.real (tube I Γ (2 * r)) ≤ p.meas.real (⋃ i, ⋃ u ∈ S i, block I ⁻¹' Metric.closedBall (block I (Γ i u)) (3 * r)) := measureReal_mono h1
      _ ≤ ∑ i, ∑ u ∈ S i, p.meas.real (block I ⁻¹' Metric.closedBall (block I (Γ i u)) (3 * r)) :=
          (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ i : Fin n, ∑ _u ∈ S i, B * r ^ I.card := by
          gcongr with i _ u _
          exact (block_ball_le hm hmM hp I _ hr).trans (by gcongr)
      _ = ∑ i : Fin n, ((S i).card : ℝ) * (B * r ^ I.card) := by simp
      _ ≤ ∑ _i : Fin n, (2 + l) * (1 + r⁻¹) * (B * r ^ I.card) := by
          gcongr with i _
          exact h2 i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A]; ring
  constructor
  · refine key.trans ?_
    gcongr
    linarith
  · refine key.trans ?_
    obtain ⟨k, hk⟩ : ∃ k, I.card = k + 1 := ⟨I.card - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    have e : (1 + r⁻¹) * r ^ (k + 1) = (1 + r) * r ^ k := by field_simp; ring
    rw [mul_assoc, e]
    have : 0 < r ^ k := by positivity
    nlinarith [mul_nonneg hA this.le]

end SGF.StartText
