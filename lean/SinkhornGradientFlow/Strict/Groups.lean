module
public import SinkhornGradientFlow.Strict.Closeness
public import SinkhornGradientFlow.Strict.CenterOperator
public import SinkhornGradientFlow.Strict.Contraction

/-! # One step near a strict finite equilibrium

Contraction of the centers in the weighted norm and of the diameters of the groups in one explicit step, and the
comparison of a law with grouped labels with the law of the centers; manuscript l. 5613–5680 and 5815–5880. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {n : ℕ} {a : Weights n} {z : Fin n → V} {κ : ℝ}

theorem discrete_compl_eq_zero (a : Weights n) {u : Fin n → V} {S : Set V} (hS : MeasurableSet S) (h : ∀ i, u i ∈ S) :
    (discrete a u).meas Sᶜ = 0 := by
  rw [discrete_meas, weightedPoints, sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_apply, Measure.dirac_apply' _ hS.compl, indicator_of_notMem (by simpa using h i), smul_zero]

/-- a law whose labels are grouped with nearly the masses `a_i` around `C_i` is close to `∑ a_i δ_{C_i}` -/
theorem isWeaklyClose_of_groups {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin n → Set Ω}
    (hG : ∀ i, MeasurableSet (G i)) (hd : Pairwise (Function.onFun Disjoint G)) {β : ℝ} (hβ : 0 ≤ β)
    (hm : ∀ i, a.1 i - β ≤ P.real (G i)) {X : Ω → V} {q : PTwo V} (hX : MeasurePreserving X P q.meas) (C : Fin n → V) {σ : ℝ}
    (hσ : 0 ≤ σ) (hC : ∀ᵐ w ∂P, ∀ i, w ∈ G i → ‖X w - C i‖ ≤ σ) : IsWeaklyClose q (discrete a C) (σ + 2 * n * β) := by
  classical
  intro φ hφ hL
  have hφm : Measurable φ := hL.continuous.measurable
  have iX : Integrable (fun w => φ (X w)) P := Integrable.of_bound (hφm.comp hX.measurable).aestronglyMeasurable 1 (ae_of_all _ fun w => hφ _)
  have iG : ∀ i (t : ℝ), Integrable ((G i).indicator fun _ => t) P := fun i t => (integrable_const t).indicator (hG i)
  have eG : ∀ i (t : ℝ), ∫ w, (G i).indicator (fun _ => t) w ∂P = P.real (G i) * t := fun i t => by
    rw [integral_indicator (hG i), setIntegral_const, smul_eq_mul]
  have h1 : |∫ w, φ (X w) ∂P - ∑ i, P.real (G i) * φ (C i)| ≤ σ + (1 - ∑ i, P.real (G i)) := by
    have e1 : ∑ i, P.real (G i) * φ (C i) = ∫ w, ∑ i, (G i).indicator (fun _ => φ (C i)) w ∂P := by
      rw [integral_finsetSum _ fun i _ => iG i _]; simp only [eG]
    have e2 : σ + (1 - ∑ i, P.real (G i)) = ∫ w, (σ + (1 - ∑ i, (G i).indicator (fun _ => (1 : ℝ)) w)) ∂P := by
      have i1 : Integrable (fun w => 1 - ∑ i, (G i).indicator (fun _ => (1 : ℝ)) w) P :=
        (integrable_const _).sub (integrable_finsetSum _ fun i _ => iG i _)
      rw [integral_add (integrable_const _) i1, integral_sub (integrable_const _) (integrable_finsetSum _ fun i _ => iG i _),
        integral_finsetSum _ fun i _ => iG i _]
      simp only [eG]; simp
    rw [e1, e2, ← integral_sub iX (integrable_finsetSum _ fun i _ => iG i _), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_const _).add
      ((integrable_const _).sub (integrable_finsetSum _ fun i _ => iG i _))) ?_
    filter_upwards [hC] with w hw
    by_cases hi : ∃ i, w ∈ G i
    · obtain ⟨i, hi⟩ := hi
      have h2 : ∀ t : Fin n → ℝ, ∑ j, (G j).indicator (fun _ => t j) w = t i := fun t => by
        rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (fun h => (hd hj).ne_of_mem h hi rfl) _)
          (fun h => absurd (Finset.mem_univ i) h), indicator_of_mem hi]
      rw [h2 fun i => φ (C i), h2 fun _ => 1, sub_self, add_zero, ← dist_eq_norm]
      refine (hL.dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm]; exact hw i hi
    · have h2 : ∀ t : Fin n → ℝ, ∑ j, (G j).indicator (fun _ => t j) w = 0 := fun t =>
        Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun h => hi ⟨j, h⟩) _
      rw [h2 fun i => φ (C i), h2 fun _ => 1, sub_zero, sub_zero, Real.norm_eq_abs]
      linarith [hφ (X w)]
  have h2 : |∑ i, P.real (G i) * φ (C i) - ∑ i, a.1 i * φ (C i)| ≤ ∑ i, P.real (G i) - 1 + 2 * n * β := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, |P.real (G i) * φ (C i) - a.1 i * φ (C i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (P.real (G i) - a.1 i + 2 * β) := Finset.sum_le_sum fun i _ => by
          rw [← sub_mul, abs_mul]
          refine (mul_le_of_le_one_right (abs_nonneg _) (hφ _)).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith [hm i]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, a.2.2]; simp; ring
  rw [integral_discrete a C, ← hX.map_eq, integral_map hX.measurable.aemeasurable hφm.aestronglyMeasurable]
  calc _ ≤ _ := abs_sub_le _ (∑ i, P.real (G i) * φ (C i)) _
    _ ≤ _ := by linarith

/-- a bound `h_* < 2/Λ` with `h_* > 0` includes `Λ > 0` -/
theorem gapRate_facts {hs' : ℝ} (hh : 0 < hs')
    (hh2 : hs' < 2 / forceBound ε p a z) : 0 < forceBound ε p a z ∧ hs' * forceBound ε p a z < 2 := by
  have h0 : 0 < forceBound ε p a z := by
    by_contra h
    push Not at h
    exact absurd (hh.trans hh2) (not_lt.2 (div_nonpos_of_nonneg_of_nonpos zero_le_two h))
  exact ⟨h0, (lt_div_iff₀ h0).1 hh2⟩

/-- one linearized step of the centers -/
theorem weightedNorm_step_le (hp : HasGaussianMoment p.meas) (hs : IsStrictEquilibrium ε p z a.1 (discrete a z) κ) {hs' : ℝ}
    (hh : 0 < hs') (hh2 : hs' < 2 / forceBound ε p a z) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ hs') (b : Fin n → V) :
    weightedNorm a (b + h • fderiv ℝ (centerVelocity ε p a) z b) ≤ (1 - gapRate κ (forceBound ε p a z) hs' * h) * weightedNorm a b := by
  obtain ⟨hΛ, h2⟩ := gapRate_facts hh hh2
  have h3 := norm_add_smul_le (labelMap (V := V) a).toLinearMap (fderiv ℝ (centerVelocity ε p a) z).toLinearMap
    (fun x y => weightedForm_fderiv_comm ε p hs.weight_pos z x y) hs.rate_pos hΛ hh h2 (fun x => ?_) (fun x => ?_) h0 h1 b
  · simpa only [ContinuousLinearMap.coe_coe, norm_labelMap] using h3
  · simp only [ContinuousLinearMap.coe_coe, norm_labelMap]
    refine (weightedForm_fderiv_le ε hp hs.weight_pos z x).trans ?_
    rw [weightedNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hs.strict i (x i)) (a.2.1 i)).trans (le_of_eq (by ring))
  · simp only [ContinuousLinearMap.coe_coe, norm_labelMap]
    exact weightedNorm_fderiv_le ε p hs.weight_pos z x

/-- one linearized step inside a group -/
theorem norm_group_step_le (hp : HasGaussianMoment p.meas) (hs : IsStrictEquilibrium ε p z a.1 (discrete a z) κ) {hs' : ℝ}
    (hh : 0 < hs') (hh2 : hs' < 2 / forceBound ε p a z) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ hs') (i : Fin n) (v : V) :
    ‖v + h • fderiv ℝ (velocity ε (discrete a z) p) (z i) v‖ ≤ (1 - gapRate κ (forceBound ε p a z) hs' * h) * ‖v‖ := by
  obtain ⟨hΛ, h2⟩ := gapRate_facts hh hh2
  exact norm_add_smul_le LinearMap.id (fderiv ℝ (velocity ε (discrete a z) p) (z i)).toLinearMap
    (fun x y => (inner_fderiv_velocity_comm ε _ hp _ x y).trans (real_inner_comm _ _)) hs.rate_pos hΛ hh h2 (hs.strict i)
    (fun x => (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right (norm_fderiv_velocity_le ε p a z i) (norm_nonneg _)))
    h0 h1 v

/-- an explicit step contracts a convex set on which the derivative is close to a contracting one -/
theorem norm_step_sub_le {W : V → V} (hW : Differentiable ℝ W) {D : V →L[ℝ] V} {c h : ℝ} (h0 : 0 < h) {B : Set V}
    (hB : Convex ℝ B) (h1 : ∀ x ∈ B, ‖fderiv ℝ W x - D‖ ≤ c) (h2 : ∀ v, ‖v + h • D v‖ ≤ (1 - 2 * c * h) * ‖v‖)
    (h3 : 0 ≤ 1 - c * h) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ‖(x + h • W x) - (y + h • W y)‖ ≤ (1 - c * h) * ‖x - y‖ := by
  have h4 : ∀ x ∈ B, HasFDerivWithinAt (fun x => x + h • W x) (.id ℝ V + h • fderiv ℝ W x) B x := fun x _ =>
    ((hasFDerivAt_id x).add ((hW x).hasFDerivAt.const_smul h)).hasFDerivWithinAt
  refine hB.norm_image_sub_le_of_norm_hasFDerivWithin_le h4 (fun x hx => ?_) hy hx
  refine ContinuousLinearMap.opNorm_le_bound _ h3 fun v => ?_
  have e : (ContinuousLinearMap.id ℝ V + h • fderiv ℝ W x) v = (v + h • D v) + h • (fderiv ℝ W x - D) v := by
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, smul_sub]; abel
  rw [e]
  have h5 : ‖h • (fderiv ℝ W x - D) v‖ ≤ h * (c * ‖v‖) := by
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ W x - D).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h1 x hx) (norm_nonneg _))) h0.le
  exact (norm_add_le _ _).trans ((add_le_add (h2 v) h5).trans (le_of_eq (by ring)))

end SGF
