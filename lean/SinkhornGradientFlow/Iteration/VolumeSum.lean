module
public import SinkhornGradientFlow.Iteration.IterMap
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.Speed
import SinkhornGradientFlow.Iteration.Volume

/-! # Sum of the mean divergences along the iteration

Manuscript, Section 7.2, lines 9036–9072: (ng:det) for a set of initial positions which stay in a ball. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p γ : PTwo V} {h R a : ℝ} {M : ℝ≥0}

theorem _root_.MeasureTheory.MeasurePreserving.integral_comp_of_ae {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} {X : Ω → W} (hX : MeasurePreserving X P Q) {F : W → ℝ} (hF : AEStronglyMeasurable F Q) :
    ∫ w, F (X w) ∂P = ∫ x, F x ∂Q := by
  rw [← hX.map_eq] at hF ⊢
  exact (integral_map hX.measurable.aemeasurable hF).symm

/-- Cauchy–Schwarz on a set -/
theorem abs_setIntegral_le_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → ℝ}
    (hF : MemLp F 2 P) {C : ℝ} (hC : 0 < C) (h : ∫ w, F w ^ 2 ∂P ≤ C ^ 2) {S : Set Ω} (hS : MeasurableSet S) :
    |∫ w in S, F w ∂P| ≤ C * √(P.real S) := by
  set s := √(P.real S) with hs
  have hs2 : s ^ 2 = P.real S := Real.sq_sqrt measureReal_nonneg
  rcases (Real.sqrt_nonneg (P.real S)).eq_or_lt with h0 | h0
  · have h1 : P S = 0 := by
      have h2 : P.real S = 0 := by rw [← hs2, hs, ← h0]; ring
      rwa [measureReal_eq_zero_iff] at h2
    rw [Measure.restrict_eq_zero.2 h1]
    simp only [integral_zero_measure, abs_zero]
    positivity
  · have h0' : s ≠ 0 := h0.ne'
    have i2 : Integrable (fun w => F w ^ 2) P := hF.integrable_sq
    have h1 : ∫ w in S, |F w| ∂P ≤ ∫ w in S, (s / (2 * C) * F w ^ 2 + C / (2 * s)) ∂P := by
      refine integral_mono (hF.integrable (by norm_num)).abs.integrableOn
        ((i2.integrableOn.const_mul _).add (integrable_const _)) fun w => ?_
      have e : s / (2 * C) * F w ^ 2 + C / (2 * s) - |F w| = s / (2 * C) * (|F w| - C / s) ^ 2 := by
        rw [← sq_abs (F w)]; field_simp; ring
      have : 0 ≤ s / (2 * C) * (|F w| - C / s) ^ 2 := by positivity
      simp only
      linarith
    have h2 : ∫ w in S, F w ^ 2 ∂P ≤ C ^ 2 := (setIntegral_le_integral i2 (ae_of_all _ fun _ => by positivity)).trans h
    rw [integral_add (i2.integrableOn.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      measureReal_restrict_apply_univ, ← hs2, smul_eq_mul] at h1
    refine abs_integral_le_integral_abs.trans (h1.trans ?_)
    calc _ ≤ s / (2 * C) * C ^ 2 + s ^ 2 * (C / (2 * s)) := by gcongr
      _ = _ := by field_simp; ring

/-- the composed map is injective on the retained set -/
theorem injOn_iterMap (hp : HasGaussianMoment p.meas) (h0 : 0 ≤ h) {E : Set V} {n : ℕ}
    (hE : ∀ x ∈ E, ∀ j < n, ‖iterMap ε p h γ j x‖ ≤ R)
    (hb : ∀ j < n, ∀ x, ‖x‖ ≤ R → h * ‖fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x‖ ≤ 1 / 2) :
    InjOn (iterMap ε p h γ n) E := by
  induction n with
  | zero => exact injOn_id _
  | succ n ih =>
    have h1 := ih (fun x hx j hj => hE x hx j (by omega)) fun j hj => hb j (by omega)
    exact (stepMap_monotone hp h0 _ (hb n (by omega))).2.1.comp h1 fun x hx => by simpa using hE x hx n (by omega)

/-- **(ng:det)**, l. 9065, for a set `E` of initial positions such that `X_j ∈ B_R` on `E` for `j < n`; the constant depends
only on the space, `ε` and the common moment -/
theorem sum_divergence_le (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) : ∃ C : ℝ, 0 < C ∧ ∀ p γ : PTwo V,
      p ∈ gaussianSet V a M → γ.meas ≪ volume → (∀ᵐ x ∂γ.meas, γ.meas.rnDeriv volume x ≤ 1) → ∀ (h R : ℝ) (n : ℕ),
      0 ≤ h → (∀ j, iterate ε p (fun _ => h) γ j ∈ gaussianSet V a M) →
      (∀ j < n, ∀ x, ‖x‖ ≤ R → h * ‖fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x‖ ≤ 1 / 2) →
      ∀ E : Set V, MeasurableSet E → (∀ x ∈ E, ∀ j < n, ‖iterMap ε p h γ j x‖ ≤ R) →
      h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤
        C + C * n * h * √(γ.meas.real Eᶜ) + h ^ 2 * ∑ j ∈ Finset.range n, ∫ x in Metric.closedBall 0 R,
          hsSq (fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x) ∂(iterate ε p (fun _ => h) γ j).meas := by
  obtain ⟨C1, h1, H1⟩ := exists_divergence_bound V ε ha M
  obtain ⟨C2, h2, H2⟩ := exists_second_moment_bound V ha M
  have hG0 : 0 ≤ ∫ y : V, Real.exp (-‖y‖ ^ 2) := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨(∫ y : V, Real.exp (-‖y‖ ^ 2)) + C2 + C1, by linarith, fun p γ hp hγ hρ h R n h0 hQ hb E hE hER => ?_⟩
  have hp' := hasGaussianMoment_of_mem_gaussianSet ha hp
  set G := ∫ y : V, Real.exp (-‖y‖ ^ 2) with hG
  set Q : ℕ → PTwo V := iterate ε p (fun _ => h) γ with hQdef
  set X : ℕ → V → V := iterMap ε p h γ with hX
  have mp (j : ℕ) : MeasurePreserving (X j) γ.meas (Q j).meas := measurePreserving_iterMap ε p h γ j
  set dv : ℕ → V → ℝ := fun j => divergence (velocity ε (Q j) p) with hdv
  set hs : ℕ → V → ℝ := fun j x => hsSq (fderiv ℝ (velocity ε (Q j) p) x) with hhs
  have D (j : ℕ) := H1 (Q j) (hQ j) p hp
  have mdv (j) : Measurable (dv j) := measurable_divergence_velocity ε (Q j) p
  have mhs (j) : Measurable (hs j) := measurable_hsSq_fderiv _
  have Ldv (j) : MemLp (fun x => dv j (X j x)) 2 γ.meas := (D j).1.comp_measurePreserving (mp j)
  have Idv (j) : Integrable (fun x => dv j (X j x)) γ.meas := (Ldv j).integrable (by norm_num)
  have Ihs (j) : Integrable (fun x => hs j (X j x)) γ.meas := (mp j).integrable_comp_of_integrable (D j).2.2.2.1
  -- the pointwise bounds on `E`
  have step (j : ℕ) (hj : j < n) (x : V) (hx : x ∈ E) :=
    (stepMap_monotone hp' h0 (Q j) (hb j hj)).2.2 (X j x) (hER x hx j hj)
  have hstep (j : ℕ) (y : V) : fderiv ℝ (stepMap ε p h (Q j)) y =
      ContinuousLinearMap.id ℝ V + h • fderiv ℝ (velocity ε (Q j) p) y := (hasFDerivAt_stepMap hp' h (Q j) y).fderiv
  have hdet (x : V) : (fderiv ℝ (X n) x).det = ∏ j ∈ Finset.range n, (fderiv ℝ (stepMap ε p h (Q j)) (X j x)).det := by
    rw [hX, det_fderiv_iterMap hp']
    exact Finset.prod_congr rfl fun j _ => by rw [hstep]
  have hpos (x : V) (hx : x ∈ E) (j : ℕ) (hj : j ∈ Finset.range n) : 0 < (fderiv ℝ (stepMap ε p h (Q j)) (X j x)).det :=
    lt_of_lt_of_le (by positivity) (step j (Finset.mem_range.1 hj) x hx).1
  have hlog (x : V) (hx : x ∈ E) : Real.log (fderiv ℝ (X n) x).det =
      ∑ j ∈ Finset.range n, Real.log (fderiv ℝ (stepMap ε p h (Q j)) (X j x)).det := by
    rw [hdet, Real.log_prod fun j hj => (hpos x hx j hj).ne']
  set L : V → ℝ := fun x => ∑ j ∈ Finset.range n, (h * dv j (X j x) - h ^ 2 * hs j (X j x)) with hL
  set U : V → ℝ := fun x => ∑ j ∈ Finset.range n, h * dv j (X j x) with hU
  have iL : Integrable L γ.meas := integrable_finsetSum _ fun j _ => ((Idv j).const_mul h).sub ((Ihs j).const_mul _)
  have iU : Integrable U γ.meas := integrable_finsetSum _ fun j _ => (Idv j).const_mul h
  have low (x : V) (hx : x ∈ E) : L x ≤ Real.log (fderiv ℝ (X n) x).det := by
    rw [hlog x hx]
    exact Finset.sum_le_sum fun j hj => (step j (Finset.mem_range.1 hj) x hx).2.1
  have upp (x : V) (hx : x ∈ E) : Real.log (fderiv ℝ (X n) x).det ≤ U x := by
    rw [hlog x hx]
    exact Finset.sum_le_sum fun j hj => (step j (Finset.mem_range.1 hj) x hx).2.2
  have hdiff : Differentiable ℝ (X n) := differentiable_iterMap hp' h γ n
  have mdet : Measurable fun x => Real.log (fderiv ℝ (X n) x).det :=
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ (X n))).log
  have ilog : IntegrableOn (fun x => Real.log (fderiv ℝ (X n) x).det) E γ.meas := by
    refine Integrable.mono' (iL.abs.add iU.abs).integrableOn mdet.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hE] with x hx
    rw [Real.norm_eq_abs, Pi.add_apply]
    have a1 := low x hx
    have a2 := upp x hx
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [neg_abs_le (L x), abs_nonneg (U x)]
    · linarith [le_abs_self (U x), abs_nonneg (L x)]
  have isq : Integrable (fun x => ‖X n x‖ ^ 2) γ.meas := (mp n).integrable_comp_of_integrable (Q n).integrable_sq
  have key := setIntegral_log_det_le_of_injOn hγ hρ hdiff hE (injOn_iterMap hp' h0 hER hb)
    (fun x hx => by rw [hdet]; exact Finset.prod_pos (hpos x hx)) ilog isq.integrableOn
  have c1 : ∫ x in E, ‖X n x‖ ^ 2 ∂γ.meas ≤ C2 := by
    refine (setIntegral_le_integral isq (ae_of_all _ fun _ => by positivity)).trans ?_
    rw [(mp n).integral_comp_of_ae (Q n).integrable_sq.aestronglyMeasurable]
    exact H2 (Q n) (hQ n)
  have c2 : ∫ x in E, L x ∂γ.meas ≤ G + C2 :=
    (setIntegral_mono_on iL.integrableOn ilog hE low).trans (key.trans (by linarith))
  have c3 : ∫ x in E, L x ∂γ.meas = ∑ j ∈ Finset.range n, (h * ∫ x in E, dv j (X j x) ∂γ.meas -
      h ^ 2 * ∫ x in E, hs j (X j x) ∂γ.meas) := by
    have i3 (j) : Integrable (fun x => h * dv j (X j x) - h ^ 2 * hs j (X j x)) (γ.meas.restrict E) :=
      (((Idv j).const_mul h).sub ((Ihs j).const_mul _)).integrableOn
    rw [hL]
    simp only
    rw [integral_finsetSum _ fun j _ => i3 j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_sub ((Idv j).const_mul h).integrableOn ((Ihs j).const_mul _).integrableOn, integral_const_mul,
      integral_const_mul]
  have c4 (j : ℕ) (hj : j ∈ Finset.range n) : h * ∫ x, dv j x ∂(Q j).meas -
      h * (C1 * √(γ.meas.real Eᶜ)) - h ^ 2 * ∫ x in Metric.closedBall 0 R, hs j x ∂(Q j).meas ≤
      h * ∫ x in E, dv j (X j x) ∂γ.meas - h ^ 2 * ∫ x in E, hs j (X j x) ∂γ.meas := by
    have e1 : ∫ x, dv j x ∂(Q j).meas = ∫ x in E, dv j (X j x) ∂γ.meas + ∫ x in Eᶜ, dv j (X j x) ∂γ.meas := by
      rw [integral_add_compl hE (Idv j), (mp j).integral_comp_of_ae (mdv j).aestronglyMeasurable]
    have e2 : ∫ x in Eᶜ, dv j (X j x) ∂γ.meas ≤ C1 * √(γ.meas.real Eᶜ) := by
      refine (le_abs_self _).trans (abs_setIntegral_le_of_sq (Ldv j) h1 ?_ hE.compl)
      rw [(mp j).integral_comp_of_ae (F := fun x => dv j x ^ 2) ((mdv j).pow_const 2).aestronglyMeasurable]
      exact (D j).2.1
    have e3 : ∫ x in E, hs j (X j x) ∂γ.meas ≤ ∫ x in Metric.closedBall 0 R, hs j x ∂(Q j).meas := by
      have hB : MeasurableSet (Metric.closedBall (0 : V) R) := Metric.isClosed_closedBall.measurableSet
      rw [← (mp j).map_eq, setIntegral_map hB (mhs j).aestronglyMeasurable (mp j).measurable.aemeasurable]
      exact setIntegral_mono_set (Ihs j).integrableOn (ae_of_all _ fun x => hsSq_nonneg _)
        (Eventually.of_forall fun x hx => by
          simpa using hER x hx j (Finset.mem_range.1 hj))
    rw [e1]
    have := mul_le_mul_of_nonneg_left e2 h0
    have := mul_le_mul_of_nonneg_left e3 (sq_nonneg h)
    linarith
  have c5 := Finset.sum_le_sum c4
  rw [← c3, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at c5
  have hs0 := Real.sqrt_nonneg (γ.meas.real Eᶜ)
  have c6 : n * (h * (C1 * √(γ.meas.real Eᶜ))) ≤ (G + C2 + C1) * n * h * √(γ.meas.real Eᶜ) := by
    have : C1 * (n * h * √(γ.meas.real Eᶜ)) ≤ (G + C2 + C1) * (n * h * √(γ.meas.real Eᶜ)) := by gcongr; linarith
    linarith
  change h * ∑ j ∈ Finset.range n, ∫ x, dv j x ∂(Q j).meas ≤ G + C2 + C1 + (G + C2 + C1) * n * h * √(γ.meas.real Eᶜ) +
    h ^ 2 * ∑ j ∈ Finset.range n, ∫ x in Metric.closedBall 0 R, hs j x ∂(Q j).meas
  rw [Finset.mul_sum, Finset.mul_sum]
  linarith

end SGF
