module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Strict.MomentCompact
public import SinkhornGradientFlow.Iteration.LogDet
public import SinkhornGradientFlow.Iteration.CrossRow
import SinkhornGradientFlow.Iteration.RowBounds
import SinkhornGradientFlow.Iteration.DefectForm
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Speed
import SinkhornGradientFlow.Iteration.Volume
import SinkhornGradientFlow.GaussianTarget.SelfSquare
import SinkhornGradientFlow.Plans.RowLaw

/-! # Control of the velocity and of its derivative by the two squares

Manuscript, Section 7.2, (ng:localV) and (ng:localDV), lines 9280–9364. `J = ∫ |ψ|² dp`. The constant depends on `d`, `ε` and the
class (ng:mom) only. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {a : ℝ} {M : ℝ≥0} {e : OrthonormalBasis (Fin d) ℝ (E d)}
  {β ρ : Fin d → ℝ}

/-- the average of the second moment of `L(Y) + (ε/2)ψ(Y)` given `X = x` -/
theorem integral_crossM_sq (h : IsMatchedTarget ε p U) (hd : IsDualPair ε q p f g) (i : Fin d) :
    Integrable (fun x => ∫ y, crossM ε q p U (e i) (β i) (ρ i) y ^ 2 ∂rowLaw ε p g x) q.meas ∧
    ∫ x, ∫ y, crossM ε q p U (e i) (β i) (ρ i) y ^ 2 ∂rowLaw ε p g x ∂q.meas ≤
      2 * crossDefect ε q p (e i) (ρ i) (relativeScore e β U) + ε.1 ^ 2 / 2 * ∫ y, ⟪relativeScore e β U y, e i⟫ ^ 2 ∂p.meas := by
  have hε := ε.2
  have hψ := (memLp_relativeScore (e := e) (β := β) h p).inner_const (𝕜 := ℝ) (e i)
  have hL : MemLp (fun y => ρ i * ⟪y, e i⟫ - ⟪condMean ε p q y, e i⟫ + ε.1 / 2 * ⟪relativeScore e β U y, e i⟫) 2 p.meas :=
    (((p.memLp_id.inner_const (e i)).const_mul _).sub (memLp_inner_condMean ε p q (e i))).add (hψ.const_mul _)
  have e1 (y : E d) : crossM ε q p U (e i) (β i) (ρ i) y =
      (ρ i * ⟪y, e i⟫ - ⟪condMean ε p q y, e i⟫ + ε.1 / 2 * ⟪relativeScore e β U y, e i⟫) +
        ε.1 / 2 * ⟪relativeScore e β U y, e i⟫ := by
    rw [crossM, inner_relativeScore]; ring
  have hM : MemLp (crossM ε q p U (e i) (β i) (ρ i)) 2 p.meas := by
    rw [funext e1]; exact hL.add (hψ.const_mul _)
  have hc := isCoupling_optimalPlan ε q p
  have i1 : Integrable (fun z : E d × E d => crossM ε q p U (e i) (β i) (ρ i) z.2 ^ 2)
      (q.meas ⊗ₘ rowKernel ε p hd.measurable_right) := by
    rw [← hd.optimalPlan_eq_compProd]
    exact (hM.comp_measurePreserving hc.measurePreserving_snd).integrable_sq
  have e2 : ∫ x, ∫ y, crossM ε q p U (e i) (β i) (ρ i) y ^ 2 ∂rowLaw ε p g x ∂q.meas =
      ∫ y, crossM ε q p U (e i) (β i) (ρ i) y ^ 2 ∂p.meas := by
    have h1 := Measure.integral_compProd i1
    rw [← hd.optimalPlan_eq_compProd, hc.integral_comp_snd hM.integrable_sq.aestronglyMeasurable] at h1
    exact h1.symm
  refine ⟨i1.integral_compProd, ?_⟩
  rw [e2, crossDefect_eq_integral _ _ _ _ _ (measurable_relativeScore h.contDiff), ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hL.integrable_sq.const_mul _) (hψ.integrable_sq.const_mul _)]
  refine integral_mono hM.integrable_sq ((hL.integrable_sq.const_mul _).add (hψ.integrable_sq.const_mul _)) fun y => ?_
  simp only [e1]
  nlinarith [sq_nonneg ((ρ i * ⟪y, e i⟫ - ⟪condMean ε p q y, e i⟫ + ε.1 / 2 * ⟪relativeScore e β U y, e i⟫) -
    ε.1 / 2 * ⟪relativeScore e β U y, e i⟫)]

/-- **(ng:localV)** and **(ng:localDV)** -/
theorem exists_local_bound (d : ℕ) (ε : Coeff) (ha : 0 < a) (M : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ gaussianSet (E d) a M, ∀ p ∈ gaussianSet (E d) a M, ∀ U, IsMatchedTarget ε p U →
      ∀ (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ), IsEigenbasis p e β → (∀ i, IsCorrelation ε (β i) (ρ i)) →
      let ψ := relativeScore e β U
      let J := ∫ y, ‖ψ y‖ ^ 2 ∂p.meas
      ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas ≤ C * (defect ε q p e ρ ψ + J) ∧
      ∀ R, 1 ≤ R → ∫ x in Metric.closedBall 0 R, hsSq (fderiv ℝ (velocity ε q p) x) ∂q.meas ≤
        C * (1 + R ^ 2) * (defect ε q p e ρ ψ + J) := by
  have hε := ε.2
  obtain ⟨C, hC, H⟩ := exists_inner_fderiv_velocity_sq_le d ε ha M
  obtain ⟨C₂, -, H₂⟩ := exists_divergence_bound (E d) ε ha M
  set n : ℝ := (Module.finrank ℝ (E d) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨(2 + n * C) * (2 + ε.1 ^ 2 / 2), by positivity, fun q hq p hp U h e β ρ he hρ => ?_⟩
  intro ψ J
  obtain ⟨f, g, hd⟩ := exists_isDualPair ε q p
  set A : Fin d → E d → ℝ := fun i x => ∫ w, midW ε q (e i) (ρ i) (midAt ε x w) ^ 2 ∂rowMid ε q x with hA
  set B : Fin d → E d → ℝ := fun i x => ∫ y, crossM ε q p U (e i) (β i) (ρ i) y ^ 2 ∂rowLaw ε p g x with hB
  have A0 (i x) : 0 ≤ A i x := integral_nonneg fun _ => sq_nonneg _
  have B0 (i x) : 0 ≤ B i x := integral_nonneg fun _ => sq_nonneg _
  have iA (i) : Integrable (A i) q.meas := (selfDefect_eq_rowMid ε q (e i) (ρ i)).1
  have iB (i) : Integrable (B i) q.meas := (integral_crossM_sq h hd i).1
  have hβ (i) : β i ≠ 0 := by have := (h.eigen_bounds he i).1; positivity
  set S : E d → ℝ := fun x => ∑ i, (A i x + B i x) with hS
  have iS : Integrable S q.meas := integrable_finsetSum _ fun i _ => (iA i).add (iB i)
  have S0 (x) : 0 ≤ S x := Finset.sum_nonneg fun i _ => add_nonneg (A0 i x) (B0 i x)
  have J0 : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have D0 : 0 ≤ defect ε q p e ρ ψ := defect_nonneg ε q p fun i => (hρ i).1.le
  have hint : ∫ x, S x ∂q.meas ≤ (2 + ε.1 ^ 2 / 2) * (defect ε q p e ρ ψ + J) := by
    have h1 : ∫ x, S x ∂q.meas ≤ 2 * defect ε q p e ρ ψ + ε.1 ^ 2 / 2 * J := by
      have eJ : J = ∑ i, ∫ y, ⟪ψ y, e i⟫ ^ 2 ∂p.meas := integral_norm_relativeScore_sq h
      have iAB (i : Fin d) : Integrable (fun x => A i x + B i x) q.meas := (iA i).add (iB i)
      have e0 : ∫ x, S x ∂q.meas = ∑ i, ∫ x, (A i x + B i x) ∂q.meas := integral_finsetSum _ fun i _ => iAB i
      rw [e0, eJ, defect, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_add (iA i) (iB i)]
      have k1 := (integral_crossM_sq (e := e) (β := β) (ρ := ρ) h hd i).2
      have k2 := (selfDefect_eq_rowMid ε q (e i) (ρ i)).2
      have k3 : ∫ x, A i x ∂q.meas = ρ i * selfDefect ε q (e i) (ρ i) := by
        rw [k2, ← mul_assoc, mul_inv_cancel₀ (hρ i).1.ne', one_mul]
      have k4 := selfDefect_nonneg ε q (e i) (hρ i).1.le
      have k5 : ρ i * selfDefect ε q (e i) (ρ i) ≤ 2 * selfDefect ε q (e i) (ρ i) := by
        gcongr; linarith [(hρ i).2.1]
      rw [k3]
      linarith
    have : 0 ≤ ε.1 ^ 2 / 2 * defect ε q p e ρ ψ := by positivity
    linarith
  have hK : 0 ≤ (2 + ε.1 ^ 2 / 2) * (defect ε q p e ρ ψ + J) := by positivity
  have par (z : E d) : ‖z‖ ^ 2 = ∑ i, ⟪z, e i⟫ ^ 2 := by
    rw [← e.sum_sq_norm_inner_right z]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, fun R hR => ?_⟩
  · have k1 (x : E d) : ‖velocity ε q p x‖ ^ 2 ≤ 2 * S x := by
      rw [par, hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := inner_velocity_sq_le h hq hp ha hd x (e i) (hβ i) (hρ i)
      linarith
    calc _ ≤ ∫ x, 2 * S x ∂q.meas :=
          integral_mono ((memLp_velocity ε q p).integrable_norm_pow two_ne_zero) (iS.const_mul _) k1
      _ = 2 * ∫ x, S x ∂q.meas := integral_const_mul _ _
      _ ≤ 2 * ((2 + ε.1 ^ 2 / 2) * (defect ε q p e ρ ψ + J)) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ n * C * ((2 + ε.1 ^ 2 / 2) * (defect ε q p e ρ ψ + J)) := by positivity
          linarith
  · have k1 (x : E d) (hx : x ∈ Metric.closedBall (0 : E d) R) :
        hsSq (fderiv ℝ (velocity ε q p) x) ≤ n * C * (1 + R ^ 2) * S x := by
      have hx' : ‖x‖ ≤ R := by simpa using hx
      unfold hsSq
      calc _ ≤ ∑ _k : Fin (Module.finrank ℝ (E d)), C * (1 + R ^ 2) * S x := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [par, hS, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            refine (H q hq p hp U h f g hd (e i) (hβ i) (hρ i) x _).trans ?_
            rw [(stdOrthonormalBasis ℝ (E d)).norm_eq_one, one_pow, one_mul]
            have := add_nonneg (A0 i x) (B0 i x)
            gcongr
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have iH := (H₂ q hq p hp).2.2.2.1
    calc _ ≤ ∫ x in Metric.closedBall 0 R, n * C * (1 + R ^ 2) * S x ∂q.meas :=
          setIntegral_mono_on iH.integrableOn (iS.const_mul _).integrableOn Metric.isClosed_closedBall.measurableSet k1
      _ ≤ ∫ x, n * C * (1 + R ^ 2) * S x ∂q.meas :=
          setIntegral_le_integral (iS.const_mul _) (ae_of_all _ fun x => by have := S0 x; simp only [Pi.zero_apply]; positivity)
      _ = n * C * (1 + R ^ 2) * ∫ x, S x ∂q.meas := integral_const_mul _ _
      _ ≤ n * C * (1 + R ^ 2) * ((2 + ε.1 ^ 2 / 2) * (defect ε q p e ρ ψ + J)) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ 2 * (1 + R ^ 2) * ((2 + ε.1 ^ 2 / 2) * (defect ε q p e ρ ψ + J)) := by positivity
          linarith

end SGF
