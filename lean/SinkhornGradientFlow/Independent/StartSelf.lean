module

public import SinkhornGradientFlow.Independent.StartSelfC
public import SinkhornGradientFlow.Independent.StartPlanC
public import SinkhornGradientFlow.Independent.StartPerturbB
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Plans.DualPair

/-! # Proof of Lemma C.10: the rows of the self plan (lines 17131 to 17149) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

/-- **l. 17131–17149**: the rows of the self plan -/
theorem self_rows (ι : Type) [Fintype ι] {B : ℝ} (hB : 0 < B) : ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ (t w δ : ℝ), 0 < t → t ≤ 1 → w ∈ Ioo 0 B →
    δ ≤ δ₀ → ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ (v : ℝ → EuclideanSpace ℝ ι) (q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))), Measurable v →
      (∀ u, ‖v u‖ ≤ δ) → q.meas = (gaussianReal 0 1).map (pathAt v w) →
      √(∫ u, ‖firstPart (condMean ε q q (pathAt v w u)) - mehler (corrF (t * w ^ 2)) v u‖ ^ 2 ∂gaussianReal 0 1) ≤
          C * t * δ ^ 3 ∧
        √(∫ u, (lastPart (condMean ε q q (pathAt v w u)) - w * corrF (t * w ^ 2) * u) ^ 2 ∂gaussianReal 0 1) ≤
          C * w * t * δ ^ 2 := by
  refine ⟨2, 1, one_pos, fun t w δ ht t1 hw hδ ε hε v q mv bv hq => ?_⟩
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (bv 0)
  have w0 : 0 < w := hw.1
  have mX : Measurable (pathAt v w) := measurable_pathAt mv w
  have pX : MeasurePreserving (pathAt v w) (gaussianReal 0 1) q.meas := ⟨mX, hq.symm⟩
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q q
  obtain ⟨d, hd⟩ : ∃ d, d = corrF (t * w ^ 2) := ⟨_, rfl⟩
  rw [← hd]
  have d1 : d ^ 2 < 1 := hd ▸ corrF_sq _
  have p1 := one_sub_sq_pos d1
  have dq : d / (1 - d ^ 2) = t * w ^ 2 := hd ▸ corrF_eq _
  obtain ⟨a, ha⟩ : ∃ a : ℝ × ℝ → ℝ, a = fun z => Real.exp (labelExp ε f g (pathAt v w) (pathAt v w) z) :=
    ⟨_, rfl⟩
  have a0 : ∀ z, 0 < a z := fun z => by rw [ha]; exact Real.exp_pos _
  have ma : Measurable a := ha ▸ (h.measurable_label mX mX).exp
  have c1 : IsCoupling (((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity fun z => ENNReal.ofReal (a z))
      (gaussianReal 0 1) (gaussianReal 0 1) := by
    rw [ha]
    exact h.isCoupling_label pX pX
  have c0 : IsCoupling (((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity fun z =>
      ENNReal.ofReal (gk d z.1 z.2)) (gaussianReal 0 1) (gaussianReal 0 1) :=
    isCoupling_withDensity_prod (measurable_gk d).ennreal_ofReal (fun u => lintegral_gk d1 u) fun z => by
      rw [show (fun u => ENNReal.ofReal (gk d (u, z).1 (u, z).2)) = fun u => ENNReal.ofReal (gk d z u) from
        funext fun u => by rw [gk_symm]]
      exact lintegral_gk d1 z
  obtain ⟨I, hI⟩ : ∃ I : ℝ × ℝ → ℝ, I = fun z => t * ⟪v z.1, v z.2⟫ := ⟨_, rfl⟩
  have mI : Measurable I := hI ▸ ((mv.comp measurable_fst).inner (mv.comp measurable_snd)).const_mul t
  have Ib : ∀ z, |I z| ≤ t * δ ^ 2 := fun z => by
    rw [hI]
    dsimp only
    rw [abs_mul, abs_of_pos ht, sq]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (bv _) (bv _) (norm_nonneg _) δ0)) ht.le
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun u => d ^ 2 * u ^ 2 / (2 * (1 - d ^ 2)) + Real.log (√(1 - d ^ 2)) / 2 :=
    ⟨_, rfl⟩
  have sq_int : Integrable (fun u : ℝ => u ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top) : MemLp id 2 (gaussianReal 0 1)).integrable_sq
  have iK : Integrable K (gaussianReal 0 1) := by
    rw [hK]
    exact ((sq_int.const_mul _).div_const _).add (integrable_const _)
  have iF : Integrable (fun u => K u - t * f (pathAt v w u)) (gaussianReal 0 1) :=
    iK.sub ((pX.integrable_comp_of_integrable h.integrable.1).const_mul t)
  have iG : Integrable (fun u => K u - t * g (pathAt v w u)) (gaussianReal 0 1) :=
    iK.sub ((pX.integrable_comp_of_integrable h.integrable.2).const_mul t)
  have split : ∀ z : ℝ × ℝ, Real.log (a z) - Real.log (gk d z.1 z.2)
      = I z + (K z.1 - t * f (pathAt v w z.1)) + (K z.2 - t * g (pathAt v w z.2)) := fun z => by
    have e1 : Real.log (a z) = t * (⟪v z.1, v z.2⟫ + w * z.1 * (w * z.2)) - t * f (pathAt v w z.1)
        - t * g (pathAt v w z.2) := by
      rw [ha]
      dsimp only
      rw [Real.log_exp]
      unfold labelExp
      rw [hε, div_inv_eq_mul]
      have q : ⟪pathAt v w z.1, pathAt v w z.2⟫ = ⟪v z.1, v z.2⟫ + w * z.1 * (w * z.2) := by
        unfold pathAt
        rw [inner_split, firstPart_withLast, firstPart_withLast, lastPart_withLast, lastPart_withLast]
      rw [q]
      ring
    have e2 : Real.log (gk d z.1 z.2) = -Real.log (√(1 - d ^ 2))
        + (t * w ^ 2 * z.1 * z.2 - d ^ 2 * (z.1 ^ 2 + z.2 ^ 2) / (2 * (1 - d ^ 2))) := by
      unfold gk
      rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 p1).ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp, ← dq]
      congr 1
      field_simp
    rw [hI, hK]
    dsimp only
    rw [e1, e2]
    ring
  have u0 : 0 ≤ t * δ ^ 2 := by positivity
  obtain ⟨iD, Db, ac, kl⟩ := sym_entropy_le a0 (fun z : ℝ × ℝ => gk_pos d1 z.1 z.2) ma (measurable_gk d) c1 c0 mI
    (K := t * δ ^ 2) u0 Ib iF iG split
  have D0 : 0 ≤ ∫ z, (a z - gk d z.1 z.2) * (Real.log (a z) - Real.log (gk d z.1 z.2))
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := integral_nonneg fun z => by
    have k := four_sq_le_mul_log (Real.sqrt_pos.2 (a0 z)) (Real.sqrt_pos.2 (gk_pos d1 z.1 z.2))
    rw [Real.sq_sqrt (a0 z).le, Real.sq_sqrt (gk_pos d1 z.1 z.2).le] at k
    exact le_trans (by positivity) k
  have r1 := first_row mv bv a0 ma d1 c1 iD
  have r2 := gauss_rows a0 ma d1 c1 c0 ac D0 kl
  have cm := self_cm h mv hq ha
  constructor
  · have le : ∫ u, ‖firstPart (condMean ε q q (pathAt v w u)) - mehler d v u‖ ^ 2 ∂gaussianReal 0 1
        ≤ (t * δ ^ 3) ^ 2 := by
      have e : ∫ u, ‖firstPart (condMean ε q q (pathAt v w u)) - mehler d v u‖ ^ 2 ∂gaussianReal 0 1
          = ∫ u, ‖∫ z, a (u, z) • v z ∂gaussianReal 0 1 - mehler d v u‖ ^ 2 ∂gaussianReal 0 1 :=
        integral_congr_ae (by
          filter_upwards [cm] with u hu
          rw [hu.1])
      rw [e]
      refine r1.trans ((mul_le_mul_of_nonneg_left Db (sq_nonneg δ)).trans_eq ?_)
      ring
    have z : 0 ≤ t * δ ^ 3 := by positivity
    refine (Real.sqrt_le_sqrt le).trans ?_
    rw [Real.sqrt_sq z, mul_assoc]
    linarith
  · have eq : ∫ u, (lastPart (condMean ε q q (pathAt v w u)) - w * d * u) ^ 2 ∂gaussianReal 0 1
        = w ^ 2 * ∫ u, (∫ z, a (u, z) * z ∂gaussianReal 0 1 - d * u) ^ 2 ∂gaussianReal 0 1 := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [cm] with u hu
      rw [hu.2]
      ring
    have le2 := r2.trans (mul_le_mul_of_nonneg_left Db zero_le_two)
    have z : 0 ≤ 2 * w * t * δ ^ 2 := by
      have := w0.le
      positivity
    rw [eq]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left le2 (sq_nonneg w))).trans ?_
    rw [Real.sqrt_le_left z]
    have p : 0 ≤ (w * (t * δ ^ 2)) ^ 2 := sq_nonneg _
    linear_combination 2 * p

end SGF.StartText
