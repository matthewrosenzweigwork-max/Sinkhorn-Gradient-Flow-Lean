module
public import SinkhornGradientFlow.Independent.EndSetup
import SinkhornGradientFlow.Flow.TwoPass
import SinkhornGradientFlow.Flow.LabelCurve
import SinkhornGradientFlow.Flow.JointClass
import SinkhornGradientFlow.Flow.VelocityLaw
import SinkhornGradientFlow.Flow.PathResidual
import SinkhornGradientFlow.Flow.ClipVelocity
import SinkhornGradientFlow.Flow.ReferenceTarget
import SinkhornGradientFlow.Flow.EndNumbers
import SinkhornGradientFlow.Flow.EndClip

/-! # The comparison estimate (ng:eq:comparison), l. 18361–18378 and 18380–18442 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

theorem hasDerivAt_joint {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {x : ℝ → EuclideanSpace ℝ ι₁} {y : ℝ → EuclideanSpace ℝ ι₂} {x' : EuclideanSpace ℝ ι₁}
    {y' : EuclideanSpace ℝ ι₂} {s : ℝ} (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (c : ℝ) :
    HasDerivAt (fun s => joint (x s) (y s) c) (joint x' y' 0) s := by
  set F₁ : EuclideanSpace ℝ ι₁ →ₗ[ℝ] Joint ι₁ ι₂ :=
    { toFun := fun u => joint u 0 0
      map_add' := fun u v => by ext i; rcases i with (i | i) | i; exacts [rfl, (add_zero (0 : ℝ)).symm, (add_zero (0 : ℝ)).symm]
      map_smul' := fun a u => by rw [RingHom.id_apply, smul_joint, mul_zero, smul_zero] }
  set F₂ : EuclideanSpace ℝ ι₂ →ₗ[ℝ] Joint ι₁ ι₂ :=
    { toFun := fun u => joint 0 u 0
      map_add' := fun u v => by ext i; rcases i with (i | i) | i; exacts [(add_zero (0 : ℝ)).symm, rfl, (add_zero (0 : ℝ)).symm]
      map_smul' := fun a u => by rw [RingHom.id_apply, smul_joint, mul_zero, smul_zero] }
  have h := ((F₁.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hx).add (F₂.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hy)).add_const (joint 0 0 c)
  have e : ∀ (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) (c : ℝ), joint u v c = joint u 0 0 + joint 0 v 0 + joint 0 0 c := fun u v c => by
    ext i; rcases i with (i | i) | i
    · change u i = u i + 0 + 0; ring
    · change v i = 0 + v i + 0; ring
    · change c = 0 + 0 + c; ring
  have e' : joint x' y' 0 = F₁.toContinuousLinearMap x' + F₂.toContinuousLinearMap y' := by
    rw [e x' y' 0, show joint (0 : EuclideanSpace ℝ ι₁) (0 : EuclideanSpace ℝ ι₂) 0 = 0 by ext i; rcases i with (i | i) | i <;> rfl, add_zero]; rfl
  rw [e', show (fun s => joint (x s) (y s) c) = _ from funext fun s => e (x s) (y s) c]
  exact h

theorem norm_Lp_le_of_ae {V Ω : Type*} [NormedAddCommGroup V] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Lp V 2 P} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ w ∂P, ‖F w‖ ≤ C) : ‖F‖ ≤ C := (Lp.norm_le_of_ae_bound hC h).trans_eq (by simp [measureUnivNNReal])

theorem polylog_real_le {K Λ t : ℝ} (hL : 0 ≤ cutL Λ t) : K * (1 + cutL Λ t) ^ K ≤ |K| * (1 + cutL Λ t) ^ |K| :=
  mul_le_mul (le_abs_self K) (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self K)) (Real.rpow_nonneg (by linarith) _) (abs_nonneg K)

theorem abs_le_polylog (K : ℝ) {Λ t : ℝ} (hL : 0 ≤ cutL Λ t) : |K| ≤ |K| * (1 + cutL Λ t) ^ |K| :=
  le_mul_of_one_le_right (abs_nonneg K) (Real.one_le_rpow (by linarith) (abs_nonneg K))

theorem cutL_one (t : ℝ) : cutL 1 t = √(Real.log (1 / t)) := one_mul _

variable {J e e' : ℕ} [NeZero J]

theorem Setup.isStronglyLogConcave (D : Setup J e e') {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) : IsStronglyLogConcave 0.91 (D.p t) :=
  (D.target t ht).isStronglyLogConcave (by norm_num)

theorem lawOf_path (D : Setup J e e') {Z : ℝ → Fin D.S.n → Blk J e} {Z' : ℝ → Fin D.S'.n → Blk J e'} {L τ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lab : Ω → (Fin D.S.n × Fin D.S'.n) × ℝ} (hlab : HasLaw lab (labelMeasure D.B D.S D.S') P)
    {R : Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P} (hR : R =ᵐ[P] fun w => D.path Z Z' L τ (lab w)) :
    (lawOf R).meas = (labelMeasure D.B D.S D.S').map (D.path Z Z' L τ) := by
  have hm : Measurable (D.path Z Z' L τ) := measurable_joint_labels (Z τ) (Z' τ) L
  rw [lawOf_meas, Measure.map_congr hR, ← hlab.map_eq, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hlab.aemeasurable]
  rfl

theorem eventually_const_le (K : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), |K| ≤ Real.exp (δ * Real.log (1 / t)) := by
  filter_upwards [eventually_polylog_le K zero_le_one hδ] with t h
  exact (abs_le_polylog K (cutL_nonneg zero_le_one)).trans h

theorem eventually_linear_le {K : ℝ} (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), K * Real.log (1 / t) ≤ Real.exp (δ * Real.log (1 / t)) := by
  filter_upwards [eventually_polylog_le K zero_le_one hδ, eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds one_pos), self_mem_nhdsWithin] with t h ht1 h0
  have hx : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div h0).2 ht1)
  refine le_trans ?_ h
  rw [abs_of_pos (by linarith), cutL_one]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hs0 := Real.sqrt_nonneg (Real.log (1 / t))
  calc Real.log (1 / t) = √(Real.log (1 / t)) ^ 2 := (Real.sq_sqrt hx).symm
    _ ≤ (1 + √(Real.log (1 / t))) ^ 2 := pow_le_pow_left₀ hs0 (by linarith) 2
    _ = (1 + √(Real.log (1 / t))) ^ (2 : ℝ) := (Real.rpow_two _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hK

/-- the estimate `t^28` of (ng:eq:comparison), in the time `s = τ + A` -/
theorem comparison_all (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) (K : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ Z Z', D.OrbitPair K t ε Z Z' → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (lab : Ω → (Fin D.S.n × Fin D.S'.n) × ℝ), HasLaw lab (labelMeasure D.B D.S D.S') P →
      ∀ X : ℝ → Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P,
        IsCharacteristicCurve (fun _ => ε) (D.p t) X →
        (X 0 =ᵐ[P] fun w => D.path Z Z' (cutL Λ t) (-timeA t) (lab w)) →
        ∀ s ∈ Icc 0 (5016 * Real.log (1 / t)), ∀ᵐ w ∂P, ‖X (ε.1 * s) w - D.path Z Z' (cutL Λ t) (s - 5000 * Real.log (1 / t)) (lab w)‖ ≤ t ^ 28 := by
  obtain ⟨a, C₁, ha, HR⟩ := D.exists_reference
  obtain ⟨Kr, HP⟩ := path_residual D hΛ K
  obtain ⟨C, HT⟩ := exists_transfer_rows (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 5 ha C₁
  obtain ⟨K₂, HL⟩ := velocity_law_lipschitz ((((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e'))) ⊕ Unit) (3 * Λ) a C₁ ha
  have h05 : (0 : ℝ) < 0.05 := by norm_num
  have hΛ0 : 0 < Λ := by linarith
  filter_upwards [HP, HL, eventually_polylog_le Kr hΛ0.le h05, eventually_polylog_le K₂ zero_le_one h05, eventually_const_le C h05,
    eventually_const_le 4 h05, eventually_linear_le (K := 5016) (by norm_num) h05, eventually_le_cutL hΛ0 (2 * D.size K), eventually_sqrt_mul_cutL_le Λ,
    self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds one_pos), eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds D.time_pos)]
    with t HP HL w1 w2 w3 w4 w5 hcut hsqrt h0 ht1 htt ε hε Z Z' hO Ω _ P _ lab hlab X hX hX0
  have h0 : 0 < t := h0
  have ht1 : t ≤ 1 := ht1
  have ht : t ∈ Ioo 0 D.t₁ := ⟨h0, htt⟩
  obtain ⟨-, -, -, -, -, gt, -, -⟩ := HR t ht
  have hsz := D.size_pos K
  set L := cutL Λ t with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL : 0 ≤ L := by linarith
  have hx : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div h0).2 ht1)
  have hs1 : 0 ≤ cutL 1 t := cutL_nonneg zero_le_one
  have hεx : ε.1 = Real.exp (Real.log (1 / t)) := by rw [Real.exp_log (by positivity), hε, one_div]
  have hpow : ∀ n : ℕ, t ^ n = Real.exp (-n * Real.log (1 / t)) := fun n => by rw [← exp_neg_mul_log h0, neg_mul]
  have hhalf : t ^ (-(1 / 4) : ℝ) = Real.exp (Real.log (1 / t) / 4) := by
    rw [Real.rpow_def_of_pos h0, show Real.log (1 / t) = -Real.log t by rw [one_div, Real.log_inv]]; congr 1; ring
  have hsq0 : 0 < √t := Real.sqrt_pos.2 h0
  have hhalf2 : t ^ (-(1 / 2) : ℝ) = (√t)⁻¹ := by rw [Real.rpow_neg h0.le, Real.sqrt_eq_rpow]
  have hLt : L ≤ (√t)⁻¹ := by rw [← one_div, le_div_iff₀ hsq0, mul_comm]; exact hsqrt
  obtain ⟨q₁, -, hd₁⟩ := hO.orbit₁
  obtain ⟨q₂, -, hd₂⟩ := hO.orbit₂
  have dZ : ∀ τ i, HasDerivAt (fun s => Z s i) (deriv (fun s => Z s i) τ) τ := fun τ i => (hd₁ τ i).differentiableAt.hasDerivAt
  have dZ' : ∀ τ j, HasDerivAt (fun s => Z' s j) (deriv (fun s => Z' s j) τ) τ := fun τ j => (hd₂ τ j).differentiableAt.hasDerivAt
  obtain ⟨R, R', eR, eR', dR⟩ := exists_label_curve hlab.aemeasurable hL (dZ := fun τ i => deriv (fun s => Z s i) τ) (dZ' := fun τ j => deriv (fun s => Z' s j) τ) dZ dZ'
  have hclip : ∀ g, clip L g ∈ Icc (-L) L := fun g => abs_le.1 (abs_clip_le hL g)
  have hrb : ∀ τ w, ‖D.path Z Z' L τ w‖ ≤ 2 * L := fun τ w => by
    refine (norm_joint_le _ _ _).trans ?_
    linarith [((hO.bounds τ).1 w.1.1).1, ((hO.bounds τ).2 w.1.2).1, abs_clip_le hL w.2]
  have hRb : ∀ τ, ∀ᵐ w ∂P, ‖R τ w‖ ≤ 2 * L := fun τ => by filter_upwards [eR τ] with w e; rw [e]; exact hrb τ (lab w)
  set β := |Kr| * t ^ 47 * (1 + L) ^ |Kr| with hβ
  have key := two_pass (D.isStronglyLogConcave ht) hX dR (r := fun w τ => D.path Z Z' L τ (lab w))
    (r' := fun w τ => joint (deriv (fun s => Z s (lab w).1.1) τ) (deriv (fun s => Z' s (lab w).1.2) τ) 0)
    (fun w s => hasDerivAt_joint (dZ s _) (dZ' s _) _) eR eR' (x := Real.log (1 / t)) (β := β) (Q := |K₂| * (1 + cutL 1 t) ^ |K₂|) (C := |C|) (T := 5016 * Real.log (1 / t))
    hεx hx ?_ rfl ?_ (by positivity) ?_ (by positivity) w2 (abs_nonneg C) w3 ?_ (fun τ w => ?_) (fun s hs hXR w => ?_) (fun s hs hXR w => ?_)
  · intro s hs
    filter_upwards [key s hs] with w hw
    exact hw.trans_eq (by rw [hpow 28]; norm_num)
  · rwa [abs_of_pos (by norm_num : (0 : ℝ) < 4)] at w4
  · exact w5
  · rw [hβ, hpow 47]
    push_cast
    calc _ = (|Kr| * (1 + L) ^ |Kr|) * Real.exp (-47 * Real.log (1 / t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right w1 (Real.exp_pos _).le
  · refine Lp.ext (hX0.trans ?_)
    have := eR (-(5000 * Real.log (1 / t)))
    exact this.symm
  · have h1 := HP ε hε Z Z' hO τ (lawOf (R τ)) (lawOf_path D hlab (eR τ)) (lab w).1.1 (lab w).1.2 (clip L (lab w).2) (hclip _)
    refine h1.trans ?_
    rw [hpow 20000]
    push_cast
    have h3 : 0 ≤ min 1 (Real.exp (47 * 0.98 * τ)) := le_min zero_le_one (Real.exp_pos _).le
    have h4 : 0 ≤ t ^ 47 := by positivity
    have h5 := polylog_real_le (K := Kr) hL
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ h3)
    calc Kr * t ^ 47 * (1 + L) ^ Kr = t ^ 47 * (Kr * (1 + L) ^ Kr) := by ring
      _ ≤ t ^ 47 * (|Kr| * (1 + L) ^ |Kr|) := mul_le_mul_of_nonneg_left h5 h4
      _ = _ := by rw [hβ]; ring
  · set τ := s - 5000 * Real.log (1 / t)
    have nR : ‖R τ‖ ≤ 2 * L := norm_Lp_le_of_ae (by positivity) (hRb τ)
    have nX : ‖X (ε.1 * s)‖ ≤ 2 * L + 1 := by
      calc _ = ‖R τ + (X (ε.1 * s) - R τ)‖ := by rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add nR hXR)
    have h1 := (HT t L ε h0 ht1 hsqrt hε (D.p t) (D.p t) gt gt Ω P (X (ε.1 * s)) (R τ) (by rw [hhalf2]; linarith) (D.path Z Z' L τ (lab w)) (hrb _ _)).1
    rw [dist_self, add_zero, hhalf] at h1
    refine h1.trans ?_
    gcongr
    exact le_abs_self C
  · set τ := s - 5000 * Real.log (1 / t)
    have e3 : 3 * Λ * √(Real.log (1 / t)) = 3 * L := by rw [hLdef, cutL]; ring
    have h1 := HL ε hε (D.p t) gt Ω P (X (ε.1 * s)) (R τ) (by
        rw [e3]
        filter_upwards [hXR] with w hw
        calc ‖X (ε.1 * s) w‖ = ‖D.path Z Z' L τ (lab w) + (X (ε.1 * s) w - D.path Z Z' L τ (lab w))‖ := by rw [add_sub_cancel]
          _ ≤ 2 * L + 1 := (norm_add_le _ _).trans (add_le_add (hrb _ _) hw)
          _ ≤ _ := by linarith)
      (by rw [e3]; filter_upwards [hRb τ] with w hw; linarith) (D.path Z Z' L τ (lab w)) (by rw [e3]; linarith [hrb τ (lab w)])
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← hεx, hε]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← cutL_one t]
    exact polylog_real_le hs1

/-- **l. 18361–18378 and 18380–18442, (ng:eq:comparison)**: the exact solution `X^b` for `p_t` that starts
at `R(-A)`, in the scaled time `τ = t u - A`, stays within `t^28` of `R` on `[-A, D]` and is within `t^27` of
`(z_*, G_L)` at `τ = D` -/
theorem comparison (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) (K : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ Z Z', D.OrbitPair K t ε Z Z' → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (lab : Ω → (Fin D.S.n × Fin D.S'.n) × ℝ), HasLaw lab (labelMeasure D.B D.S D.S') P →
      ∀ X : ℝ → Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P,
        IsCharacteristicCurve (fun _ => ε) (D.p t) X →
        (X 0 =ᵐ[P] fun w => D.path Z Z' (cutL Λ t) (-timeA t) (lab w)) →
        (∀ τ ∈ Icc (-timeA t) (timeD t),
          eLpNorm (fun w => X ((τ + timeA t) / t) w - D.path Z Z' (cutL Λ t) τ (lab w)) ⊤ P ≤ ENNReal.ofReal (t ^ 28)) ∧
        eLpNorm (fun w => X ((timeD t + timeA t) / t) w - D.goal (cutL Λ t) (lab w)) ⊤ P ≤ ENNReal.ofReal (t ^ 27) := by
  filter_upwards [comparison_all D hΛ K, eventually_const_mul_pow_le (1 + 2 * max K 1) (show 27 < 28 by norm_num), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds one_pos)] with t H hc h0 ht1 ε hε Z Z' hO Ω _ P _ lab hlab X hX hX0
  have h0 : 0 < t := h0
  have ht1 : t ≤ 1 := ht1
  have hx : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div h0).2 ht1)
  have key : ∀ τ ∈ Icc (-timeA t) (timeD t), ∀ᵐ w ∂P, ‖X ((τ + timeA t) / t) w - D.path Z Z' (cutL Λ t) τ (lab w)‖ ≤ t ^ 28 := fun τ hτ => by
    have h1 := H ε hε Z Z' hO Ω P lab hlab X hX hX0 (τ + timeA t) ⟨by linarith [hτ.1], by have := hτ.2; simp only [timeA, timeD] at this ⊢; linarith⟩
    rw [hε, show τ + timeA t - 5000 * Real.log (1 / t) = τ by simp only [timeA]; ring, inv_mul_eq_div] at h1
    exact h1
  have m1 : ∀ τ, AEStronglyMeasurable (fun w => D.path Z Z' (cutL Λ t) τ (lab w)) P := fun τ =>
    ((measurable_joint_labels (Z τ) (Z' τ) (cutL Λ t)).comp_aemeasurable hlab.aemeasurable).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun w => D.goal (cutL Λ t) (lab w)) P :=
    ((measurable_joint_labels D.S.x D.S'.x (cutL Λ t)).comp_aemeasurable hlab.aemeasurable).aestronglyMeasurable
  refine ⟨fun τ hτ => ?_, ?_⟩
  · rw [eLpNorm_exponent_top (f := fun w => X ((τ + timeA t) / t) w - D.path Z Z' (cutL Λ t) τ (lab w)) ((Lp.aestronglyMeasurable _).sub (m1 τ))]; exact eLpNormEssSup_le_of_ae_bound (key τ hτ)
  · rw [eLpNorm_exponent_top (f := fun w => X ((timeD t + timeA t) / t) w - D.goal (cutL Λ t) (lab w)) ((Lp.aestronglyMeasurable _).sub m2)]
    refine eLpNormEssSup_le_of_ae_bound ?_
    have hD0 : 0 ≤ timeD t := by simp only [timeD]; positivity
    filter_upwards [key (timeD t) ⟨by simp only [timeA, timeD] at *; linarith, le_rfl⟩] with w hw
    have hexp : Real.exp (-1.85 * timeD t) ≤ t ^ 28 := by
      rw [← exp_neg_mul_log h0]; refine Real.exp_le_exp.2 ?_
      simp only [timeD]; push_cast; linarith
    have hKe : ∀ {y : ℝ}, y ≤ K * Real.exp (-1.85 * timeD t) → y ≤ max K 1 * t ^ 28 := fun hy =>
      hy.trans ((mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left hexp (zero_le_one.trans (le_max_right _ _))))
    have h2 : ‖D.path Z Z' (cutL Λ t) (timeD t) (lab w) - D.goal (cutL Λ t) (lab w)‖ ≤ max K 1 * t ^ 28 + max K 1 * t ^ 28 := by
      rw [Setup.path, Setup.goal, joint_sub, sub_self]
      refine (norm_joint_le _ _ _).trans ?_
      rw [abs_zero, add_zero]
      exact add_le_add (hKe (hO.ends₁ _ hD0 _).2) (hKe (hO.ends₂ _ hD0 _).2)
    calc _ = ‖(X ((timeD t + timeA t) / t) w - D.path Z Z' (cutL Λ t) (timeD t) (lab w)) + (D.path Z Z' (cutL Λ t) (timeD t) (lab w) - D.goal (cutL Λ t) (lab w))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ t ^ 28 + (max K 1 * t ^ 28 + max K 1 * t ^ 28) := (norm_add_le _ _).trans (add_le_add hw h2)
      _ = (1 + 2 * max K 1) * t ^ 28 := by ring
      _ ≤ _ := hc

end SGF.EndText
