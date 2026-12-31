module

public import SinkhornGradientFlow.Independent.StartPlanC
public import SinkhornGradientFlow.Independent.StartPlanD
public import SinkhornGradientFlow.Independent.StartRowMeans
public import SinkhornGradientFlow.Independent.StartTilted
public import SinkhornGradientFlow.Independent.StartSelf
public import SinkhornGradientFlow.Independent.StartSubGauss

/-! # Proof of Lemma C.10, (ng:eq:start-response): the linear response at the approximate trajectory
(lines 17025 to 17149) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- the rows of a plan with second marginal `p'` that reproduces the conditional mean on bounded tests -/
lemma ae_condKernel_mean {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {π : Measure (ℝ × V)} [IsFiniteMeasure π] (h1 : π.map Prod.fst = gaussianReal 0 1)
    (i : Integrable (fun s => s.2) π) {N : ℝ → V} (iN : Integrable N (gaussianReal 0 1))
    (row : ∀ g : ℝ → ℝ, Measurable g → (∃ K, ∀ u, |g u| ≤ K) → ∫ s, g s.1 • s.2 ∂π = ∫ u, g u • N u ∂gaussianReal 0 1) :
    ∀ᵐ u ∂gaussianReal 0 1, ∫ z, z ∂π.condKernel u = N u := by
  have f1 : π.fst = gaussianReal 0 1 := h1
  set M : ℝ → V := fun u => ∫ z, z ∂π.condKernel u with hM
  have iM : Integrable M (gaussianReal 0 1) := by
    rw [← f1]
    exact i.integral_condKernel
  refine Integrable.ae_eq_of_forall_setIntegral_eq M N iM iN fun s ms _ => ?_
  have mg : Measurable (s.indicator fun _ : ℝ => (1 : ℝ)) := measurable_const.indicator ms
  have r := row _ mg ⟨1, fun u => by
    by_cases hu : u ∈ s <;> simp [hu]⟩
  have e1 : ∀ F : ℝ → V, ∫ u, (s.indicator fun _ : ℝ => (1 : ℝ)) u • F u ∂gaussianReal 0 1
      = ∫ u in s, F u ∂gaussianReal 0 1 := fun F => by
    rw [← integral_indicator ms]
    exact integral_congr_ae (.of_forall fun u => by
      by_cases hu : u ∈ s <;> simp [hu])
  have j : Integrable (fun x : ℝ × V => (s.indicator fun _ : ℝ => (1 : ℝ)) x.1 • x.2) π := by
    have mg' : Measurable fun x : ℝ × V => (s.indicator fun _ : ℝ => (1 : ℝ)) x.1 := mg.comp measurable_fst
    refine i.bdd_smul 1 mg'.aestronglyMeasurable (.of_forall fun x => ?_)
    by_cases hu : x.1 ∈ s <;> simp [hu]
  have d := Measure.integral_condKernel j
  rw [e1] at r
  rw [← e1, ← r, ← d, f1]
  refine integral_congr_ae (.of_forall fun u => ?_)
  change (s.indicator fun _ : ℝ => (1 : ℝ)) u • M u = ∫ z, (s.indicator fun _ : ℝ => (1 : ℝ)) u • z ∂π.condKernel u
  rw [integral_smul]

/-- **l. 17025–17037, (ng:eq:start-response)**: the linear response at `X = (v(U), wU)`, uniformly in `t`, in `w ∈ (0,B)`, in
`v` and in `m`; `𝒜 v = b(I - M_{c²})v - t⁻¹ M_d v`, `b = 1 - θ₀t^30`, `c = f(twB)`, `d = f(tw²)` -/
theorem start_response {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀) :
    ∃ C t₀ δ₀ κ₀ : ℝ, 0 < t₀ ∧ 0 < δ₀ ∧ 0 < κ₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (p p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ m, IsProfile m κ₀ → HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) →
      ∀ M, (∀ x, ‖m x‖ ≤ M) → ∀ w ∈ Ioo 0 B, ∀ v : ℝ → EuclideanSpace ℝ ι, Measurable v → ∀ δ ≤ δ₀, (∀ u, ‖v u‖ ≤ δ) →
      ∀ q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), q.meas = (gaussianReal 0 1).map (fun u => withLast (v u) (w * u)) →
        let c := corrF (t * w * B)
        let d := corrF (t * w ^ 2)
        √(∫ u, ‖t⁻¹ • velocity ε q p' (withLast (v u) (w * u)) -
            withLast ((1 - θ₀ * t ^ 30) • (v u - mehler (c ^ 2) v u) - t⁻¹ • mehler d v u + t⁻¹ • mehler c m u)
              (t⁻¹ * (B * c - w * d) * u)‖ ^ 2 ∂gaussianReal 0 1) ≤ C * (δ ^ (3 / 2 : ℝ) + δ * M) := by
  obtain ⟨C₁, α, δ₁, κ₁, α0, δ10, κ10, T1⟩ := tilted_rows (ι := ι) (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  obtain ⟨C₂, δ₂, κ₂, δ20, κ20, T2⟩ := trial_plan (ι := ι) (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  obtain ⟨C₃, δ₃, δ30, T3⟩ := self_rows ι hB
  obtain ⟨κ₃, κ30, T4⟩ := lifted_plan (ι := ι) (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  set K₁ : ℝ := max C₁ 1 with hK₁
  have K11 : 1 ≤ K₁ := le_max_right _ _
  set β : ℝ := α / max 1 (B ^ 2) with hβ
  have mB : 0 < max 1 (B ^ 2) := lt_max_of_lt_left one_pos
  have β0 : 0 < β := div_pos α0 mB
  set C₄ : ℝ := (1 + 4 * Real.log K₁ + 2 * K₁) / β with hC₄
  have C40 : 0 < C₄ := by
    have := Real.log_nonneg K11
    exact div_pos (by linarith) β0
  set C₅ : ℝ := max C₁ 0 with hC₅
  set C₆ : ℝ := max C₂ 0 with hC₆
  set Q : ℝ := 2 * (8 * C₄ * C₆ + 2 * (1 + B) ^ 2 * C₅ ^ 2 + C₃ ^ 2 * (1 + B ^ 2)) with hQ
  have Q0 : 0 ≤ Q := by
    have : 0 ≤ C₆ := le_max_right _ _
    positivity
  refine ⟨√Q, 1, min (min δ₁ δ₂) (min δ₃ 1), min (min κ₁ κ₂) κ₃, one_pos, lt_min (lt_min δ10 δ20) (lt_min δ30 one_pos),
    lt_min (lt_min κ10 κ20) κ30, fun t ht t1 ε hε p p' r hp m hm hd M hM w hw v mv δ hδ bv q hq => ?_⟩
  intro c d
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (bv 0)
  have d1' : δ ≤ 1 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have w0 : 0 < w := hw.1
  have mono : ∀ κ, min (min κ₁ κ₂) κ₃ ≤ κ → IsResponse B θ₀ c₀ K₀ t w δ κ M ε p p' q r m v := fun κ hκ =>
    { coeff := hε
      start := hp
      profile := ⟨hm.analytic, hm.even, hm.centered, fun k hk x => (hm.bound k hk x).trans hκ⟩
      density := hd
      bound := hM
      mem := hw
      meas := mv
      small := bv
      law := hq }
  have h1 := mono κ₁ ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := mono κ₂ ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := mono κ₃ (min_le_right _ _)
  have R1 := T1 t w δ M ht t1.le (hδ.trans ((min_le_left _ _).trans (min_le_left _ _))) ε p p' q r m v h1
  obtain ⟨xR, mxR, xRb, m1, m2, klR⟩ :=
    T2 t w δ M ht t1.le (hδ.trans ((min_le_left _ _).trans (min_le_right _ _))) ε p p' q r m v h2
  have R3 := T3 t w δ ht t1.le hw (hδ.trans ((min_le_right _ _).trans (min_le_left _ _))) ε hε v q mv bv hq
  obtain ⟨e1, e2, π, πf, πs, ⟨a, b, ma, mb, πe⟩, row, mn⟩ := T4 t w δ M ht ε p p' q r m v h3
  change ∀ᵐ u ∂gaussianReal 0 1, _ at R1
  set ρ := (basePlan B c p'.meas).tilted (tiltExp B t c v) with hρ
  have pp : IsProbabilityMeasure p'.meas := (p' : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
  have prob : ∀ μ : Measure (ℝ × EuclideanSpace ℝ (ι ⊕ Unit)), μ.map Prod.fst = gaussianReal 0 1 →
      IsProbabilityMeasure μ := by
    intro μ h
    refine ⟨?_⟩
    have k := congrArg (fun m : Measure ℝ => m univ) h
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ] using k
  have Pπ := prob π πf
  have E0 : 0 ≤ C₆ * ((t * δ) ^ 3 + (t * δ) ^ 2 * M ^ 2) := by
    have : 0 ≤ C₆ := le_max_right _ _
    positivity
  have klπ : klDiv π ρ ≤ ENNReal.ofReal (C₆ * ((t * δ) ^ 3 + (t * δ) ^ 2 * M ^ 2)) :=
    ((mn _ m1 m2).trans klR).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have klfin : klDiv π ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top klπ
  have πρ : π ≪ ρ := by
    rw [πe]
    exact withDensity_absolutelyContinuous _ _
  have Pb := prob _ e1
  have Pρ : IsProbabilityMeasure ρ := by
    refine isProbabilityMeasure_tilted ?_
    by_contra hn
    have z : ρ = 0 := tilted_of_not_integrable hn
    have q : π = 0 := by rw [πe, z]; exact withDensity_zero_left _
    exact (IsProbabilityMeasure.ne_zero π) q
  have ρf : ρ.fst ≪ gaussianReal 0 1 := by
    have a1 : ρ ≪ basePlan B c p'.meas := tilted_absolutelyContinuous _ _
    have a2 := a1.map measurable_fst
    rw [e1] at a2
    exact a2
  have πfst : π.fst = gaussianReal 0 1 := πf
  have γρ : gaussianReal 0 1 ≪ ρ.fst := πfst ▸ πρ.map measurable_fst
  -- the conditional means of the plan
  set X : ℝ → EuclideanSpace ℝ (ι ⊕ Unit) := pathAt v w with hX
  have mX : Measurable X := measurable_pathAt mv w
  have pX : MeasurePreserving X (gaussianReal 0 1) q.meas := ⟨mX, hq.symm⟩
  set N : ℝ → EuclideanSpace ℝ (ι ⊕ Unit) := fun u => condMean ε q p' (X u) with hN
  have LN : MemLp N 2 (gaussianReal 0 1) := (memLp_condMean ε q p').comp_measurePreserving pX
  have Lq : MemLp (fun u => condMean ε q q (X u)) 2 (gaussianReal 0 1) :=
    (memLp_condMean ε q q).comp_measurePreserving pX
  have iπ : Integrable (fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => s.2) π := by
    have j : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => z) (π.map Prod.snd) := by
      rw [πs]
      exact p'.memLp_id.integrable one_le_two
    exact j.comp_measurable measurable_snd
  have rows := ae_condKernel_mean πf iπ (LN.integrable one_le_two) row
  -- comparison of the rows with those of the tilt
  have mom : ∀ᵐ u ∂ρ.fst, ∀ e : EuclideanSpace ℝ (ι ⊕ Unit), ‖e‖ = 1 → ∀ s : ℝ,
      Integrable (fun z => Real.exp (s * ⟪e, z - ∫ z', z' ∂ρ.condKernel u⟫)) (ρ.condKernel u) ∧
      ∫ z, Real.exp (s * ⟪e, z - ∫ z', z' ∂ρ.condKernel u⟫) ∂ρ.condKernel u ≤ Real.exp (C₄ * s ^ 2) := by
    filter_upwards [ρf.ae_le R1] with u hu e he s
    set z0 : EuclideanSpace ℝ (ι ⊕ Unit) := withLast 0 (B * c * u) with hz0
    set μ := ρ.condKernel u with hμ
    have mG : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => Real.exp (β * ‖z - z0‖ ^ 2) :=
      (show Continuous fun z : EuclideanSpace ℝ (ι ⊕ Unit) => Real.exp (β * ‖z - z0‖ ^ 2) by fun_prop).measurable
    have pt : ∀ z : EuclideanSpace ℝ (ι ⊕ Unit),
        β * ‖z - z0‖ ^ 2 ≤ α * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2) := by
      intro z
      have n : ‖z - z0‖ ^ 2 = ‖firstPart z‖ ^ 2 + (B * (lastPart z / B - c * u)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_split, real_inner_self_eq_norm_sq]
        have a1 : firstPart (z - z0) = firstPart z := by
          have q : firstPart (z - z0) = firstPart z - firstPart z0 := map_sub (fpL (ι := ι)) z z0
          rw [q, hz0, firstPart_withLast, sub_zero]
        have a2 : lastPart (z - z0) = B * (lastPart z / B - c * u) := by
          have q : lastPart (z - z0) = lastPart z - lastPart z0 := rfl
          rw [q, hz0, lastPart_withLast, mul_sub, mul_div_cancel₀ _ hB.ne', mul_assoc]
        rw [a1, a2, sq]
        ring
      have l : ‖z - z0‖ ^ 2 ≤ max 1 (B ^ 2) * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2) := by
        rw [n, mul_pow, mul_add]
        exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      refine (mul_le_mul_of_nonneg_left l β0.le).trans_eq ?_
      rw [hβ, ← mul_assoc, div_mul_cancel₀ _ mB.ne']
    have le : ∫⁻ z, ENNReal.ofReal (Real.exp (β * ‖z - z0‖ ^ 2)) ∂μ ≤ ENNReal.ofReal K₁ :=
      (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (pt z))).trans
        (hu.1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    have iG : Integrable (fun z => Real.exp (β * ‖z - z0‖ ^ 2)) μ :=
      (lintegral_ofReal_ne_top_iff_integrable mG.aestronglyMeasurable (.of_forall fun _ => (Real.exp_pos _).le)).1
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le)
    have IG : ∫ z, Real.exp (β * ‖z - z0‖ ^ 2) ∂μ ≤ K₁ := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le) mG.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) le
    have iz : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => z) μ := by
      have j : Integrable (fun z => ‖z0‖ + (Real.exp (β * ‖z - z0‖ ^ 2) / β + 1)) μ :=
        (integrable_const _).add ((iG.div_const β).add (integrable_const _))
      refine j.mono' measurable_id.aestronglyMeasurable (.of_forall fun z => ?_)
      have a1 := norm_le_norm_add_norm_sub' z z0
      have a2 : ‖z - z0‖ ^ 2 ≤ Real.exp (β * ‖z - z0‖ ^ 2) / β := by
        rw [le_div_iff₀ β0, mul_comm]
        have := Real.add_one_le_exp (β * ‖z - z0‖ ^ 2)
        linarith
      have a3 : ‖z - z0‖ ≤ ‖z - z0‖ ^ 2 + 1 := by nlinarith only [sq_nonneg (‖z - z0‖ - 1), norm_nonneg (z - z0)]
      linarith
    set Xe : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun z => ⟪e, z - z0⟫ with hXe
    have mXe : Measurable Xe := measurable_const.inner (measurable_id.sub_const z0)
    have sqle : ∀ z, β * Xe z ^ 2 ≤ β * ‖z - z0‖ ^ 2 := fun z => by
      refine mul_le_mul_of_nonneg_left ?_ β0.le
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans_eq ?_) 2
      rw [he, one_mul]
    have iXe : Integrable (fun z => Real.exp (β * Xe z ^ 2)) μ :=
      iG.mono' (((mXe.pow_const 2).const_mul β).exp).aestronglyMeasurable (.of_forall fun z => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (sqle z))
    have k := mgf_of_exp_sq mXe β0 K11 iXe ((integral_mono iXe iG fun z => Real.exp_le_exp.2 (sqle z)).trans IG) s
    have cen : ∀ z, Xe z - ∫ z', Xe z' ∂μ = ⟪e, z - ∫ z', z' ∂μ⟫ := fun z => by
      have j : Integrable (fun z => z - z0) μ := iz.sub (integrable_const z0)
      have q : ∫ z', Xe z' ∂μ = ⟪e, ∫ z', z' ∂μ - z0⟫ := by
        rw [hXe, integral_inner j, integral_sub iz (integrable_const z0), integral_const, probReal_univ, one_smul]
      rw [q, hXe]
      dsimp only
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    simp only [cen] at k
    exact k
  have rm := row_means (V := EuclideanSpace ℝ (ι ⊕ Unit)) (π := π) (ρ := ρ) C40 πρ klfin mom
  -- the two cross estimates
  set R : ℝ → EuclideanSpace ℝ (ι ⊕ Unit) := fun u => ∫ z, z ∂ρ.condKernel u with hR
  have mR : StronglyMeasurable R := by
    have k : StronglyMeasurable fun x : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => x.2 := measurable_snd.stronglyMeasurable
    exact k.integral_kernel_prod_right' (κ := ρ.condKernel)
  set S : ℝ := δ ^ (3 / 2 : ℝ) + δ * M with hS
  have S0 : 0 ≤ S := add_nonneg (Real.rpow_nonneg δ0 _) (mul_nonneg δ0 M0)
  have s32 : (δ ^ (3 / 2 : ℝ)) ^ 2 = δ ^ 3 := by
    rw [← Real.rpow_natCast (δ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul δ0]
    norm_num
  have d2 : δ ^ 2 ≤ δ ^ (3 / 2 : ℝ) := by
    rcases δ0.eq_or_lt with z | z
    · rw [← z, Real.zero_rpow (by norm_num), zero_pow two_ne_zero]
    · rw [← Real.rpow_natCast δ 2]
      exact Real.rpow_le_rpow_of_exponent_ge z d1' (by norm_num)
  have d3 : δ ^ 3 ≤ δ ^ (3 / 2 : ℝ) := (pow_le_pow_of_le_one δ0 d1' (by norm_num : 2 ≤ 3)).trans d2
  have q0 : 0 ≤ δ ^ (3 / 2 : ℝ) := Real.rpow_nonneg δ0 _
  have C60 : 0 ≤ C₆ := le_max_right _ _
  have C50 : 0 ≤ C₅ := le_max_right _ _
  have S3 : δ ^ 3 + δ ^ 2 * M ^ 2 ≤ S ^ 2 := by
    have : 0 ≤ δ ^ (3 / 2 : ℝ) * (δ * M) := mul_nonneg q0 (mul_nonneg δ0 M0)
    rw [hS]
    nlinarith only [s32, this]
  have S2 : δ ^ 2 + δ * M ≤ S := add_le_add d2 le_rfl
  have cross : ∫⁻ u, ENNReal.ofReal (‖N u - R u‖ ^ 2) ∂gaussianReal 0 1
      ≤ ENNReal.ofReal (4 * C₄ * C₆ * (t ^ 2 * S ^ 2)) := by
    have e : ∫⁻ u, ENNReal.ofReal (‖∫ z, z ∂π.condKernel u - ∫ z, z ∂ρ.condKernel u‖ ^ 2) ∂π.fst
        = ∫⁻ u, ENNReal.ofReal (‖N u - R u‖ ^ 2) ∂gaussianReal 0 1 := by
      rw [πfst]
      refine lintegral_congr_ae ?_
      filter_upwards [rows] with u hu
      rw [hu]
    rw [← e]
    refine le_self_add.trans (rm.trans ((mul_le_mul_right klπ _).trans ?_))
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc (4 * C₄)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ C60) (by positivity))
    have t3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le t1.le (by norm_num)
    have a1 : (t * δ) ^ 3 + (t * δ) ^ 2 * M ^ 2 ≤ t ^ 2 * (δ ^ 3 + δ ^ 2 * M ^ 2) := by
      have := mul_le_mul_of_nonneg_right t3 (pow_nonneg δ0 3)
      rw [mul_pow, mul_pow]
      linarith only [this]
    exact a1.trans (mul_le_mul_of_nonneg_left S3 (sq_nonneg _))
  set η : ℝ := C₅ * (t * S) with hη
  have η0 : 0 ≤ η := mul_nonneg C50 (mul_nonneg ht.le S0)
  set T : ℝ → EuclideanSpace ℝ ι := fun u => mehler c m u
    + (t * (1 - θ₀ * t ^ 30)) • (v u - mehler (c ^ 2) v u) with hT
  have near : ∀ᵐ u ∂gaussianReal 0 1, ‖R u - withLast (T u) (B * c * u)‖ ≤ (1 + B) * η := by
    filter_upwards [R1] with u hu
    have iz : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => z) (ρ.condKernel u) := by
      have i : Integrable (fun z => Real.exp (α * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2)))
          (ρ.condKernel u) := by
        have mG : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) =>
            Real.exp (α * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2)) :=
          (((measurable_firstPart.norm.pow_const 2).add (((measurable_lastPart.div_const B).sub_const
            (c * u)).pow_const 2)).const_mul _).exp
        exact (lintegral_ofReal_ne_top_iff_integrable mG.aestronglyMeasurable
          (.of_forall fun _ => (Real.exp_pos _).le)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu.1)
      set z0 : EuclideanSpace ℝ (ι ⊕ Unit) := withLast 0 (B * c * u) with hz0
      have j : Integrable (fun z => ‖z0‖ + (Real.exp (α * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2))
          * (max 1 (B ^ 2) / α) + 1)) (ρ.condKernel u) :=
        (integrable_const _).add ((i.mul_const _).add (integrable_const _))
      refine j.mono' measurable_id.aestronglyMeasurable (.of_forall fun z => ?_)
      have a1 := norm_le_norm_add_norm_sub' z z0
      have a3 : ‖z - z0‖ ≤ ‖z - z0‖ ^ 2 + 1 := by nlinarith only [sq_nonneg (‖z - z0‖ - 1), norm_nonneg (z - z0)]
      have a2 : ‖z - z0‖ ^ 2 ≤ Real.exp (α * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2))
          * (max 1 (B ^ 2) / α) := by
        have n : ‖z - z0‖ ^ 2 = ‖firstPart z‖ ^ 2 + (B * (lastPart z / B - c * u)) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_split, real_inner_self_eq_norm_sq]
          have b1 : firstPart (z - z0) = firstPart z := by
            have q : firstPart (z - z0) = firstPart z - firstPart z0 := map_sub (fpL (ι := ι)) z z0
            rw [q, hz0, firstPart_withLast, sub_zero]
          have b2 : lastPart (z - z0) = B * (lastPart z / B - c * u) := by
            have q : lastPart (z - z0) = lastPart z - lastPart z0 := rfl
            rw [q, hz0, lastPart_withLast, mul_sub, mul_div_cancel₀ _ hB.ne', mul_assoc]
          rw [b1, b2, sq]
          ring
        set E := ‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2 with hE
        have E0 : 0 ≤ E := add_nonneg (sq_nonneg _) (sq_nonneg _)
        have l : ‖z - z0‖ ^ 2 ≤ max 1 (B ^ 2) * E := by
          rw [n, mul_pow, hE, mul_add]
          exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        have x : E ≤ Real.exp (α * E) / α := by
          rw [le_div_iff₀ α0, mul_comm]
          have := Real.add_one_le_exp (α * E)
          linarith
        refine (l.trans (mul_le_mul_of_nonneg_left x mB.le)).trans_eq ?_
        ring
      linarith
    have fp : firstPart (R u) = ∫ z, firstPart z ∂ρ.condKernel u := by
      change (fpL (ι := ι)) (∫ z, z ∂ρ.condKernel u) = _
      rw [← ContinuousLinearMap.integral_comp_comm (fpL (ι := ι)) iz]
      rfl
    have l1 : ∀ z : EuclideanSpace ℝ (ι ⊕ Unit), lpL (ι := ι) B z = lastPart z / B := fun z => by
      change B⁻¹ * lastPart z = _
      rw [inv_mul_eq_div]
    have lp : lastPart (R u) / B = ∫ z, lastPart z / B ∂ρ.condKernel u := by
      rw [← l1]
      change (lpL (ι := ι) B) (∫ z, z ∂ρ.condKernel u) = _
      rw [← ContinuousLinearMap.integral_comp_comm (lpL (ι := ι) B) iz]
      exact integral_congr_ae (.of_forall l1)
    have td : (t * δ) ^ 2 + t * δ * M ≤ t * S := by
      have a1 : (t * δ) ^ 2 ≤ t * δ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_of_le_one ht.le t1.le two_ne_zero) (sq_nonneg _)
      refine (add_le_add a1 (le_of_eq (mul_assoc t δ M))).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left S2 ht.le
    have C1η : C₁ * ((t * δ) ^ 2 + t * δ * M) ≤ η := by
      have p : 0 ≤ (t * δ) ^ 2 + t * δ * M :=
        add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg ht.le δ0) M0)
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) p).trans (mul_le_mul_of_nonneg_left td C50)
    have n1 : ‖firstPart (R u - withLast (T u) (B * c * u))‖ ≤ η := by
      have q : firstPart (R u - withLast (T u) (B * c * u)) = firstPart (R u) - T u := by
        have a1 : firstPart (R u - withLast (T u) (B * c * u))
            = firstPart (R u) - firstPart (withLast (T u) (B * c * u)) := map_sub (fpL (ι := ι)) _ _
        rw [a1, firstPart_withLast]
      rw [q, fp]
      exact hu.2.1.trans C1η
    have n2 : |lastPart (R u - withLast (T u) (B * c * u))| ≤ B * η := by
      have q : lastPart (R u - withLast (T u) (B * c * u)) = B * (lastPart (R u) / B - c * u) := by
        have a1 : lastPart (R u - withLast (T u) (B * c * u))
            = lastPart (R u) - lastPart (withLast (T u) (B * c * u)) := rfl
        rw [a1, lastPart_withLast, mul_sub, mul_div_cancel₀ _ hB.ne', mul_assoc]
      rw [q, abs_mul, abs_of_pos hB, lp]
      exact mul_le_mul_of_nonneg_left (hu.2.2.trans C1η) hB.le
    have sq : ‖R u - withLast (T u) (B * c * u)‖ ^ 2 ≤ ((1 + B) * η) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_split, real_inner_self_eq_norm_sq]
      have a1 := pow_le_pow_left₀ (norm_nonneg _) n1 2
      have a2 := pow_le_pow_left₀ (abs_nonneg _) n2 2
      rw [sq_abs, pow_two (lastPart _)] at a2
      have : 0 ≤ B * η ^ 2 := mul_nonneg hB.le (sq_nonneg _)
      nlinarith only [a1, a2, this]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) η0)).1 sq
  -- assembly
  set A : ℝ → EuclideanSpace ℝ (ι ⊕ Unit) := fun u => N u - withLast (T u) (B * c * u) with hA
  set B1 : ℝ → EuclideanSpace ℝ ι := fun u => firstPart (condMean ε q q (X u)) - mehler d v u with hB1'
  set B2 : ℝ → ℝ := fun u => lastPart (condMean ε q q (X u)) - w * d * u with hB2'
  have iNR : Integrable (fun u => ‖N u - R u‖ ^ 2) (gaussianReal 0 1) := by
    have mm : AEStronglyMeasurable (fun u => ‖N u - R u‖ ^ 2) (gaussianReal 0 1) :=
      ((LN.aestronglyMeasurable.sub mR.aestronglyMeasurable).norm.aemeasurable.pow_const 2).aestronglyMeasurable
    exact (lintegral_ofReal_ne_top_iff_integrable mm (.of_forall fun _ => sq_nonneg _)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top cross)
  have INR : ∫ u, ‖N u - R u‖ ^ 2 ∂gaussianReal 0 1 ≤ 4 * C₄ * C₆ * (t ^ 2 * S ^ 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) iNR.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) cross
  have LB1 : MemLp B1 2 (gaussianReal 0 1) := by
    have a1 : MemLp (fun u => firstPart (condMean ε q q (X u))) 2 (gaussianReal 0 1) :=
      (fpL (ι := ι)).comp_memLp' Lq
    have a2 : MemLp (mehler d v) 2 (gaussianReal 0 1) :=
      MemLp.of_bound (stronglyMeasurable_mehler d mv.stronglyMeasurable).aestronglyMeasurable δ
        (.of_forall fun u => norm_mehler_le d bv u)
    exact a1.sub a2
  have LB2 : MemLp B2 2 (gaussianReal 0 1) := by
    have a1 : MemLp (fun u => lastPart (condMean ε q q (X u))) 2 (gaussianReal 0 1) := by
      have k := (lpL (ι := ι) 1).comp_memLp' Lq
      refine k.ae_eq (.of_forall fun u => ?_)
      change (1 : ℝ)⁻¹ * lastPart (condMean ε q q (X u)) = _
      rw [inv_one, one_mul]
    have a2 : MemLp (fun u : ℝ => w * d * u) 2 (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).const_mul _
    exact a1.sub a2
  have iB1 : Integrable (fun u => ‖B1 u‖ ^ 2) (gaussianReal 0 1) := LB1.integrable_norm_pow two_ne_zero
  have iB2 : Integrable (fun u => B2 u ^ 2) (gaussianReal 0 1) := LB2.integrable_sq
  have sqr : ∀ I K : ℝ, 0 ≤ I → 0 ≤ K → √I ≤ K → I ≤ K ^ 2 := fun I K _ K0 h => (Real.sqrt_le_left K0).1 h
  have t0 := ht.le
  have IB1 : ∫ u, ‖B1 u‖ ^ 2 ∂gaussianReal 0 1 ≤ C₃ ^ 2 * (t ^ 2 * S ^ 2) := by
    have le := R3.1
    change √(∫ u, ‖B1 u‖ ^ 2 ∂gaussianReal 0 1) ≤ C₃ * t * δ ^ 3 at le
    have a0 : 0 ≤ C₃ * t * δ ^ 3 := (Real.sqrt_nonneg _).trans le
    refine (sqr _ _ (integral_nonneg fun _ => sq_nonneg _) a0 le).trans ?_
    have a1 : δ ^ 3 ≤ S := d3.trans (le_add_of_nonneg_right (mul_nonneg δ0 M0))
    have a2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg δ0 3) a1 2) (mul_nonneg (sq_nonneg C₃)
      (sq_nonneg t))
    linear_combination a2
  have IB2 : ∫ u, B2 u ^ 2 ∂gaussianReal 0 1 ≤ C₃ ^ 2 * B ^ 2 * (t ^ 2 * S ^ 2) := by
    have le := R3.2
    change √(∫ u, B2 u ^ 2 ∂gaussianReal 0 1) ≤ C₃ * w * t * δ ^ 2 at le
    have a0 : 0 ≤ C₃ * w * t * δ ^ 2 := (Real.sqrt_nonneg _).trans le
    refine (sqr _ _ (integral_nonneg fun _ => sq_nonneg _) a0 le).trans ?_
    have a1 : δ ^ 2 ≤ S := d2.trans (le_add_of_nonneg_right (mul_nonneg δ0 M0))
    have a2 := pow_le_pow_left₀ (pow_nonneg δ0 2) a1 2
    have a3 := pow_le_pow_left₀ w0.le hw.2.le 2
    have a4 := mul_le_mul a3 a2 (sq_nonneg _) (sq_nonneg _)
    have a5 := mul_le_mul_of_nonneg_left a4 (mul_nonneg (sq_nonneg C₃) (sq_nonneg t))
    linear_combination a5
  have pt : ∀ᵐ u ∂gaussianReal 0 1, ‖t⁻¹ • velocity ε q p' (withLast (v u) (w * u)) -
        withLast ((1 - θ₀ * t ^ 30) • (v u - mehler (c ^ 2) v u) - t⁻¹ • mehler d v u + t⁻¹ • mehler c m u)
          (t⁻¹ * (B * c - w * d) * u)‖ ^ 2
      ≤ t⁻¹ ^ 2 * (2 * (2 * ‖N u - R u‖ ^ 2 + 2 * ((1 + B) * η) ^ 2) + 2 * (‖B1 u‖ ^ 2 + B2 u ^ 2)) := by
    filter_upwards [near] with u hu
    set B' : EuclideanSpace ℝ (ι ⊕ Unit) := condMean ε q q (X u) - withLast (mehler d v u) (w * d * u) with hB'
    have eq : t⁻¹ • velocity ε q p' (withLast (v u) (w * u)) -
          withLast ((1 - θ₀ * t ^ 30) • (v u - mehler (c ^ 2) v u) - t⁻¹ • mehler d v u + t⁻¹ • mehler c m u)
            (t⁻¹ * (B * c - w * d) * u) = t⁻¹ • (A u - B') := by
      have vel : velocity ε q p' (withLast (v u) (w * u)) = N u - condMean ε q q (X u) := rfl
      have W : withLast ((1 - θ₀ * t ^ 30) • (v u - mehler (c ^ 2) v u) - t⁻¹ • mehler d v u + t⁻¹ • mehler c m u)
            (t⁻¹ * (B * c - w * d) * u)
          = t⁻¹ • (withLast (T u) (B * c * u) - withLast (mehler d v u) (w * d * u)) := by
        ext i
        rcases i with i | i
        · simp only [withLast, joinE, hT, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, Sum.elim_inl, smul_eq_mul]
          field_simp
          ring
        · simp only [withLast, joinE, PiLp.smul_apply, PiLp.sub_apply, Sum.elim_inr, smul_eq_mul]
          ring
      rw [vel, W, ← smul_sub, hA, hB']
      congr 1
      dsimp only
      abel
    have nB : ‖B'‖ ^ 2 = ‖B1 u‖ ^ 2 + B2 u ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_split, real_inner_self_eq_norm_sq]
      have a1 : firstPart B' = B1 u := by
        have q : firstPart B' = firstPart (condMean ε q q (X u)) - firstPart (withLast (mehler d v u) (w * d * u)) :=
          map_sub (fpL (ι := ι)) _ _
        rw [q, firstPart_withLast]
      have a2 : lastPart B' = B2 u := by
        have q : lastPart B' = lastPart (condMean ε q q (X u)) - lastPart (withLast (mehler d v u) (w * d * u)) :=
          rfl
        rw [q, lastPart_withLast]
      rw [a1, a2, sq (B2 u)]
    have two : ∀ a b : EuclideanSpace ℝ (ι ⊕ Unit), ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
      have p := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
      nlinarith only [p, sq_nonneg (‖a‖ - ‖b‖)]
    have nA : ‖A u‖ ^ 2 ≤ 2 * ‖N u - R u‖ ^ 2 + 2 * ((1 + B) * η) ^ 2 := by
      have e : A u = (N u - R u) - (withLast (T u) (B * c * u) - R u) := by
        rw [hA]
        dsimp only
        abel
      rw [e]
      refine (two _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two))
      rw [norm_sub_rev]
      exact pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [eq, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 t0)]
    refine mul_le_mul_of_nonneg_left ((two _ _).trans ?_) (sq_nonneg _)
    rw [nB]
    linarith
  have j1 : Integrable (fun u => 2 * ‖N u - R u‖ ^ 2 + 2 * ((1 + B) * η) ^ 2) (gaussianReal 0 1) :=
    (iNR.const_mul 2).add (integrable_const _)
  have j2 : Integrable (fun u => ‖B1 u‖ ^ 2 + B2 u ^ 2) (gaussianReal 0 1) := iB1.add iB2
  have j3 : Integrable (fun u => 2 * (2 * ‖N u - R u‖ ^ 2 + 2 * ((1 + B) * η) ^ 2)
      + 2 * (‖B1 u‖ ^ 2 + B2 u ^ 2)) (gaussianReal 0 1) := (j1.const_mul 2).add (j2.const_mul 2)
  have tot := integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (j3.const_mul (t⁻¹ ^ 2)) pt
  have val : ∫ u, t⁻¹ ^ 2 * (2 * (2 * ‖N u - R u‖ ^ 2 + 2 * ((1 + B) * η) ^ 2) + 2 * (‖B1 u‖ ^ 2 + B2 u ^ 2))
        ∂gaussianReal 0 1
      = t⁻¹ ^ 2 * (2 * (2 * ∫ u, ‖N u - R u‖ ^ 2 ∂gaussianReal 0 1 + 2 * ((1 + B) * η) ^ 2)
        + 2 * ((∫ u, ‖B1 u‖ ^ 2 ∂gaussianReal 0 1) + ∫ u, B2 u ^ 2 ∂gaussianReal 0 1)) := by
    rw [integral_const_mul, integral_add (j1.const_mul 2) (j2.const_mul 2), integral_const_mul, integral_const_mul,
      integral_add (iNR.const_mul 2) (integrable_const _), integral_add iB1 iB2, integral_const_mul, integral_const,
      probReal_univ, one_smul]
  rw [val] at tot
  have fin : t⁻¹ ^ 2 * (2 * (2 * ∫ u, ‖N u - R u‖ ^ 2 ∂gaussianReal 0 1 + 2 * ((1 + B) * η) ^ 2)
        + 2 * ((∫ u, ‖B1 u‖ ^ 2 ∂gaussianReal 0 1) + ∫ u, B2 u ^ 2 ∂gaussianReal 0 1)) ≤ Q * S ^ 2 := by
    have a1 : t⁻¹ ^ 2 * (t ^ 2 * S ^ 2) = S ^ 2 := by
      field_simp
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left INR zero_le_two) le_rfl) zero_le_two) (mul_le_mul_of_nonneg_left
      (add_le_add IB1 IB2) zero_le_two)) (sq_nonneg _)).trans_eq ?_
    have e : 2 * (2 * (4 * C₄ * C₆ * (t ^ 2 * S ^ 2)) + 2 * ((1 + B) * η) ^ 2)
          + 2 * (C₃ ^ 2 * (t ^ 2 * S ^ 2) + C₃ ^ 2 * B ^ 2 * (t ^ 2 * S ^ 2)) = Q * (t ^ 2 * S ^ 2) := by
      rw [hη, hQ]
      ring
    rw [e, mul_left_comm, a1]
  refine (Real.sqrt_le_sqrt (tot.trans fin)).trans_eq ?_
  rw [Real.sqrt_mul Q0, Real.sqrt_sq S0]

end SGF.StartText
