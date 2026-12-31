module
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Flow.Limits
public import SinkhornGradientFlow.Flow.Wellposed
public import SinkhornGradientFlow.Flow.MeanDivergence

/-! # Local tracking of the flow by the iteration

(tracklocal) of the manuscript (lines 3677–3723). The iteration is written on a space of labels, and one step is
compared with the flow by the one-sided estimate and Gronwall's inequality. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

/-! ## One step in a Hilbert space -/

/-- comparison on one step of an explicit Euler step with field `G` and a solution of `Z' = F(Z)` -/
theorem norm_step_sub_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {F : H → H} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, ⟪x - y, F x - F y⟫ ≤ K * ‖x - y‖ ^ 2) {Z : ℝ → H} {X G : H} {h τ B θ : ℝ} (hh : 0 ≤ h) (hhτ : h ≤ τ)
    (hZ : ContinuousOn Z (Icc 0 h)) (dZ : ∀ s ∈ Ico 0 h, HasDerivWithinAt Z (F (Z s)) (Ici s) s)
    (hZB : ∀ s ∈ Icc 0 h, ‖F (Z s)‖ ≤ B) (hXB : ‖F X‖ ≤ B) (hGB : ‖G‖ ≤ B) (hθ : ‖G - F X‖ ≤ θ) :
    ‖X + h • G - Z h‖ ^ 2 + (4 * K * τ ^ 2 * B ^ 2 + 4 * τ * B ^ 2 + θ ^ 2) / (4 * K + 1) ≤ Real.exp ((4 * K + 1) * h) *
      (‖X - Z 0‖ ^ 2 + (4 * K * τ ^ 2 * B ^ 2 + 4 * τ * B ^ 2 + θ ^ 2) / (4 * K + 1)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hGB
  have hτ : 0 ≤ τ := hh.trans hhτ
  set E := 4 * K * τ ^ 2 * B ^ 2 + 4 * τ * B ^ 2 + θ ^ 2 with hE
  have hY : ContinuousOn (fun s : ℝ => X + s • G) (Icc 0 h) := by fun_prop
  have dY (s : ℝ) : HasDerivWithinAt (fun s : ℝ => X + s • G) G (Ici s) s := by
    simpa using (((hasDerivAt_id s).smul_const G).const_add X).hasDerivWithinAt
  have h1 := norm_sub_sq_le_gronwallBound (K := 4 * K + 1) (η := E) hY hZ (fun s _ => dY s) dZ (fun s hs => ?_) h ⟨hh, le_rfl⟩
  · rw [gronwallBound_of_K_ne_0 (by linarith)] at h1
    simp only [zero_smul, add_zero] at h1
    calc _ ≤ ‖X - Z 0‖ ^ 2 * Real.exp ((4 * K + 1) * h) + E / (4 * K + 1) * (Real.exp ((4 * K + 1) * h) - 1) +
          E / (4 * K + 1) := by gcongr
      _ = _ := by ring
  · set D := X + s • G - Z s with hD
    have hs0 : 0 ≤ s := hs.1
    have hsτ : s ≤ τ := hs.2.le.trans hhτ
    have e : 2 * ⟪D, G - F (Z s)⟫ = 2 * ⟪X - Z s, F X - F (Z s)⟫ + 2 * (s * ⟪G, F X - F (Z s)⟫) + 2 * ⟪D, G - F X⟫ := by
      have e1 : D = (X - Z s) + s • G := by rw [hD]; abel
      have e2 : G - F (Z s) = (F X - F (Z s)) + (G - F X) := by abel
      rw [e2, inner_add_right]
      nth_rw 1 [e1]
      rw [inner_add_left, real_inner_smul_left]
      ring
    have b1 := hK X (Z s)
    have b2 : ⟪G, F X - F (Z s)⟫ ≤ 2 * B ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      have : ‖F X - F (Z s)‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith [hZB s ⟨hs.1, hs.2.le⟩])
      calc ‖G‖ * ‖F X - F (Z s)‖ ≤ B * (2 * B) := by gcongr
        _ = 2 * B ^ 2 := by ring
    have b3 : 2 * ⟪D, G - F X⟫ ≤ ‖D‖ ^ 2 + θ ^ 2 := by
      have h3 := real_inner_le_norm D (G - F X)
      have h4 : ‖D‖ * ‖G - F X‖ ≤ ‖D‖ * θ := by gcongr
      nlinarith [sq_nonneg (‖D‖ - θ)]
    have b4 : ‖X - Z s‖ ^ 2 ≤ 2 * ‖D‖ ^ 2 + 2 * (τ ^ 2 * B ^ 2) := by
      have h3 : ‖X - Z s‖ ≤ ‖D‖ + τ * B := by
        have : X - Z s = D - s • G := by rw [hD]; abel
        rw [this]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hs0]
        gcongr
      have h4 : ‖X - Z s‖ ^ 2 ≤ (‖D‖ + τ * B) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖D‖ - τ * B)]
    have b5 : s * ⟪G, F X - F (Z s)⟫ ≤ τ * (2 * B ^ 2) :=
      (mul_le_mul_of_nonneg_left b2 hs0).trans (mul_le_mul_of_nonneg_right hsτ (by positivity))
    have b6 : K * ‖X - Z s‖ ^ 2 ≤ K * (2 * ‖D‖ ^ 2 + 2 * (τ ^ 2 * B ^ 2)) := by gcongr
    change 2 * ⟪D, G - F (Z s)⟫ ≤ (4 * K + 1) * ‖D‖ ^ 2 + E
    rw [e, hE]
    linarith

/-! ## The iteration on labels -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℝ} {p : PTwo V} {ε : Coeff}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- one step on labels has the law of one step of the population iteration -/
theorem lawOf_add_smul_drift (ε : Coeff) (p : PTwo V) (h : ℝ) (X : Lp V 2 P) :
    lawOf (X + h • drift ε p X) = step ε p h (lawOf X) := by
  refine PTwo.ext_meas ?_
  have hF : Measurable fun x => x + h • velocity ε (lawOf X) p x :=
    measurable_id.add ((measurable_velocity ε (lawOf X) p).const_smul h)
  rw [step_meas, lawOf_meas, lawOf_meas, Measure.map_map hF (Lp.stronglyMeasurable X).measurable]
  refine Measure.map_congr ?_
  filter_upwards [Lp.coeFn_add X (h • drift ε p X), Lp.coeFn_smul h (drift ε p X), coeFn_drift ε p X] with w h1 h2 h3
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3]; rfl

/-- the iteration on labels -/
@[expose] def labelIterate (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (X₀ : Lp V 2 P) : ℕ → Lp V 2 P
  | 0 => X₀
  | k + 1 => labelIterate ε p h X₀ k + h k • drift ε p (labelIterate ε p h X₀ k)

theorem labelIterate_zero (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (X₀ : Lp V 2 P) : labelIterate ε p h X₀ 0 = X₀ := rfl

theorem labelIterate_succ (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (X₀ : Lp V 2 P) (k : ℕ) : labelIterate ε p h X₀ (k + 1) =
    labelIterate ε p h X₀ k + h k • drift ε p (labelIterate ε p h X₀ k) := rfl

theorem lawOf_labelIterate (ε : Coeff) (p : PTwo V) (h : ℕ → ℝ) (X₀ : Lp V 2 P) (k : ℕ) :
    lawOf (labelIterate ε p h X₀ k) = iterate ε p h (lawOf X₀) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [labelIterate_succ, lawOf_add_smul_drift, ih]; rfl

theorem time_succ (h : ℕ → ℝ) (k : ℕ) : time h (k + 1) = time h k + h k := Finset.sum_range_succ _ _

theorem time_nonneg {h : ℕ → ℝ} (hh : ∀ j, 0 ≤ h j) (k : ℕ) : 0 ≤ time h k := Finset.sum_nonneg fun j _ => hh j

theorem time_mono {h : ℕ → ℝ} (hh : ∀ j, 0 ≤ h j) : Monotone (time h) :=
  monotone_nat_of_le_succ fun k => by rw [time_succ]; linarith [hh k]

/-- growth of the positions, from (lineargrowth) -/
theorem norm_labelIterate_le (ε : Coeff) (p : PTwo V) {h : ℕ → ℝ} (hh : ∀ j, 0 ≤ h j) (X₀ : Lp V 2 P) (k : ℕ) :
    ‖labelIterate ε p h X₀ k‖ + √(∫ y, ‖y‖ ^ 2 ∂p.meas) ≤
      Real.exp (time h k) * (‖X₀‖ + √(∫ y, ‖y‖ ^ 2 ∂p.meas)) := by
  set c := √(∫ y, ‖y‖ ^ 2 ∂p.meas)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  induction k with
  | zero => simp [labelIterate_zero, time]
  | succ k ih =>
    rw [labelIterate_succ, time_succ, Real.exp_add]
    set X := labelIterate ε p h X₀ k
    have h1 : ‖X + h k • drift ε p X‖ ≤ ‖X‖ + h k * (‖X‖ + c) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (hh k)]
      gcongr
      · exact hh k
      · exact norm_drift_le ε p X
    have h2 : 1 + h k ≤ Real.exp (h k) := by linarith [Real.add_one_le_exp (h k)]
    calc ‖X + h k • drift ε p X‖ + c ≤ (1 + h k) * (‖X‖ + c) := by linarith
      _ ≤ Real.exp (h k) * (Real.exp (time h k) * (‖X₀‖ + c)) := by gcongr
      _ = _ := by ring

/-- (ng:eq:transfer-rough) for the drift -/
theorem norm_drift_target_sub_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (p' : PTwo V) (X : Lp V 2 P) :
    ‖drift ε p' X - drift ε p X‖ ≤ dist p' p + √(4 * ‖X‖ * dist p' p / (m * ε.1)) := by
  have hε := ε.2
  have h1 := eLpNorm_condMean_target_sub_le (ε := ε) hm hp p' X
  have e : drift ε p' X - drift ε p X = condMeanLp ε p' X - condMeanLp ε p X := by rw [drift, drift]; abel
  rw [e, Lp.norm_def, dist_comm p' p]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq (eLpNorm_congr_ae ?_)) h1)
  filter_upwards [Lp.coeFn_sub (condMeanLp ε p' X) (condMeanLp ε p X), coeFn_condMeanLp ε p' X, coeFn_condMeanLp ε p X]
    with w h2 h3 h4
  rw [h2, Pi.sub_apply, h3, h4]

/-- the recursion for the squared distance of the iteration and the characteristic curve on the same labels -/
theorem norm_labelIterate_sub_sq_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) {p' : PTwo V} {Z : ℝ → Lp V 2 P}
    (hZ : IsCharacteristicCurve (fun _ => ε) p Z) {h : ℕ → ℝ} {T τ B θ : ℝ} (hh : ∀ j, 0 ≤ h j ∧ h j ≤ τ) (X₀ : Lp V 2 P)
    (hZB : ∀ t ≥ 0, ‖drift ε p (Z t)‖ ≤ B) (hXB : ∀ j, time h j ≤ T → ‖drift ε p (labelIterate ε p' h X₀ j)‖ ≤ B ∧
      ‖drift ε p' (labelIterate ε p' h X₀ j)‖ ≤ B ∧
      ‖drift ε p' (labelIterate ε p' h X₀ j) - drift ε p (labelIterate ε p' h X₀ j)‖ ≤ θ) (j : ℕ) (hj : time h j ≤ T) :
    ‖labelIterate ε p' h X₀ j - Z (time h j)‖ ^ 2 +
        (4 * (m * ε.1)⁻¹ * τ ^ 2 * B ^ 2 + 4 * τ * B ^ 2 + θ ^ 2) / (4 * (m * ε.1)⁻¹ + 1) ≤
      Real.exp ((4 * (m * ε.1)⁻¹ + 1) * time h j) * (‖X₀ - Z 0‖ ^ 2 +
        (4 * (m * ε.1)⁻¹ * τ ^ 2 * B ^ 2 + 4 * τ * B ^ 2 + θ ^ 2) / (4 * (m * ε.1)⁻¹ + 1)) := by
  have hε := ε.2
  have hK0 : 0 ≤ (m * ε.1)⁻¹ := by positivity
  induction j with
  | zero => simp [labelIterate_zero, time]
  | succ j ih =>
    have ht0 := time_nonneg (fun j => (hh j).1) j
    rw [time_succ] at hj ⊢
    have hj' : time h j ≤ T := by linarith [(hh j).1]
    obtain ⟨b1, b2, b3⟩ := hXB j hj'
    have ih := ih hj'
    rw [labelIterate_succ]
    generalize labelIterate ε p' h X₀ j = X at *
    generalize time h j = a at *
    have dZ (s : ℝ) (hs : s ∈ Ico 0 (h j)) :
        HasDerivWithinAt (fun s => Z (a + s)) (drift ε p (Z (a + s))) (Ici s) s := by
      have h1 := hZ.hasDerivWithinAt continuous_const (add_nonneg ht0 hs.1)
      have h2 : HasDerivWithinAt (fun s => a + s) 1 (Ici s) s := ((hasDerivAt_id s).const_add a).hasDerivWithinAt
      have h3 := h1.scomp s h2 fun u hu => add_nonneg ht0 (hs.1.trans hu)
      rw [one_smul] at h3
      exact h3
    have cZ : ContinuousOn (fun s => Z (a + s)) (Icc 0 (h j)) :=
      hZ.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun s hs => add_nonneg ht0 hs.1
    have hs := norm_step_sub_sq_le (H := Lp V 2 P) (F := drift ε p) (Z := fun s => Z (a + s)) hK0
      (inner_sub_drift_sub_le ε hm hp) (hh j).1 (hh j).2 cZ dZ (fun s hs => hZB _ (add_nonneg ht0 hs.1)) b1 b2 b3
    simp only [add_zero] at hs
    refine hs.trans ?_
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, ← mul_add, add_comm (h j) a]

/-- **(tracklocal)**: local tracking, uniformly over the lists of steps, the initial laws and the targets near `p` -/
theorem IsFlow.exists_local_tracking (hm : 0 < m) (hp : IsStronglyLogConcave m p) {q : ℝ → PTwo V}
    (hq : IsFlow (fun _ => ε) p q) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q₀ p' : PTwo V, dist q₀ (q 0) ≤ 1 → dist p' p ≤ 1 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ h : ℕ → ℝ,
      (∀ j, 0 ≤ h j ∧ h j ≤ τ) → ∀ k, time h k ≤ T →
        dist (iterate ε p' h q₀ k) (q (time h k)) ^ 2 ≤ C * (dist q₀ (q 0) ^ 2 + dist p' p + τ) := by
  have hε := ε.2
  have hp' := hp.hasGaussianMoment hm
  obtain ⟨A, hA⟩ := (hq.isCompact_closure hp').bddAbove_image continuous_integral_norm_sq.continuousOn
  have hA' : ∀ t ≥ 0, ∫ x, ‖x‖ ^ 2 ∂(q t).meas ≤ A := fun t ht =>
    hA (mem_image_of_mem _ (subset_closure (mem_image_of_mem q ht)))
  set c := √(∫ y, ‖y‖ ^ 2 ∂p.meas) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hA0 : 0 ≤ √A := Real.sqrt_nonneg _
  -- the common bound of positions and velocities
  have hexp : 0 ≤ Real.exp T * (√A + c + 2) := by positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp T * (√A + c + 2) + √A + c + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (m * ε.1)⁻¹ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (4 * K + 4) * B ^ 2 + 2 + 8 * B * K := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨Real.exp ((4 * K + 1) * |T|) * (1 + C₁), by positivity, fun q₀ p' hq₀ hpp' τ hτ hτ1 h hh k hk => ?_⟩
  have hT : 0 ≤ T := (time_nonneg (fun j => (hh j).1) k).trans hk
  rw [abs_of_nonneg hT]
  -- the labels
  obtain ⟨π, _, X₀, Z₀, -, -, -, hX₀, hZ₀, hd⟩ := exists_isCoupling_norm_eq_dist q₀ (q 0)
  obtain ⟨Z, hZ0, hZ, hZq⟩ := hq.exists_curve continuous_const hm hp Z₀ hZ₀
  have hZn (t : ℝ) (ht : 0 ≤ t) : ‖Z t‖ ≤ √A := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sq_eq_integral_lawOf, ← hZq t ht]; exact hA' t ht
  have hc' : √(∫ y, ‖y‖ ^ 2 ∂p'.meas) ≤ c + 1 := (sqrt_integral_sq_le_add_dist p' p).trans (by linarith)
  have hX0n : ‖X₀‖ ≤ √A + 1 := by
    have h1 : ‖X₀‖ ≤ ‖X₀ - Z₀‖ + ‖Z₀‖ := by simpa using norm_add_le (X₀ - Z₀) Z₀
    have h2 := hZn 0 le_rfl
    rw [hZ0] at h2
    linarith
  have hXn (j : ℕ) (hj : time h j ≤ T) : ‖labelIterate ε p' h X₀ j‖ ≤ Real.exp T * (√A + c + 2) := by
    have h1 := norm_labelIterate_le ε p' (fun j => (hh j).1) X₀ j
    have h2 : 0 ≤ √(∫ y, ‖y‖ ^ 2 ∂p'.meas) := Real.sqrt_nonneg _
    have h3 : Real.exp (time h j) * (‖X₀‖ + √(∫ y, ‖y‖ ^ 2 ∂p'.meas)) ≤ Real.exp T * (√A + c + 2) :=
      mul_le_mul (Real.exp_le_exp.2 hj) (by linarith) (by positivity) (Real.exp_pos _).le
    linarith
  have key := norm_labelIterate_sub_sq_le hm hp (p' := p') hZ (T := T) (B := B)
    (θ := dist p' p + √(4 * B * dist p' p / (m * ε.1))) hh X₀
    (fun t ht => (norm_drift_le ε p _).trans (by linarith [hZn t ht])) (fun j hj => by
      have h1 := hXn j hj
      refine ⟨(norm_drift_le ε p _).trans (by linarith), (norm_drift_le ε p' _).trans (by linarith),
        (norm_drift_target_sub_le hm hp p' _).trans ?_⟩
      have h2 : ‖labelIterate ε p' h X₀ j‖ ≤ B := by linarith
      gcongr) k hk
  have hdist : dist (iterate ε p' h q₀ k) (q (time h k)) ≤ ‖labelIterate ε p' h X₀ k - Z (time h k)‖ := by
    have h2 := dist_lawOf_le (labelIterate ε p' h X₀ k) (Z (time h k))
    rwa [lawOf_labelIterate, hX₀, ← hZq _ (time_nonneg (fun j => (hh j).1) k)] at h2
  rw [hZ0, hd, ← hK] at key
  have hr0 : 0 ≤ dist p' p := dist_nonneg
  have ht0 := time_nonneg (fun j => (hh j).1) k
  generalize ‖labelIterate ε p' h X₀ k - Z (time h k)‖ = D at key hdist
  have hd0 : 0 ≤ dist (iterate ε p' h q₀ k) (q (time h k)) := dist_nonneg
  generalize dist (iterate ε p' h q₀ k) (q (time h k)) = D' at hdist hd0 ⊢
  generalize dist p' p = r at *
  generalize dist q₀ (q 0) = δ at *
  have hEC : 4 * K * τ ^ 2 * B ^ 2 + 4 * τ * B ^ 2 + (r + √(4 * B * r / (m * ε.1))) ^ 2 ≤ C₁ * (r + τ) := by
    have h3 : √(4 * B * r / (m * ε.1)) ^ 2 = 4 * B * r * K := by
      rw [Real.sq_sqrt (by positivity), hK, div_eq_mul_inv]
    have h2 : (r + √(4 * B * r / (m * ε.1))) ^ 2 ≤ 2 * r ^ 2 + 2 * (4 * B * r * K) := by
      rw [← h3]; nlinarith [sq_nonneg (r - √(4 * B * r / (m * ε.1)))]
    have h4 : r ^ 2 ≤ r := by nlinarith
    have h5 : τ ^ 2 ≤ τ := by nlinarith
    have h6 : 4 * K * τ ^ 2 * B ^ 2 ≤ 4 * K * τ * B ^ 2 := by gcongr
    have h7 : 0 ≤ (4 * K + 4) * B ^ 2 * r := by positivity
    have h8 : 0 ≤ (2 + 8 * B * K) * τ := by positivity
    rw [hC₁]
    linarith
  have hE0 : 0 ≤ 4 * K * τ ^ 2 * B ^ 2 + 4 * τ * B ^ 2 + (r + √(4 * B * r / (m * ε.1))) ^ 2 := by positivity
  generalize 4 * K * τ ^ 2 * B ^ 2 + 4 * τ * B ^ 2 + (r + √(4 * B * r / (m * ε.1))) ^ 2 = E at *
  have h9 : E / (4 * K + 1) ≤ E := div_le_self hE0 (by linarith)
  have h10 : 0 ≤ E / (4 * K + 1) := by positivity
  have h11 : Real.exp ((4 * K + 1) * time h k) ≤ Real.exp ((4 * K + 1) * T) := by gcongr
  have h12 : δ ^ 2 + E / (4 * K + 1) ≤ (1 + C₁) * (δ ^ 2 + r + τ) := by
    have h13 : 0 ≤ C₁ * δ ^ 2 := by positivity
    linarith
  calc D' ^ 2 ≤ D ^ 2 := by gcongr
    _ ≤ Real.exp ((4 * K + 1) * time h k) * (δ ^ 2 + E / (4 * K + 1)) := by linarith
    _ ≤ Real.exp ((4 * K + 1) * T) * ((1 + C₁) * (δ ^ 2 + r + τ)) :=
        mul_le_mul h11 h12 (by positivity) (Real.exp_pos _).le
    _ = _ := by ring

end SGF
