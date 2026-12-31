module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Flow.TailLevels
import SinkhornGradientFlow.Flow.SampleExcess
import SinkhornGradientFlow.Flow.GridErrors
import SinkhornGradientFlow.Flow.SampleTailUpper

/-! # The largest observation, final step

Manuscript, lines 12303–12348, (sc:sample-tail): the size of the largest rescaled target observation, the lower bound of the empirical mass and the
upper bound of the excess far out. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

/-- the conclusions for one realisation (l. 12341–12345). `B = τ b_M` is large, `S` is the maximum, and the errors at the points of the grid are small -/
theorem realisation {P ν : PTwo ℝ} {τ C Cm Ce z₀ ξ₀ bM S L : ℝ} {G : Finset ℝ} (hτ : 0 < τ)
    (h0 : 0 < ξ₀) (h1 : ξ₀ ≤ 1) (L0 : 0 ≤ L) (C0 : C ≤ Cm) (Cm0 : 0 ≤ Cm) (Ce0 : 0 ≤ Ce) (Ce1 : 3 / 2 * (Ce + 1 / 4) ≤ Cm) (BC : 3 * Cm ≤ τ * bM) (B1 : 2 ≤ τ * bM)
    (bM0 : 0 < bM) (s2 : τ * bM ≤ C * L)
    (rt : ∀ z z' : ℝ, z₀ ≤ τ * z → z ≤ z' → z' ≤ bM → τ * (z' - z) ≤ 1 / (τ * bM) ^ 2 → P.meas.real (Ici z) ≤ Real.exp (C / (τ * bM)) * P.meas.real (Ici z'))
    (em : ∀ z : ℝ, z₀ ≤ τ * z → ∫ t, τ * max (t - z) 0 ∂P.meas ≤ Ce * P.meas.real (Ici z))
    (g1 : ∀ g ∈ G, z₀ / τ ≤ g ∧ g ≤ (1 - ξ₀ / 2) * bM)
    (g3 : ∀ z ∈ Icc (z₀ / τ) ((1 - ξ₀ / 2) * bM), ∃ g ∈ G, ∃ g' ∈ G, g ≤ z ∧ z ≤ g' ∧ g' - g ≤ 1 / (τ * (τ * bM) ^ 2))
    (y2 : S ≤ (1 + ξ₀ / 4) * bM)
    (y3 : ∀ z ∈ G, |ν.meas.real (Ici z) - P.meas.real (Ici z)| ≤ P.meas.real (Ici z) / 4 ∧
      |∫ t, τ * max (t - z) 0 ∂ν.meas - ∫ t, τ * max (t - z) 0 ∂P.meas| ≤ P.meas.real (Ici z) / 4) :
    τ * S ≤ 2 * Cm * L ∧ ∀ z : ℝ, z₀ ≤ τ * z → z ≤ (1 - ξ₀) * S →
      P.meas.real (Ici z) / 2 ≤ ν.meas.real (Ici z) ∧ ∫ t, max (t - z) 0 ∂ν.meas ≤ 2 * Cm * P.meas.real (Ici z) / τ := by
  have g4 : ∀ z ∈ G, z₀ ≤ τ * z := fun z hz => by have := (g1 z hz).1; rwa [div_le_iff₀ hτ, mul_comm] at this
  refine ⟨?_, fun z hz hzS => ?_⟩
  · have b : τ * bM ≤ Cm * L := s2.trans (by gcongr)
    calc τ * S ≤ τ * ((1 + ξ₀ / 4) * bM) := by gcongr
      _ = (1 + ξ₀ / 4) * (τ * bM) := by ring
      _ ≤ 2 * (τ * bM) := by gcongr; linarith
      _ ≤ 2 * (Cm * L) := by linarith
      _ = _ := by ring
  · have zb : z ≤ (1 - ξ₀ / 2) * bM := by
      refine hzS.trans ?_
      calc (1 - ξ₀) * S ≤ (1 - ξ₀) * ((1 + ξ₀ / 4) * bM) := mul_le_mul_of_nonneg_left y2 (by linarith)
        _ = ((1 - ξ₀) * (1 + ξ₀ / 4)) * bM := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) bM0.le
    obtain ⟨g, hg, g', hg', u1, u2, u3⟩ := g3 z ⟨by rwa [div_le_iff₀ hτ, mul_comm], zb⟩
    have gb : g' ≤ bM := (g1 g' hg').2.trans (by nlinarith)
    have r := rt g g' (g4 g hg) (u1.trans u2) gb (by
      calc τ * (g' - g) ≤ τ * (1 / (τ * (τ * bM) ^ 2)) := by gcongr
        _ = _ := by field_simp)
    have r2 : Real.exp (C / (τ * bM)) ≤ 3 / 2 := by
      have x : C / (τ * bM) ≤ 1 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
      refine (Real.exp_le_exp.2 x).trans ?_
      have k := Real.add_one_le_exp (-(1 / 3 : ℝ))
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at k
      exact k.trans (by norm_num)
    obtain ⟨v1, v2⟩ := interpolate hτ u1 u2 (r.trans (mul_le_mul_of_nonneg_right r2 measureReal_nonneg)) (y3 g' hg').1 (y3 g hg).2 (em g (g4 g hg)) Ce0
    exact ⟨v1, v2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg) hτ.le)⟩

/-- the mean of the excess in the form used for one realisation -/
theorem exists_mean_excess : ∃ Ce z₃ : ℝ, 0 ≤ Ce ∧ ∀ (U : ℝ → ℝ) (p P : PTwo ℝ) (τ : ℝ), IsRankTarget U p → 0 < τ → IsRescaled τ p P →
    ∀ z : ℝ, z₃ ≤ τ * z → ∫ t, τ * max (t - z) 0 ∂P.meas ≤ Ce * P.meas.real (Ici z) := by
  refine ⟨32 * Real.exp 5, 14, by positivity, fun U p P τ h hτ hP z hz => ?_⟩
  have e := rescaled_excess hτ hP 1 z
  simp only [pow_one] at e
  have t := target_excess h (Or.inl rfl) hz
  simp only [pow_one] at t
  rw [e, rescaled_real_Ici hτ hP]
  refine t.trans ?_
  have x : (τ * z) ^ (-((1 : ℕ) : ℤ)) ≤ 1 := by
    rw [zpow_neg]; exact inv_le_one_of_one_le₀ (by rw [Nat.cast_one, zpow_one]; linarith)
  have q := target_real_Ici_pos h (τ * z)
  calc _ ≤ 32 * Real.exp 5 * 1 * p.meas.real (Ici (τ * z)) := by gcongr
    _ = _ := by ring

/-- the grid far out, and the number of its points -/
theorem exists_tail_grid {τ bM z₀ ξ₀ : ℝ} (hτ : 0 < τ) (z0 : 1 ≤ z₀) (h1 : ξ₀ ≤ 1) (h0 : 0 < ξ₀) (Bz : 2 * z₀ ≤ τ * bM) :
    ∃ G : Finset ℝ, (∀ g ∈ G, z₀ / τ ≤ g ∧ g ≤ (1 - ξ₀ / 2) * bM) ∧ (G.card : ℝ) ≤ 3 * (τ * bM) ^ 3 ∧
      ∀ z ∈ Icc (z₀ / τ) ((1 - ξ₀ / 2) * bM), ∃ g ∈ G, ∃ g' ∈ G, g ≤ z ∧ z ≤ g' ∧ g' - g ≤ 1 / (τ * (τ * bM) ^ 2) := by
  set B := τ * bM with hB
  have B1 : 2 ≤ B := by linarith
  obtain ⟨G, g1, g2, g3⟩ := exists_grid (a := z₀ / τ) (b := (1 - ξ₀ / 2) * bM) (h := 1 / (τ * B ^ 2)) (by
    rw [div_le_iff₀ hτ]
    have : (1 - ξ₀ / 2) * bM * τ = (1 - ξ₀ / 2) * B := by rw [hB]; ring
    rw [this]; nlinarith) (by positivity)
  refine ⟨G, g1, g2.trans ?_, g3⟩
  have e : ((1 - ξ₀ / 2) * bM - z₀ / τ) / (1 / (τ * B ^ 2)) = ((1 - ξ₀ / 2) * B - z₀) * B ^ 2 := by rw [hB]; field_simp
  rw [e]
  have a1 : ((1 - ξ₀ / 2) * B - z₀) * B ^ 2 ≤ B * B ^ 2 := by gcongr; nlinarith
  have a2 : (1 : ℝ) ≤ B ^ 3 := one_le_pow₀ (by linarith)
  nlinarith

/-- the three exceptional probabilities -/
theorem exceptional {a a₁ a₂ a₃ Cg C Cm L T Q₁ Q₂ Sg M : ℝ} (M0 : 1 ≤ M) (ha1 : a ≤ a₁) (ha2 : a ≤ a₂) (ha3 : a ≤ a₃) (p1 : M ^ a₂ ≤ Q₁) (p2 : Q₂ ≤ M ^ (-a₁))
    (T0 : 0 ≤ T) (s : T ≤ C * L) (C0 : C ≤ Cm) (Cm0 : 0 ≤ Cm) (L0 : 0 ≤ L) (S0 : 0 ≤ Sg) (Gs : Sg ≤ 3 * T ^ 3 * M ^ (-a₃)) :
    ENNReal.ofReal (Real.exp (-Q₁)) + ENNReal.ofReal Q₂ + ENNReal.ofReal (Cg * Sg) ≤
      ENNReal.ofReal (Real.exp (-M ^ a) + M ^ (-a) + max Cg 0 * (3 * Cm ^ 3) * (L ^ 3 * M ^ (-a))) := by
  have w1 : Real.exp (-Q₁) ≤ Real.exp (-M ^ a) := Real.exp_le_exp.2 (neg_le_neg ((Real.rpow_le_rpow_of_exponent_le M0 ha2).trans p1))
  have w2 : Q₂ ≤ M ^ (-a) := p2.trans (Real.rpow_le_rpow_of_exponent_le M0 (neg_le_neg ha1))
  have x1 : T ≤ Cm * L := s.trans (by gcongr)
  have x2 : M ^ (-a₃) ≤ M ^ (-a) := Real.rpow_le_rpow_of_exponent_le M0 (neg_le_neg ha3)
  have x3 : 0 ≤ M ^ (-a₃) := Real.rpow_nonneg (by linarith) _
  have w3 : Cg * Sg ≤ max Cg 0 * (3 * Cm ^ 3) * (L ^ 3 * M ^ (-a)) := by
    calc Cg * Sg ≤ max Cg 0 * Sg := mul_le_mul_of_nonneg_right (le_max_left _ _) S0
      _ ≤ max Cg 0 * (3 * T ^ 3 * M ^ (-a₃)) := mul_le_mul_of_nonneg_left Gs (le_max_right _ _)
      _ ≤ max Cg 0 * (3 * (Cm * L) ^ 3 * M ^ (-a)) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          gcongr
      _ = _ := by ring
  have x4 : 0 ≤ M ^ (-a) := Real.rpow_nonneg (by linarith) _
  have x5 : 0 ≤ max Cg 0 * (3 * Cm ^ 3) * (L ^ 3 * M ^ (-a)) :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) (mul_nonneg (by positivity) x4)
  rw [ENNReal.ofReal_add (add_nonneg (Real.exp_pos _).le x4) x5, ENNReal.ofReal_add (Real.exp_pos _).le x4]
  exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal w1) (ENNReal.ofReal_le_ofReal w2)) (ENNReal.ofReal_le_ofReal w3)

/-- the statement for the largest observation -/
theorem sample_tail_upper : ∃ c C z₀ : ℝ, 0 < c ∧ ∀ ξ₀ : ℝ, 0 < ξ₀ → ξ₀ ≤ 1 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ δ > 0,
    ∃ n₀ : ℕ, ∀ (U : ℝ → ℝ) (p P : PTwo ℝ), IsRankTarget U p → IsRescaled τ p P →
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (Z : ℕ → Ω → ℝ),
        (∀ j, HasLaw (Z j) P.meas Pr) → iIndepFun Z Pr → ∀ (M : ℕ) [NeZero M], n₀ ≤ M →
          Pr {w | ¬ ((1 / τ ^ 30 ≤ ⨆ j : Fin M, Z j w) ∧
                (c * √(Real.log M) ≤ τ * ⨆ j : Fin M, Z j w) ∧ (τ * (⨆ j : Fin M, Z j w) ≤ C * √(Real.log M)) ∧
                (∀ z : ℝ, z₀ ≤ τ * z → z ≤ (1 - ξ₀) * ⨆ j : Fin M, Z j w →
                  P.meas.real (Ici z) / 2 ≤ (empirical fun j : Fin M => Z j w).meas.real (Ici z) ∧
                  (∫ t, max (t - z) 0 ∂(empirical fun j : Fin M => Z j w).meas) ≤ C * P.meas.real (Ici z) / τ))} ≤
            ENNReal.ofReal δ := by
  obtain ⟨c, C, z₁, hc, hz₁, _, TL⟩ := tail_levels
  obtain ⟨Cg, z₂, hz₂, GE⟩ := grid_errors
  obtain ⟨Ce, z₃, Ce0, EM⟩ := exists_mean_excess
  obtain ⟨Ml, -, HL⟩ := exists_level
  obtain ⟨z₀, z01, z02, z03, z04⟩ : ∃ z₀ : ℝ, z₁ ≤ z₀ ∧ z₂ ≤ z₀ ∧ z₃ ≤ z₀ ∧ 14 ≤ z₀ :=
    ⟨max (max z₁ z₂) (max z₃ 14), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨Cm, C0, Cm0, Ce1⟩ : ∃ Cm : ℝ, C ≤ Cm ∧ 0 ≤ Cm ∧ 3 / 2 * (Ce + 1 / 4) ≤ Cm :=
    ⟨max (max C 0) (3 / 2 * (Ce + 1 / 4)), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  refine ⟨c / 2, 2 * Cm, z₀, by positivity, fun ξ₀ h0 h1 τ hτ ht δ hδ => ?_⟩
  obtain ⟨a₁, ha₁, M₁, T1⟩ := TL ξ₀ h0 h1
  obtain ⟨a₂, ha₂, M₂, T2⟩ := TL 1 one_pos le_rfl
  obtain ⟨a₃, ha₃, M₃, G3⟩ := GE ξ₀ h0 h1
  obtain ⟨a, a0, aa1, aa2, aa3⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ a₁ ∧ a ≤ a₂ ∧ a ≤ a₃ :=
    ⟨min a₁ (min a₂ a₃), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have ev1 : ∀ᶠ M : ℕ in atTop, (2 * z₀ + 2 / τ ^ 30 + 3 * Cm) / c ≤ √(Real.log M) :=
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have ev2 := (tendsto_level_probability (max Cg 0 * (3 * Cm ^ 3)) a0).eventually (gt_mem_nhds hδ)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ev1.and (ev2.and ((eventually_ge_atTop (max M₁ M₂)).and (eventually_ge_atTop (max M₃ (max Ml 1))))))
  refine ⟨n₀, fun U p P h hP Ω _ Pr _ Z hZ hi M _ hM => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hn₀ M hM
  have m4 : max Ml 1 ≤ M := (le_max_right _ _).trans e4
  have M0 : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_right _ _).trans m4
  obtain ⟨bM, hb⟩ := HL U p P τ h hτ hP M ((le_max_left _ _).trans m4)
  obtain ⟨s1, s2, -, p2, -, rt⟩ := T1 U p P τ h hτ hP M ((le_max_left _ _).trans e3) bM hb
  obtain ⟨-, -, p3, -, -, -⟩ := T2 U p P τ h hτ hP M ((le_max_right _ _).trans e3) bM hb
  have sL := Real.sqrt_nonneg (Real.log M)
  have t30 : 0 < 2 / τ ^ 30 := by positivity
  have Bbig : 2 * z₀ + 2 / τ ^ 30 + 3 * Cm ≤ τ * bM := by
    refine le_trans ?_ s1
    rw [div_le_iff₀ hc] at e1; linarith
  have B1 : 2 ≤ τ * bM := by linarith
  have bM0 : 0 < bM := (mul_pos_iff_of_pos_left hτ).1 (by linarith : 0 < τ * bM)
  have bMB : τ * bM ≤ bM := mul_le_of_le_one_left bM0.le ht
  obtain ⟨G, g1, gc, g3⟩ := exists_tail_grid (bM := bM) hτ (by linarith : 1 ≤ z₀) h1 h0 (by linarith)
  have g4 : ∀ z ∈ G, z₀ ≤ τ * z := fun z hz => by have := (g1 z hz).1; rwa [div_le_iff₀ hτ, mul_comm] at this
  obtain ⟨Gp, Gs⟩ := G3 U p P τ h hτ hP Ω Pr Z hZ hi M G fun z hz => z02.trans (g4 z hz)
  have Gs := Gs bM 3 ((le_max_left _ _).trans e4) hb (fun z hz => (g1 z hz).2) gc
  have q1 := (maximum_probability P Ω Pr Z hZ hi M ((1 - 1 / 2) * bM)).1
  have q2 := (maximum_probability P Ω Pr Z hZ hi M ((1 + ξ₀ / 4) * bM)).2
  have S0 : 0 ≤ ∑ z ∈ G, 1 / (M * P.meas.real (Ici z)) := Finset.sum_nonneg fun z _ => by positivity
  have ex := (exceptional (Cg := Cg) M0 aa1 aa2 aa3 p3 p2 (by linarith) s2 C0 Cm0 sL S0 Gs).trans (ENNReal.ofReal_le_ofReal e2.le)
  refine le_trans (measure_mono fun w hw => ?_)
    (((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans ((add_le_add (add_le_add q1 q2) Gp).trans ex))
  by_contra hcon
  simp only [mem_union, not_or, mem_ofPred_eq, not_lt, not_exists, not_and] at hcon
  obtain ⟨⟨y1, y2⟩, y3⟩ := hcon
  obtain ⟨r1, r2⟩ := realisation (ν := empirical fun j : Fin M => Z j w) hτ h0 h1 sL C0 Cm0 Ce0 Ce1 (by linarith) B1 bM0 s2 (fun z z' hz => rt z z' (z01.trans hz))
    (fun z hz => EM U p P τ h hτ hP z (z03.trans hz)) g1 g3 y2 y3
  have y1' : bM / 2 ≤ ⨆ j : Fin M, Z j w := by linarith
  refine hw ⟨?_, ?_, r1, r2⟩
  · have : 1 / τ ^ 30 = 2 / τ ^ 30 / 2 := by ring
    rw [this]; linarith
  · calc c / 2 * √(Real.log M) = (c * √(Real.log M)) / 2 := by ring
      _ ≤ τ * bM / 2 := by linarith
      _ = τ * (bM / 2) := by ring
      _ ≤ _ := by gcongr

end SGF.IterationText
