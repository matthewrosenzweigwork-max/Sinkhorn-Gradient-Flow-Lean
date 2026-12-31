module
public import SinkhornGradientFlow.Flow.DelayFactors

/-! # Long delays in high dimension

The proof of Proposition 2.4 (manuscript lines 4825–4918). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

/-- the size of the dimension from which the estimates hold -/
theorem eventually_dim {k₁ k₂ K r : ℝ} (h1 : 0 < k₁) (h2 : 0 < k₂) (hr : 0 < r) :
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ d * (K * Real.exp (-(k₁ * (d : ℝ) ^ (1 / 3 : ℝ)))) ≤ (r / 2) ^ 2 ∧
      Real.exp (-(k₂ * (d : ℝ) ^ (1 / 3 : ℝ))) ≤ r / 2 := by
  have hy : Tendsto (fun d : ℕ => (d : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp (hy.const_mul_atTop h1)).const_mul (K / k₁ ^ 3)
  have h4 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp (hy.const_mul_atTop h2)
  rw [mul_zero] at h3
  filter_upwards [eventually_gt_atTop 0, h3.eventually_lt_const (sq_pos_of_pos (half_pos hr)),
    h4.eventually_lt_const (half_pos hr)] with d hd h3 h4
  refine ⟨hd, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) h3.le
    have e : ((d : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]; norm_num
    simp only [Function.comp, mul_pow, e]
    field_simp
  · simpa using h4.le

/-- **Proposition 2.4** -/
theorem delay_aux (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hm1 : m < 1) (hL : 1 < L) :
    ∃ U : ℕ → ℝ → ℝ, (∀ i, AnalyticOnNhd ℝ (U i) univ ∧ (∀ x, U i (-x) = U i x) ∧
        (∀ x, m ≤ iteratedDeriv 2 (U i) x ∧ iteratedDeriv 2 (U i) x ≤ L) ∧
        ∫ x, Real.exp (-U i x) = 1 ∧ ∫ x, x ^ 2 * Real.exp (-U i x) = 1) ∧
      ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧ ∀ᶠ d : ℕ in atTop, ∃ φ : E d → ℝ, IsTest φ ∧
        ∀ P γ : PTwo (E d), HasPotential P (fun x => ∑ i : Fin d, U i (x i)) →
          γ.meas = stdGaussian (E d) → ∀ q₀ p, (q₀, p) = (P, γ) ∨ (q₀, p) = (γ, P) →
          ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ →
          ∀ t, 0 ≤ t → t ≤ Real.exp (c * (d : ℝ) ^ (1 / 3 : ℝ)) →
            η ≤ |gap φ (q t) p| ∧
            1 - C * Real.exp (-c * (d : ℝ) ^ (1 / 3 : ℝ)) ≤
              ⨆ A : {A : Set (E d) // MeasurableSet A}, |(q t).meas.real A.1 - p.meas.real A.1| := by
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isCorrelation ε one_pos
  obtain ⟨a₀, ha₀, C₁, hC₁, ν₀, hν₀, H⟩ := scalar_delay_travel ε hm1 hL hρ
  have hν0 : 0 < ν₀ := by linarith
  have hfr (i : ℕ) := le_delayFreq hν₀ i
  choose U hU hlaw using fun i : ℕ => H (delayFreq ν₀ i) (hfr i)
  refine ⟨U, hU, ?_⟩
  set κ := (1 - ρ ^ 2) / 2 with hκ
  have hκ0 : 0 < κ := by have := hρ.sq_lt_one; rw [hκ]; linarith
  set r := min (1 / 8) (a₀ / (24 * ν₀ ^ 3)) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  have hr2 : 4 * r ≤ a₀ / (6 * ν₀ ^ 3) := by
    have : r ≤ a₀ / (24 * ν₀ ^ 3) := min_le_right _ _
    calc 4 * r ≤ 4 * (a₀ / (24 * ν₀ ^ 3)) := by linarith
      _ = _ := by field_simp; norm_num
  have hk1 : 0 < κ * ν₀ ^ 2 / 4 := by positivity
  have hk2 : 0 < r ^ 2 * ν₀ ^ 2 / 16 := by positivity
  refine ⟨min (κ * ν₀ ^ 2 / 4) (r ^ 2 * ν₀ ^ 2 / 16), 2, r / 2, lt_min hk1 hk2, two_pos, half_pos hr0, ?_⟩
  set c := min (κ * ν₀ ^ 2 / 4) (r ^ 2 * ν₀ ^ 2 / 16) with hc
  -- the laws on the line
  obtain ⟨γ₁, hγ₁⟩ := exists_standard_line
  choose P₁ hP₁ using fun i : ℕ => exists_law_of_pot (hU i).2.2.2.1 (hU i).2.2.2.2
  filter_upwards [eventually_dim (K := C₁ * a₀) hk1 hk2 hr0] with d ⟨hd, hd1, hd2⟩
  set y := (d : ℝ) ^ (1 / 3 : ℝ) with hy
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hy0 : 0 < y := Real.rpow_pos_of_pos hdR _
  set J := upperHalf d
  have hJ : J.Nonempty := by
    have := le_card_upperHalf d
    exact Finset.card_pos.1 (by exact_mod_cast (by linarith : (0 : ℝ) < (upperHalf d).card))
  set n : Fin d → ℝ := fun i => delayFreq ν₀ i with hn
  have hn1 (i : Fin d) : 1 ≤ n i := hν₀.trans (hfr i)
  have hn0 (i : Fin d) : 0 < n i := by linarith [hn1 i]
  set e : Fin d → ℝ := fun i => ∫ x, Real.cos (n i * x) ∂γ₁.meas
  set M := ν₀ ^ 2 * y / 2 with hM
  have hM0 : 0 < M := by positivity
  have hnM (i : Fin d) (hi : i ∈ J) : M ≤ n i ^ 2 := le_delayFreq_sq (mem_upperHalf.1 hi)
  refine ⟨clampHalf (delayTest J n e), isTest_clampHalf (lipschitzWith_delayTest hn0), ?_⟩
  intro P γ hP hγ q₀ p hpair q hq hq0 t ht htT
  -- the product structure
  set A : Fin d → PTwo ℝ := fun i => P₁ i
  set G : Fin d → PTwo ℝ := fun _ => γ₁
  have hPA : P = piLaw A := PTwo.ext_meas (hP.trans
    (hasPotential_piLaw (fun i => (contDiff_of_analytic (hU i).1).continuous.measurable) fun i => hP₁ i).symm)
  have hγG : γ = piLaw G := PTwo.ext_meas (by rw [hγ, piLaw_meas, ← map_pi_eq_stdGaussian]; simp only [G, hγ₁])
  -- the means
  have mG : testMean J n e G = 0 := Finset.sum_eq_zero fun i _ => by simp [G, e]
  have mA : 4 * r ≤ testMean J n e A := by
    have key (i : Fin d) : (a₀ / (3 * ν₀ ^ 3)) / d ≤
        (√d)⁻¹ * ((∫ y, Real.cos (n i * y) ∂(A i).meas - e i) / n i) := by
      have h1 := (hlaw i (P₁ i) γ₁ (hP₁ i) hγ₁).1
      have h2 : n i ^ 3 ≤ ν₀ ^ 3 * √d := by
        rw [show n i ^ 3 = _ from delayFreq_cube ν₀ i]
        have : ((i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast i.2
        gcongr
      have h3 := hn0 i
      have h4 : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdR
      calc (a₀ / (3 * ν₀ ^ 3)) / d = (√d)⁻¹ * (a₀ / (3 * (ν₀ ^ 3 * √d))) := by
            have h5 : (d : ℝ) = √d * √d := (Real.mul_self_sqrt hdR.le).symm
            rw [div_div, show 3 * ν₀ ^ 3 * (d : ℝ) = 3 * ν₀ ^ 3 * (√d * √d) by rw [← h5]]
            field_simp
        _ ≤ (√d)⁻¹ * (a₀ / (3 * n i ^ 3)) := by gcongr
        _ = (√d)⁻¹ * (a₀ / (3 * n i ^ 2) / n i) := by congr 1; field_simp
        _ ≤ _ := by gcongr
    calc 4 * r ≤ a₀ / (6 * ν₀ ^ 3) := hr2
      _ = (d / 2 : ℝ) * ((a₀ / (3 * ν₀ ^ 3)) / d) := by field_simp; norm_num
      _ ≤ J.card * ((a₀ / (3 * ν₀ ^ 3)) / d) := by gcongr; exact le_card_upperHalf d
      _ = ∑ i ∈ J, (a₀ / (3 * ν₀ ^ 3)) / d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => key i
  -- the displacement of the mean
  have disp {R S : Fin d → PTwo ℝ} (hRS : ∀ i : Fin d, (R i, S i) = (P₁ i, γ₁) ∨ (R i, S i) = (γ₁, P₁ i))
      {Q : Fin d → ℝ → PTwo ℝ} (hQ : ∀ i, IsFlow (fun _ => ε) (S i) (Q i) ∧ Q i 0 = R i) :
      |testMean J n e (fun i => Q i t) - testMean J n e R| ≤ r / 2 := by
    set D := √(C₁ * a₀ * Real.exp (-(κ * ν₀ ^ 2 / 4 * y)))
    have hD : D ^ 2 = C₁ * a₀ * Real.exp (-(κ * ν₀ ^ 2 / 4 * y)) := Real.sq_sqrt (by positivity)
    refine (abs_testMean_sub_le hn0 (Real.sqrt_nonneg _) fun i hi => ?_).trans (b := √d * D) ?_
    · have h1 := (hlaw i (P₁ i) γ₁ (hP₁ i) hγ₁).2.2 (R i) (S i) (hRS i) (Q i) (hQ i).1 (hQ i).2 t ht
      rw [(hQ i).2] at h1
      refine abs_le_of_sq_le_sq' (h1.trans ?_) (Real.sqrt_nonneg _) |>.2
      rw [hD]
      have h2 : ((n i) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hn1 i))
      have h3 : t * Real.exp (-(κ * n i ^ 2)) ≤ Real.exp (-(κ * ν₀ ^ 2 / 4 * y)) := by
        calc _ ≤ Real.exp (c * y) * Real.exp (-(κ * M)) := by
              gcongr; exact hnM i hi
          _ = Real.exp (c * y - κ * M) := by rw [← Real.exp_add]; congr 1
          _ ≤ _ := by
              refine Real.exp_le_exp.2 ?_
              have : c * y ≤ κ * ν₀ ^ 2 / 4 * y := by gcongr; exact min_le_left _ _
              rw [hM]; linarith
      calc C₁ * a₀ * t * ((delayFreq ν₀ i) ^ 2)⁻¹ * Real.exp (-(κ * delayFreq ν₀ i ^ 2))
          = C₁ * a₀ * (((n i) ^ 2)⁻¹ * (t * Real.exp (-(κ * n i ^ 2)))) := by ring
        _ ≤ C₁ * a₀ * (1 * Real.exp (-(κ * ν₀ ^ 2 / 4 * y))) := by gcongr
        _ = _ := by ring
    · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt hdR.le, hD]
      exact hd1
  -- the exceptional probability
  set τ := Real.exp (-(r ^ 2 * ν₀ ^ 2 / 16 * y)) with hτ
  have hτ1 : Real.exp (-((r / 2) ^ 2 * M / 2)) ≤ τ := Real.exp_le_exp.2 (by rw [hM]; linarith)
  have hτ2 : τ ≤ Real.exp (-c * y) := by
    refine Real.exp_le_exp.2 ?_
    have : c * y ≤ r ^ 2 * ν₀ ^ 2 / 16 * y := by gcongr; exact min_le_right _ _
    linarith
  have mS : MeasurableSet {x : E d | 2 * r < delayTest J n e x} :=
    (isOpen_lt continuous_const (lipschitzWith_delayTest hn0).continuous).measurableSet
  have hsup {μ ν : PTwo (E d)} {S : Set (E d)} (hS : MeasurableSet S) :
      |μ.meas.real S - ν.meas.real S| ≤
        ⨆ A : {A : Set (E d) // MeasurableSet A}, |μ.meas.real A.1 - ν.meas.real A.1| := by
    refine le_ciSup (f := fun A : {A : Set (E d) // MeasurableSet A} => |μ.meas.real A.1 - ν.meas.real A.1|)
      ⟨1, ?_⟩ ⟨S, hS⟩
    rintro _ ⟨A, rfl⟩
    have h1 : μ.meas.real A.1 ≤ 1 := measureReal_le_one
    have h2 : ν.meas.real A.1 ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ μ.meas.real A.1 := measureReal_nonneg
    have h4 : 0 ≤ ν.meas.real A.1 := measureReal_nonneg
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases hpair with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · -- from the product to the Gaussian law
    obtain ⟨Q, hQ, hqQ⟩ := IsFlow.eq_piLaw (r := A) one_pos (fun _ : Fin d => contDiff_of_analytic
      (analyticOnNhd_delayPot (a := 0) (c := 0) (n := 0) (by norm_num))) (fun _ => one_le_deriv_standard)
      (fun _ => hasPotential_standard hγ₁) (hγG ▸ hq) (hq0.trans hPA)
    have h1 := abs_le.1 (disp (R := A) (S := G) (fun i => Or.inl rfl) hQ)
    obtain ⟨h2, h3⟩ := delay_of_means (e := e) hJ hn0 hM0 hnM hr0 hr1 hτ1 (A := fun i => Q i t) (B := G)
      (by linarith) (by rw [mG]; positivity)
    rw [← hqQ t ht, ← hγG] at h2 h3
    refine ⟨?_, ?_⟩
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) ((le_abs_self _).trans (hsup mS))
  · -- from the Gaussian law to the product
    obtain ⟨Q, hQ, hqQ⟩ := IsFlow.eq_piLaw (r := G) hm (fun i : Fin d => contDiff_of_analytic (hU i).1)
      (fun i x => ((hU i).2.2.1 x).1) (fun i => hP₁ i) (hPA ▸ hq) (hq0.trans hγG)
    have h1 := abs_le.1 (disp (R := G) (S := A) (fun i => Or.inr rfl) hQ)
    rw [mG] at h1
    obtain ⟨h2, h3⟩ := delay_of_means (e := e) hJ hn0 hM0 hnM hr0 hr1 hτ1 (A := A) (B := fun i => Q i t)
      (by linarith) (by linarith)
    rw [← hqQ t ht, ← hPA] at h2 h3
    refine ⟨?_, ?_⟩
    · have h4 : gap (clampHalf (delayTest J n e)) (q t) p = -gap (clampHalf (delayTest J n e)) p (q t) := by
        simp only [gap]; ring
      rw [h4, abs_neg]
      exact le_trans (by linarith) (le_abs_self _)
    · refine le_trans ?_ ((le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hsup mS)))
      linarith

end SGF
