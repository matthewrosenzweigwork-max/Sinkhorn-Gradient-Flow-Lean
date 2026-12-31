module
public import SinkhornGradientFlow.Strict.Groups

/-! # The basin of a strict finite equilibrium

The common form of the arguments for Lemma 5.1 and Theorem 5.2 (l. 5520–5727 and 5815–5880). The labels are split into groups
of nearly the masses `a_i` and a remainder; the target and the coefficient may differ slightly from those of the
equilibrium. Every group stays close to a deterministic center near `z_i` for all steps up to `h_*`. The centers are
unforced particles moving in the true velocity field. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {n : ℕ} {a : Weights n} {z : Fin n → V} {κ : ℝ}

/-- a common radius on which the derivative of the velocity field of `s` is almost constant -/
theorem exists_radius (hp : HasGaussianMoment p.meas) (z : Fin n → V) {e r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∃ r₁ > 0, r₁ ≤ r ∧ ∀ i, ∀ x ∈ Metric.closedBall (z i) r₁, ‖fderiv ℝ (velocity ε (discrete a z) p) x -
      fderiv ℝ (velocity ε (discrete a z) p) (z i)‖ ≤ e := by
  have h1 : Continuous (fderiv ℝ (velocity ε (discrete a z) p)) :=
    continuousOn_univ.1 (analyticOnNhd_velocity ε (discrete a z) hp).fderiv.continuousOn
  choose ρ hρ hρ' using fun i => Metric.continuousAt_iff.1 (h1.continuousAt (x := z i)) e he
  obtain ⟨t, ht0, ht⟩ : ∃ t > 0, ∀ i, t < ρ i := by
    have := (eventually_all.2 fun i => gt_mem_nhds (hρ i) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, t < ρ i)
    obtain ⟨t, h2, h3⟩ := ((this.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), _).exists
    exact ⟨t, h3, h2⟩
  refine ⟨min t r, lt_min ht0 hr, min_le_right _ _, fun i x hx => ?_⟩
  rw [← dist_eq_norm]
  exact (hρ' i ((Metric.mem_closedBall.1 hx).trans_lt ((min_le_left _ _).trans_lt (ht i)))).le

/-- linearization of `𝒱` at the equilibrium in the weighted norm -/
theorem exists_linear_radius (hs : IsStrictEquilibrium ε p z a.1 (discrete a z) κ) {e : ℝ}
    (he : 0 < e) : ∃ R₀ > 0, ∀ b : Fin n → V, weightedNorm a b ≤ R₀ →
      weightedNorm a (centerVelocity ε p a (z + b) - fderiv ℝ (centerVelocity ε p a) z b) ≤ e * weightedNorm a b := by
  set S := ∑ i, (√(a.1 i))⁻¹ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => inv_nonneg.2 (Real.sqrt_nonneg _)
  have h1 := (hasFDerivAt_iff_isLittleO.1 (hasFDerivAt_centerVelocity ε p hs.weight_pos z)).def (c := e / (S + 1)) (by positivity)
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h0 : centerVelocity ε p a z = 0 := funext hs.zero
  refine ⟨ρ / (2 * (S + 1)), by positivity, fun b hb => ?_⟩
  have h3 := norm_le_mul_weightedNorm hs.weight_pos b
  rw [← hS] at h3
  have h4 : ‖b‖ < ρ := by
    refine h3.trans_lt ((mul_le_mul_of_nonneg_left hb hS0).trans_lt ?_)
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have h5 := @h2 (z + b) (by simpa using h4)
  rw [h0, sub_zero, add_sub_cancel_left] at h5
  have h6 : e / (S + 1) * ‖b‖ ≤ e * weightedNorm a b := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h3 he.le
    nlinarith [mul_nonneg he.le (weightedNorm_nonneg a b)]
  exact weightedNorm_le a _ (mul_nonneg he.le (weightedNorm_nonneg a b)) fun i => (norm_le_pi_norm _ i).trans (h5.trans h6)

/-- the recursion for the weighted distance of the centers -/
theorem weightedNorm_center_step (hp : HasGaussianMoment p.meas) (hs : IsStrictEquilibrium ε p z a.1 (discrete a z) κ) {hs' : ℝ}
    (hh : 0 < hs') (hh2 : hs' < 2 / forceBound ε p a z) {c h R : ℝ} (hc : gapRate κ (forceBound ε p a z) hs' = 2 * c)
    (h0 : 0 < h) (h1 : h ≤ hs') (hq : 0 ≤ 1 - c * h) {β E : Fin n → V} (hβ : weightedNorm a β ≤ R)
    (hJ : weightedNorm a (centerVelocity ε p a (z + β) - fderiv ℝ (centerVelocity ε p a) z β) ≤ c * weightedNorm a β)
    (hE : weightedNorm a E ≤ c * R) :
    weightedNorm a ((β + h • fderiv ℝ (centerVelocity ε p a) z β) +
      (h • (centerVelocity ε p a (z + β) - fderiv ℝ (centerVelocity ε p a) z β) + h • E)) ≤ R := by
  have n1 := weightedNorm_step_le hp hs hh hh2 h0 h1 β
  rw [hc] at n1
  refine (weightedNorm_add_le _ _ _).trans ((add_le_add n1 (weightedNorm_add_le _ _ _)).trans ?_)
  rw [weightedNorm_smul, weightedNorm_smul, abs_of_pos h0]
  have n4 := mul_le_mul_of_nonneg_left hJ h0.le
  have n5 := mul_le_mul_of_nonneg_left hE h0.le
  have n6 := mul_le_mul_of_nonneg_left hβ hq
  nlinarith

/-- the recursion for the distance to the centers -/
theorem decay_step {c c₀ b h t y f : ℝ} (hc : 0 < c) (hc₀ : 0 ≤ c₀) (h0 : 0 < h) (hq : 0 ≤ 1 - c * h)
    (hy : y ≤ c₀ * Real.exp (-c * t) + b / c) (hf : f ≤ b) :
    (1 - c * h) * y + h * f ≤ c₀ * Real.exp (-c * (t + h)) + b / c := by
  have m4 := mul_le_mul_of_nonneg_left hf h0.le
  have m5 := mul_le_mul_of_nonneg_left hy hq
  have m6 : (1 - c * h) * Real.exp (-c * t) ≤ Real.exp (-c * (t + h)) := by
    rw [mul_add, Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (-c * h)]
  have m7 := mul_le_mul_of_nonneg_left m6 hc₀
  have e5 : (1 - c * h) * (b / c) = b / c - h * b := by field_simp
  rw [mul_add, e5, mul_left_comm] at m5
  linarith

theorem exists_basin (hp : HasGaussianMoment p.meas) (hs : IsStrictEquilibrium ε p z a.1 (discrete a z) κ) {hs' : ℝ}
    (hh : 0 < hs') (hh2 : hs' < 2 / forceBound ε p a z) {r : ℝ} (hr : 0 < r) {lam : ℝ} (hl : 0 < lam) (K : ℝ≥0) :
    ∃ δ c c₀ : ℝ, 0 < δ ∧ 0 < c ∧ 0 < c₀ ∧ c₀ + δ / c ≤ r / 4 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : Fin n → Set Ω),
        (∀ i, MeasurableSet (G i)) → Pairwise (Function.onFun Disjoint G) → (∀ i, a.1 i - δ ≤ P.real (G i)) →
      ∀ (ε' : Coeff) (p' : PTwo V), |ε'.1 - ε.1| ≤ δ → dist p' p ≤ δ →
        ∫⁻ y, ENNReal.ofReal (Real.exp (lam * ‖y‖ ^ 2)) ∂p'.meas ≤ K →
      ∀ (X : ℕ → Ω → V) (q : ℕ → PTwo V) (f : ℕ → Ω → V) (h : ℕ → ℝ) (F : Set Ω) (b : ℝ),
        (∀ k, MeasurePreserving (X k) P (q k).meas) → (∀ k, 0 < h k ∧ h k ≤ hs') → 0 ≤ b → b ≤ δ → (∀ᵐ w ∂P, w ∈ F) →
        (∀ i, ∀ w ∈ F, w ∈ G i → ‖X 0 w - z i‖ ≤ c₀) →
        (∀ i k, ∀ w ∈ F, w ∈ G i → ‖f k w‖ ≤ b ∧ X (k + 1) w = X k w + h k • (velocity ε' (q k) p' (X k w) + f k w)) →
        ∃ C : ℕ → Fin n → V, ∀ k i, ‖C k i - z i‖ ≤ r / 2 ∧
          ∀ w ∈ F, w ∈ G i → ‖X k w - C k i‖ ≤ c₀ * Real.exp (-c * time h k) + b / c := by
  obtain ⟨hΛ, hΛ2⟩ := gapRate_facts (ε := ε) (p := p) (a := a) (z := z) hh hh2
  set c := gapRate κ (forceBound ε p a z) hs' / 2 with hc
  have hc1 : gapRate κ (forceBound ε p a z) hs' = 2 * c := by rw [hc]; ring
  have hc0 : 0 < c := half_pos (gapRate_pos hs.rate_pos hh hΛ2)
  have hch : ∀ h, 0 < h → h ≤ hs' → 0 ≤ 1 - c * h := fun h h0 h1 => by
    have := gapRate_mul_lt_one (κ := κ) hΛ hh h0 h1
    rw [hc1] at this
    nlinarith [mul_pos hc0 h0]
  -- constants
  obtain ⟨r₁, hr₁, hr₁r, hD⟩ := exists_radius (ε := ε) (a := a) hp z (half_pos hc0) hr
  obtain ⟨R₀, hR₀, hJ⟩ := exists_linear_radius hs hc0
  set R := ‖z‖ + r₁ with hR
  obtain ⟨δ₁, hδ₁, H1⟩ := exists_uniform_velocity_close ε hp R hl K (half_pos hc0)
  set S := ∑ i, (√(a.1 i))⁻¹ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => inv_nonneg.2 (Real.sqrt_nonneg _)
  set ρ := min (r₁ / 2) (δ₁ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hr₁) (half_pos hδ₁)
  set R₁ := min R₀ (ρ / (S + 1)) with hR₁
  have hR₁0 : 0 < R₁ := lt_min hR₀ (by positivity)
  obtain ⟨δ₂, hδ₂, H2⟩ := exists_uniform_velocity_close ε hp R hl K (mul_pos hc0 hR₁0)
  set δ₃ := min (min (r₁ / 2) (δ₁ / 2)) (min δ₂ r) with hδ₃
  have hδ₃0 : 0 < δ₃ := lt_min hρ0 (lt_min hδ₂ hr)
  have hδ₃1 : δ₃ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₃2 : δ₃ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃3 : δ₃ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃4 : δ₃ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  set c₀ := δ₃ / 8 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set δ := min (min δ₁ δ₂) (min (c * c₀) (c₀ / (n + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min (by positivity) (by positivity))
  have hδa : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ / c ≤ c₀ := (div_le_iff₀' hc0).2 ((min_le_right _ _).trans (min_le_left _ _))
  have hδd : 2 * n * δ ≤ 2 * c₀ := by
    have h1 : δ ≤ c₀ / (n + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨δ, c, c₀, hδ0, hc0, hc₀0, by linarith, ?_⟩
  intro Ω _ P _ G hG hdis hm ε' p' hε' hp' hmom X q f h F b hX hh' hb0 hb hF hX0 hstep
  have hG' : HasGaussianMoment p'.meas := hasGaussianMoment_of_lintegral_le hl ENNReal.coe_ne_top hmom
  have hzR : ∀ i, Metric.closedBall (z i) r₁ ⊆ Metric.closedBall 0 R := fun i => by
    refine Metric.closedBall_subset_closedBall' ?_
    rw [dist_zero_right, hR, add_comm]
    exact add_le_add_left (norm_le_pi_norm z i) _
  -- the centers
  let C : ℕ → Fin n → V := fun k => Nat.rec z (fun k u i => u i + h k • velocity ε' (q k) p' (u i)) k
  have hC0 : C 0 = z := rfl
  have hC1 : ∀ k i, C (k + 1) i = C k i + h k • velocity ε' (q k) p' (C k i) := fun k i => rfl
  have hcoord : ∀ u : Fin n → V, weightedNorm a (u - z) ≤ R₁ → ∀ i, ‖u i - z i‖ ≤ ρ := fun u hu i => by
    refine (norm_le_pi_norm (u - z) i).trans ((norm_le_mul_weightedNorm hs.weight_pos (u - z)).trans ?_)
    rw [← hS]
    have h1 := hu.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [weightedNorm_nonneg a (u - z)]
  have hρ1 : ρ ≤ r₁ / 2 := min_le_left _ _
  have hρ2 : ρ ≤ δ₁ / 2 := min_le_right _ _
  have ht0 : ∀ k, 0 ≤ time h k := fun k => Finset.sum_nonneg fun j _ => (hh' j).1.le
  have hy : ∀ k, c₀ * Real.exp (-c * time h k) + b / c ≤ δ₃ / 4 := fun k => by
    have h1 : Real.exp (-c * time h k) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht0 k])
    have h2 : b / c ≤ δ / c := div_le_div_of_nonneg_right hb hc0.le
    nlinarith
  have key : ∀ k, weightedNorm a (C k - z) ≤ R₁ ∧
      ∀ i, ∀ w ∈ F, w ∈ G i → ‖X k w - C k i‖ ≤ c₀ * Real.exp (-c * time h k) + b / c := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [hC0, sub_self]; simpa [weightedNorm] using hR₁0.le, fun i w hw hi => (hX0 i w hw hi).trans ?_⟩
      simp only [time, Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
      exact le_add_of_nonneg_right (div_nonneg hb0 hc0.le)
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hcC := hcoord (C k) ih1
      obtain ⟨h0, h1⟩ := hh' k
      have hq1 := hch (h k) h0 h1
      set W := velocity ε' (q k) p' with hW
      have hball : ∀ i, C k i ∈ Metric.closedBall (z i) r₁ := fun i => by
        rw [mem_closedBall_iff_norm]; linarith [hcC i]
      -- comparison with the law of the centers and with `s`
      have w1 : IsWeaklyClose (q k) (discrete a (C k)) δ₂ := fun φ hφ hL =>
        (isWeaklyClose_of_groups hG hdis hδ0.le hm (hX k) (C k) (σ := δ₃ / 4) (by positivity)
          (hF.mono fun w hw i hi => (ih2 i w hw hi).trans (hy k)) φ hφ hL).trans (by linarith)
      have w2 : IsWeaklyClose (q k) (discrete a z) δ₁ := fun φ hφ hL =>
        (isWeaklyClose_of_groups hG hdis hδ0.le hm (hX k) z (σ := δ₃ / 4 + ρ) (by positivity)
          (hF.mono fun w hw i hi => (norm_sub_le_norm_sub_add_norm_sub _ (C k i) _).trans
            (add_le_add ((ih2 i w hw hi).trans (hy k)) (hcC i))) φ hφ hL).trans (by linarith)
      have v1 := H2 ε' p' (q k) (discrete a (C k)) (hε'.trans hδb) (hp'.trans hδb) hmom
        (discrete_compl_eq_zero a Metric.isClosed_closedBall.measurableSet fun i => hzR i (hball i)) w1
      have v2 := H1 ε' p' (q k) (discrete a z) (hε'.trans hδa) (hp'.trans hδa) hmom
        (discrete_compl_eq_zero a Metric.isClosed_closedBall.measurableSet fun i => hzR i (Metric.mem_closedBall_self hr₁.le)) w2
      constructor
      · -- the centers
        set β := C k - z with hβ
        have e1 : z + β = C k := by rw [hβ]; abel
        have e2 : C (k + 1) - z = (β + h k • fderiv ℝ (centerVelocity ε p a) z β) +
            (h k • (centerVelocity ε p a (z + β) - fderiv ℝ (centerVelocity ε p a) z β) +
              h k • (fun i => W (C k i) - centerVelocity ε p a (C k) i)) := by
          rw [e1]
          funext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hC1, hβ, smul_sub]
          abel
        rw [e2]
        exact weightedNorm_center_step hp hs hh hh2 hc1 h0 h1 hq1 ih1 (hJ β (ih1.trans (min_le_left _ _)))
          (weightedNorm_le a _ (mul_pos hc0 hR₁0).le fun i => (v1 (C k i) (hzR i (hball i))).1)
      · -- the groups
        intro i w hw hi
        obtain ⟨hf, hXs⟩ := hstep i k w hw hi
        have m1 : X k w ∈ Metric.closedBall (z i) r₁ := by
          rw [mem_closedBall_iff_norm]
          refine (norm_sub_le_norm_sub_add_norm_sub _ (C k i) _).trans ?_
          linarith [(ih2 i w hw hi).trans (hy k), hcC i]
        have m2 : ‖(X k w + h k • W (X k w)) - (C k i + h k • W (C k i))‖ ≤ (1 - c * h k) * ‖X k w - C k i‖ := by
          refine norm_step_sub_le (differentiable_velocity ε' (q k) hG') (D := fderiv ℝ (velocity ε (discrete a z) p) (z i))
            h0 (convex_closedBall (z i) r₁) (fun x hx => ?_) (fun v => ?_) hq1 m1 (hball i)
          · refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (velocity ε (discrete a z) p) x) _).trans ?_
            exact (add_le_add (v2 x (hzR i hx)).2 (hD i x hx)).trans (le_of_eq (add_halves c))
          · rw [← hc1]; exact norm_group_step_le hp hs hh hh2 h0 h1 i v
        have e3 : X (k + 1) w - C (k + 1) i = ((X k w + h k • W (X k w)) - (C k i + h k • W (C k i))) + h k • f k w := by
          rw [hXs, hC1, smul_add]; abel
        have e4 : time h (k + 1) = time h k + h k := Finset.sum_range_succ _ _
        rw [e3, e4]
        refine (norm_add_le _ _).trans ((add_le_add_left m2 _).trans ?_)
        rw [norm_smul, Real.norm_of_nonneg h0.le]
        exact decay_step hc0 hc₀0.le h0 hq1 (ih2 i w hw hi) hf
  exact ⟨C, fun k i => ⟨(hcoord _ (key k).1 i).trans (by linarith), (key k).2 i⟩⟩

end SGF
