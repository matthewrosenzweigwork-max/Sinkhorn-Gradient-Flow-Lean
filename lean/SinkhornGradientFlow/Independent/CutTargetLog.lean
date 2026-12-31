module
public import SinkhornGradientFlow.Independent.CutTarget
public import SinkhornGradientFlow.Background.LogRatio
public import SinkhornGradientFlow.Background.CutHigh
public import SinkhornGradientFlow.Flow.AverageLimit

/-! # The log ratio of the target of the array to the background

Manuscript, l. 6650-6676 (row N143): `p_a = e^{v_a} b_u` and `v_a → 0` with all derivatives. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- the small values of `a` together with an admissible motion and its inverse transform -/
abbrev Run (D : Data d N) (χ : E d → ℝ) : Type :=
  Σ' a : ℝ, {Xe : (Fin N × D.𝓛 → E d) × (E d → ℝ) // D.IsMotion a Xe.1 ∧ D.IsInverse χ a Xe.1 Xe.2}

/-- the filter `a → 0`, uniformly in the motions -/
@[expose] def runs (D : Data d N) (χ : E d → ℝ) : Filter (Run D χ) := comap (fun r => r.1) (𝓝[>] 0)

theorem eventually_runs {P : Run D χ → Prop} : (∀ᶠ r in runs D χ, P r) ↔
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X e (h : D.IsMotion a X ∧ D.IsInverse χ a X e), P ⟨a, (X, e), h⟩ := by
  rw [runs, eventually_comap]
  constructor
  · exact fun h => h.mono fun a ha X e he => ha ⟨a, (X, e), he⟩ rfl
  · refine fun h => h.mono fun a ha r hr => ?_
    obtain ⟨b, ⟨⟨X, e⟩, he⟩⟩ := r
    subst hr
    exact ha X e he

theorem runs_of {P : Run D χ → Prop} (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ he, P ⟨a, (X, e), he⟩) :
    ∀ᶠ r in runs D χ, P r :=
  eventually_runs.2 (h.mono fun _ h X e he => h X he.1 e he.2 he)

/-- the derivatives of a function with a Fourier band are bounded -/
theorem bddJets_band {ι : Type*} {l : Filter ι} {K m : ℝ} {f : E d → ℝ} (h : HasBand K m f) (hK : 0 ≤ K) (hm : 0 ≤ m) :
    BddJets l fun _ => f := fun n => by
  refine ⟨1 + ∑ j ∈ Finset.range (n + 1), K ^ j * m, le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => by positivity),
    .of_forall fun _ x j hj => (h.norm_iteratedFDeriv_le hK hm j x).trans ?_⟩
  refine le_add_of_nonneg_of_le zero_le_one ?_
  exact Finset.single_le_sum (f := fun j => K ^ j * m) (fun j _ => by positivity) (Finset.mem_range.2 (by omega))

theorem eventually_contDiff_ρ (hD : D.OK) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ContDiff ℝ ∞ (D.ρ a X) := by
  obtain ⟨_, h⟩ := hD.sums_facts
  filter_upwards [h] with a ⟨_, m, R, _, _, h⟩ X hX
  exact contDiffOn_univ.1 (h X hX).1.contDiffOn_of_completeSpace

theorem smallJets_neg {ι : Type*} {l : Filter ι} {G : ι → E d → ℝ} (h : SmallJets l G) : SmallJets l fun i x => -G i x := fun n δ hδ => by
  filter_upwards [h n δ hδ] with i hi x j hj
  change ‖iteratedFDeriv ℝ j (-(G i)) x‖ ≤ δ
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hi x j hj

/-- `c_X / u → 1` -/
theorem smallJets_cX (hF : Full D ϑ χ) : SmallJets (runs D χ) fun r w => D.cX ϑ r.1 r.2.1.1 r.2.1.2 w / D.u w - 1 := by
  have hD := hF.ok
  obtain ⟨K, m, -, hK, hm, hu, -⟩ := hD.exists_band
  obtain ⟨c, hc, hlow⟩ := hD.factor.1
  obtain ⟨-, hcf, hcu⟩ := cutoff_factor hD hF.dim hF.symϑ hF.symχ
  refine ArraySpec.smallJets_div hc (hu.contDiff) hlow (bddJets_band hu hK hm)
    (runs_of (hcf.mono fun a h X hX e he _ => (h X hX e he).1.contDiff)) (SmallJets.of_forall fun j δ hδ => ?_)
  exact runs_of ((hcu j δ hδ).mono fun a h X hX e he _ => h X hX e he)

/-- `H(u T_a μ_X - u) → 0` -/
theorem smallJets_heat_low (hF : Full D ϑ χ) : SmallJets (runs D χ) fun r => heat 1 fun w => D.u w * D.Tμ ϑ r.1 r.2.1.1 w - D.u w := by
  have hD := hF.ok
  obtain ⟨K, m, -, hK, hm, hu, -⟩ := hD.exists_band
  intro n δ hδ
  set A := (1 + K) ^ n * m with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (fun y => D.Tμ ϑ a X y - 1) y‖ ≤ δ / (2 ^ n * (A + 1)) :=
    eventually_Tμ_near hD hF.symϑ n (by positivity)
  refine runs_of ?_
  filter_upwards [h1, hD.exists_band_smooth hF.symϑ, self_mem_nhdsWithin] with a h1 h2 (ha : 0 < a) X hX e _ _ x j hj
  obtain ⟨m', hm', hT⟩ := h2 X hX
  have hθ : 0 ≤ D.θ₂ / a := (div_pos hD.θ₂_pos ha).le
  set v : E d → ℝ := fun w => D.u w * D.Tμ ϑ a X w - D.u w with hv
  have hb : HasBand (K + D.θ₂ / a) (m * m' + m) v :=
    (hu.mul hT hm hm').sub (hu.mono (by linarith) le_rfl) (mul_nonneg hm hm') hm
  have hsmall : ∀ i ≤ n, ∀ w, ‖iteratedFDeriv ℝ i v w‖ ≤ δ := fun i hi w => by
    have hcu : ContDiff ℝ i D.u := hu.contDiff
    have hcT : ContDiff ℝ i fun y => D.Tμ ϑ a X y - 1 := hT.contDiff.sub contDiff_const
    have e1 : v = fun w => D.u w * (D.Tμ ϑ a X w - 1) := by funext w; rw [hv]; ring
    rw [e1]
    refine (norm_iteratedFDeriv_mul_le_pow hcu hcT hA0 (w := w) (fun k hk => (hu.norm_iteratedFDeriv_le hK hm k w).trans (by
      rw [hA]; gcongr
      calc K ^ k ≤ (1 + K) ^ k := by gcongr; linarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (hk.trans hi))) (fun k hk => h1 X hX k (hk.trans hi) w) le_rfl).trans ?_
    have h3 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hi
    calc 2 ^ i * A * (δ / (2 ^ n * (A + 1))) ≤ 2 ^ n * (A + 1) * (δ / (2 ^ n * (A + 1))) := by
          gcongr; linarith
      _ = δ := by field_simp
  have hC : ∀ i x, ‖iteratedFDeriv ℝ i v x‖ ≤ if i ≤ n then δ else (K + D.θ₂ / a) ^ i * (m * m' + m) := fun i x => by
    split_ifs with h
    · exact hsmall i h x
    · exact hb.norm_iteratedFDeriv_le (by positivity) (add_nonneg (mul_nonneg hm hm') hm) i x
  have h4 := (jets_heat (hb.contDiff) hC 1 1 (by simp)).2 j x
  simp only [one_smul] at h4
  rwa [ite_eq_left hj] at h4

/-- `H(u T_a μ_X) - ρ_X → 0`, the high frequencies -/
theorem smallJets_heat_high (hF : Full D ϑ χ) : SmallJets (runs D χ) fun r w =>
    heat 1 (fun z => D.u z * D.Tμ ϑ r.1 r.2.1.1 z) w - D.ρ r.1 r.2.1.1 w := by
  have hD := hF.ok
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.exists_node
  obtain ⟨ν, θ, K, hu⟩ := hD.exists_rep
  have hθ₁ := hD.θ₁_pos
  refine SmallJets.of_forall fun j δ hδ => ?_
  obtain ⟨C, a₀, hC, ha₀, -, h⟩ := Cut.high_frequency (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W hF.symϑ
    (τ := D.θ₁ / 2) (half_pos hθ₁) (half_lt_self hθ₁) K j
  have h1 : Tendsto (fun a => C * ν.real univ * Real.exp (-((D.θ₁ / 2) ^ 2 / (2 * a ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (tendsto_power_exp 0 0 (c := (D.θ₁ / 2) ^ 2 / 2) (by positivity)).const_mul (C * ν.real univ)
    rw [mul_zero] at h2
    refine h2.congr fun a => ?_
    rw [Real.rpow_zero, zero_div, Real.exp_zero, one_mul, one_mul, div_div]
  refine runs_of ?_
  filter_upwards [hW, h1.eventually_le_const hδ, eventually_small ha₀] with a ⟨ha, _, _, hw, hXa⟩ h2 ⟨_, ha0⟩ X hX e _ _ y
  refine (h a ha ha0 ν θ D.u hu (D.wt (D.t a)) X hw (hXa X hX) j le_rfl y).trans h2

/-- `ρ_X / H u → 1` -/
theorem smallJets_ρ (hF : Full D ϑ χ) : SmallJets (runs D χ) fun r w => D.ρ r.1 r.2.1.1 w / heat 1 D.u w - 1 := by
  have hD := hF.ok
  obtain ⟨K, m, -, hK, hm, hu, -⟩ := hD.exists_band
  obtain ⟨c, hc, hlow⟩ := hD.factor.1
  obtain ⟨-, U, -, -, hU⟩ := hD.exists_u_bound
  have hHu := hu.heat hm
  have hρ : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (D.ρ r.1 r.2.1.1) :=
    runs_of ((eventually_contDiff_ρ hD).mono fun a h X hX e _ _ => h X hX)
  have hH : ∀ y, c ≤ heat 1 D.u y := fun y =>
    (heat_mem_Icc (hu.contDiff (n := 0)).continuous hlow hU y).1
  refine ArraySpec.smallJets_div hc hHu.contDiff hH (bddJets_band hHu hK hm) hρ ?_
  have hlowc : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (heat 1 fun w => D.u w * D.Tμ ϑ r.1 r.2.1.1 w - D.u w) ∧
      ContDiff ℝ ∞ (fun w => heat 1 (fun z => D.u z * D.Tμ ϑ r.1 r.2.1.1 z) w - D.ρ r.1 r.2.1.1 w) ∧
      ∀ w, D.ρ r.1 r.2.1.1 w - heat 1 D.u w = heat 1 (fun w => D.u w * D.Tμ ϑ r.1 r.2.1.1 w - D.u w) w +
        -(heat 1 (fun z => D.u z * D.Tμ ϑ r.1 r.2.1.1 z) w - D.ρ r.1 r.2.1.1 w) := by
    refine runs_of ?_
    filter_upwards [hD.exists_band_smooth hF.symϑ, eventually_contDiff_ρ hD] with a h1 h2 X hX e _ _
    obtain ⟨m', hm', hT⟩ := h1 X hX
    have huT := hu.mul hT hm hm'
    have hsub' : HasBand (max (K + D.θ₂ / a) K) (m * m' + m) fun w => D.u w * D.Tμ ϑ a X w - D.u w :=
      (huT.mono (le_max_left _ _) le_rfl).sub (hu.mono (le_max_right _ _) le_rfl) (mul_nonneg hm hm') hm
    have h3 := huT.heat (mul_nonneg hm hm')
    refine ⟨(hsub'.heat (add_nonneg (mul_nonneg hm hm') hm)).contDiff, h3.contDiff.sub (h2 X hX), fun w => ?_⟩
    have hint : ∀ {K m : ℝ} {f : E d → ℝ}, HasBand K m f → ∀ w, Integrable (fun x => f (w + √1 • x)) (stdGaussian (E d)) := fun {K m f} h w => by
      have hc : Continuous f := (h.contDiff (n := 0)).continuous
      have h' := h.nonneg_mass.mono (le_max_left K 0) le_rfl
      exact (integrable_const (max m 0)).mono' (hc.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun x => h'.abs_le (le_max_right _ _) (le_max_right _ _) _)
    have h4 : heat 1 (fun w => D.u w * D.Tμ ϑ a X w - D.u w) w = heat 1 (fun w => D.u w * D.Tμ ϑ a X w) w - heat 1 D.u w :=
      integral_sub (hint huT w) (hint hu w)
    simp only [h4]; ring
  have h6 := smallJets_neg (smallJets_heat_high hF)
  exact ((smallJets_heat_low hF).add h6 (hlowc.mono fun r h => h.1) (hlowc.mono fun r h => h.2.1.neg)).congr
    (hlowc.mono fun r h => funext fun w => by rw [h.2.2 w])

/-- `L / L₀ → 1` -/
theorem smallJets_L (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) :
    SmallJets (runs D χ) fun r w => D.L ϑ r.1 r.2.1.1 r.2.1.2 w / D.L₀ r.1 r.2.1.1 w - 1 := by
  have hD := hF.ok
  refine SmallJets.of_forall fun j δ hδ => ?_
  obtain ⟨C, h⟩ := ratio_near_one hF hR j
  have h1 := (ratio_bound_tendsto hD j).const_mul C
  rw [mul_zero] at h1
  refine runs_of ?_
  filter_upwards [h, h1.eventually_le_const hδ] with a h h2 X hX e he _ w
  have h3 := ((h X hX e he).2 w).2.2.2
  refine (le_add_of_nonneg_right (norm_nonneg _)).trans (h3.trans (le_trans (le_of_eq ?_) h2))
  ring

theorem target_log_ratio (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) {ε : Coeff} {lam : Fin d → ℝ} (hlam : ∀ i, ε.1 * lam i = (1 - D.α i ^ 2) / D.α i)
    {b : PTwo (E d)} (hb : IsBackground ε lam D.α D.u b) (k : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
      ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p → ∃ v : E d → ℝ, HasLogRatio p b v ∧ ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i v x‖ ≤ η := by
  have hD := hF.ok
  obtain ⟨K, m, -, hK, hm, hu, -⟩ := hD.exists_band
  obtain ⟨c, hc, hlow⟩ := hD.factor.1
  obtain ⟨-, U, -, -, hU⟩ := hD.exists_u_bound
  have hHu := hu.heat hm
  have hH : ∀ y, c ≤ heat 1 D.u y := fun y =>
    (heat_mem_Icc (hu.contDiff (n := 0)).continuous hlow hU y).1
  have hu0 : ∀ w, 0 < D.u w := fun w => hc.trans_le (hlow w)
  have hH0 : ∀ w, 0 < heat 1 D.u w := fun w => hc.trans_le (hH w)
  obtain ⟨Kb, hKb, hbm⟩ := exists_background_eq hD.α_mem hlam hu0 (hu.contDiff (n := 0)).continuous hH0 (hHu.contDiff (n := 0)).continuous hb
  -- the three quotients and their logarithms
  have s1 := smallJets_cX hF
  have s2 := smallJets_ρ hF
  have s3 := smallJets_L hF hR
  have hsm : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (fun w => D.cX ϑ r.1 r.2.1.1 r.2.1.2 w / D.u w) ∧
      ContDiff ℝ ∞ (fun w => D.ρ r.1 r.2.1.1 w / heat 1 D.u w) ∧
      ContDiff ℝ ∞ (fun w => D.L ϑ r.1 r.2.1.1 r.2.1.2 w / D.L₀ r.1 r.2.1.1 w) := by
    refine runs_of ?_
    filter_upwards [(cutoff_factor hD hF.dim hF.symϑ hF.symχ).2.1, eventually_contDiff_ρ hD, eventually_ret_nonempty hD,
      self_mem_nhdsWithin] with a h1 h2 hne (ha : 0 < a) X hX e he _
    have hL0 (w : E d) : D.L₀ a X w ≠ 0 := by
      have : D.L₀ a X w = D.GD a X w := by
        rw [Data.L₀, Data.GD]; congr 1; funext z; rw [real_inner_comm]
      rw [this]; exact (hD.GD_pos ha hne X w).ne'
    exact ⟨(h1 X hX e he).1.contDiff.div hu.contDiff fun w => (hu0 w).ne', (h2 X hX).div hHu.contDiff fun w => (hH0 w).ne',
      (contDiff_L hD ha X e).div (contDiff_L₀ hD ha X) hL0⟩
  have t1 := s1.log (hsm.mono fun r h => h.1)
  have t2 := s2.log (hsm.mono fun r h => h.2.1)
  have t3 := s3.log (hsm.mono fun r h => h.2.2)
  have hpos : ∀ᶠ r in runs D χ, (∀ w, 0 < D.cX ϑ r.1 r.2.1.1 r.2.1.2 w / D.u w) ∧ (∀ w, 0 < D.ρ r.1 r.2.1.1 w / heat 1 D.u w) ∧
      ∀ w, 0 < D.L ϑ r.1 r.2.1.1 r.2.1.2 w / D.L₀ r.1 r.2.1.1 w := by
    have half : ∀ {F : Run D χ → E d → ℝ}, SmallJets (runs D χ) (fun r w => F r w - 1) → ∀ᶠ r in runs D χ, ∀ w, 0 < F r w := fun h =>
      (h 0 (1 / 2) (by norm_num)).mono fun r h w => by
        have := (abs_le.1 (h w).abs_le).1; linarith
    filter_upwards [half s1, half s2, half s3] with r h1 h2 h3 using ⟨h1, h2, h3⟩
  set F : Run D χ → E d → ℝ := fun r w => Real.log (D.cX ϑ r.1 r.2.1.1 r.2.1.2 w / D.u w) +
    Real.log (D.ρ r.1 r.2.1.1 (D.Az w) / heat 1 D.u (D.Az w)) + Real.log (D.L ϑ r.1 r.2.1.1 r.2.1.2 w / D.L₀ r.1 r.2.1.1 w) with hFdef
  have c1 : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (fun w => Real.log (D.cX ϑ r.1 r.2.1.1 r.2.1.2 w / D.u w)) := by
    filter_upwards [hsm, hpos] with r h1 h2 using h1.1.log fun w => (h2.1 w).ne'
  have c2 : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (fun w => Real.log (D.ρ r.1 r.2.1.1 w / heat 1 D.u w)) := by
    filter_upwards [hsm, hpos] with r h1 h2 using h1.2.1.log fun w => (h2.2.1 w).ne'
  have c3 : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (fun w => Real.log (D.L ϑ r.1 r.2.1.1 r.2.1.2 w / D.L₀ r.1 r.2.1.1 w)) := by
    filter_upwards [hsm, hpos] with r h1 h2 using h1.2.2.log fun w => (h2.2.2 w).ne'
  have c2' : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (fun w => Real.log (D.ρ r.1 r.2.1.1 (dgL D.α w) / heat 1 D.u (dgL D.α w))) :=
    c2.mono fun r h => h.comp (dgL D.α).contDiff
  have c12 := (c1.and c2').mono fun r h => h.1.add h.2
  have hFsmall : SmallJets (runs D χ) F := (t1.add (t2.comp_clm c2 (dgL D.α)) c1 c2').add t3 c12 c3
  have hFc : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (F r) := (c12.and c3).mono fun r h => h.1.add h.2
  have hG : SmallJets (runs D χ) fun r y => F r (rootInv ε D.α y) := hFsmall.comp_clm hFc (rootInv ε D.α)
  -- collect the conditions on `a`
  have hall := (hG k (η / 2) (half_pos hη)).and (hpos.and hFc)
  rw [eventually_runs] at hall
  filter_upwards [hall, target_density hF ε hlam, eventually_target_facts hF ε] with a h1 h2 ⟨ha, hne, h3⟩ X hX e he s p hp
  obtain ⟨j1, ⟨p1, p2, p3⟩, j3⟩ := h1 X e ⟨hX, he⟩
  obtain ⟨-, -, -, q4, -, -, -, -, -, -⟩ := h3 X hX e he
  have hmeas := (h2 X hX e he s p hp).1
  set G : E d → ℝ := fun y => F ⟨a, (X, e), ⟨hX, he⟩⟩ (rootInv ε D.α y) with hGdef
  have hGc : ContDiff ℝ ∞ G := j3.comp (rootInv ε D.α).contDiff
  have hZ := Zt_pos hD ha hne X
  have hg : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  set c0 := Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2) / (Kb * Zt D a X)) with hc0
  have hv : p.meas = b.meas.withDensity fun x => ENNReal.ofReal (Real.exp (c0 + G x)) := by
    have hBm : Measurable fun w => ENNReal.ofReal (Kb * backDens (diagMap D.α) D.u w) := by
      have h1 : Continuous D.u := (hu.contDiff (n := 0)).continuous
      have h2 : Continuous (heat 1 D.u) := (hHu.contDiff (n := 0)).continuous
      have h3 := continuous_gauss (V := E d)
      refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
      unfold backDens; fun_prop
    have hem : Measurable fun x => ENNReal.ofReal (Real.exp (c0 + G x)) :=
      ((continuous_const.add hGc.continuous).rexp.measurable).ennreal_ofReal
    have hT : Measurable (rootMap ε D.α) := (rootMap ε D.α).continuous.measurable
    have hem' : Measurable fun w => ENNReal.ofReal (Real.exp (c0 + G (rootMap ε D.α w))) := hem.comp hT
    rw [hmeas, hbm, withDensity_map_eq hT hem, ← withDensity_mul _ hBm hem']
    change _ = Measure.map (D.Dz ε) _
    congr 2
    funext w
    have h0 : 0 ≤ Kb * backDens (diagMap D.α) D.u w := by
      have := (hu0 w).le
      have := (hH0 (diagMap D.α w)).le
      have := (gauss_pos w).le
      unfold backDens; positivity
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul h0]
    congr 1
    have e1 : G (rootMap ε D.α w) = F ⟨a, (X, e), ⟨hX, he⟩⟩ w := by rw [hGdef]; simp only [rootInv_rootMap hD.α_mem]
    have e2 : diagMap D.α w = D.Az w := rfl
    have hL0 : D.L₀ a X w = D.GD a X w := by
      rw [Data.L₀, Data.GD]; congr 1; funext z; rw [real_inner_comm]
    have hρR := q4 (D.Az w)
    rw [e1, hFdef]
    simp only [Real.exp_add, Real.exp_log (p1 w), Real.exp_log (p2 (D.Az w)), Real.exp_log (p3 w), hc0,
      Real.exp_log (show 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) / (Kb * Zt D a X) by positivity), backDens, e2]
    rw [hL0, hD.GD_eq_ρR, g_eq_gauss]
    have := (hu0 w).ne'
    have := (hH0 (D.Az w)).ne'
    have := hρR.ne'
    have := hZ.ne'
    have := hKb.ne'
    have := (Real.exp_pos (‖D.Az w‖ ^ 2 / 2)).ne'
    have hZt : (D.SR a X fun z => g z * D.u z * D.GD a X z) = Zt D a X := by
      have := (hD.finite_ret ha).to_subtype
      have := Fintype.ofFinite (D.ret a)
      rw [Zt_eq a X, Data.SR, tsum_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Data.weight]; ring
    rw [hZt]
    field_simp
  have hGsmall : ∀ x, |G x| ≤ η / 2 := fun x => (j1 x).abs_le
  have hc0small : |c0| ≤ η / 2 := abs_log_const_le (p := p.meas) (b := b.meas) hv hGsmall
  refine ⟨fun x => c0 + G x, ⟨contDiff_const.add hGc, hv⟩, fun i hi x => ?_⟩
  have hcj : JetLe k (fun _ : E d => c0) x (η / 2) := fun j _ => by
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hc0small
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simpa using (half_pos hη).le
  have h4 := (JetLe.add (n := k) (f := fun _ : E d => c0) (g := G) (y := x) (C := η / 2) (C' := η / 2)
    hcj (j1 x) contDiff_const hGc) i hi
  linarith
end SGF.Arr
