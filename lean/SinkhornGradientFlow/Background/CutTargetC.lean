module
public import SinkhornGradientFlow.Background.CutFirstC
public import SinkhornGradientFlow.Background.CutRateC
public import SinkhornGradientFlow.Background.CutQuotientC
public import SinkhornGradientFlow.Independent.CutTargetLog
public import SinkhornGradientFlow.Strip.Boxes
import SinkhornGradientFlow.Strip.Nonzero

/-! # The densities of the array at complex points

Manuscript, l. 7825-7826 and 7864-7867 (N153). The density `p_a` extends holomorphically past every compact set on which the extension of `H u` at
`A D⁻¹ z` does not vanish, and tends there uniformly to the entire extension of the background density. The constants converge because the
logarithm of the ratio of the two densities is small at `y = 0`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
open OneTarget (IsDens ExtendsPast)
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- a product close to its limit -/
theorem exists_product_near {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) : ∃ δ > 0, ∀ k k₀ c c₀ φ φ₀ q : ℂ, ‖k₀‖ ≤ B → ‖c₀‖ ≤ B → ‖φ₀‖ ≤ B → ‖k - k₀‖ ≤ δ →
    ‖c - c₀‖ ≤ δ → ‖φ - φ₀‖ ≤ δ → ‖q - 1‖ ≤ δ → ‖k * (c * φ) * q - k₀ * (c₀ * φ₀)‖ ≤ η := by
  have hB1 : 0 < B + 1 := by positivity
  refine ⟨min 1 (η / (4 * (B + 1) ^ 3)), by positivity, fun k k₀ c c₀ φ φ₀ q h1 h2 h3 g1 g2 g3 g4 => ?_⟩
  set δ := min 1 (η / (4 * (B + 1) ^ 3)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have near {x y : ℂ} (hy : ‖y‖ ≤ B) (h : ‖x - y‖ ≤ δ) : ‖x‖ ≤ B + 1 := by
    have := norm_add_le (x - y) y
    rw [sub_add_cancel] at this
    linarith [min_le_left 1 (η / (4 * (B + 1) ^ 3))]
  have hk := near h1 g1
  have hc := near h2 g2
  have hφ := near h3 g3
  have h1' : ‖k₀‖ ≤ B + 1 := by linarith
  have h2' : ‖c₀‖ ≤ B + 1 := by linarith
  have e : k * (c * φ) * q - k₀ * (c₀ * φ₀) = k * (c * φ) * (q - 1) + (k - k₀) * (c * φ) + k₀ * ((c - c₀) * φ) + k₀ * (c₀ * (φ - φ₀)) := by ring
  have t1 : ‖k * (c * φ) * (q - 1)‖ ≤ (B + 1) * ((B + 1) * (B + 1)) * δ := by simp only [norm_mul]; gcongr
  have t2 : ‖(k - k₀) * (c * φ)‖ ≤ δ * ((B + 1) * (B + 1)) := by simp only [norm_mul]; gcongr
  have t3 : ‖k₀ * ((c - c₀) * φ)‖ ≤ (B + 1) * (δ * (B + 1)) := by simp only [norm_mul]; gcongr
  have t4 : ‖k₀ * (c₀ * (φ - φ₀))‖ ≤ (B + 1) * ((B + 1) * δ) := by simp only [norm_mul]; gcongr
  have h5 : (B + 1) ^ 2 * δ ≤ (B + 1) ^ 3 * δ := by gcongr; exacts [by linarith, by norm_num]
  have h6 : 4 * (B + 1) ^ 3 * δ ≤ η := by
    calc _ ≤ 4 * (B + 1) ^ 3 * (η / (4 * (B + 1) ^ 3)) := by gcongr; exact min_le_right _ _
      _ = η := by field_simp
  rw [e]
  refine (norm_add₄_le).trans ?_
  nlinarith

/-- the constant of the density from its value at one point -/
theorem exists_const_near {A₀ Kb η : ℝ} (hA : 0 < A₀) (hη : 0 < η) : ∃ δ > 0, ∀ A v K : ℝ, |A - A₀| ≤ δ → |v| ≤ δ → K * A = Kb * A₀ * Real.exp v → |K - Kb| ≤ η := by
  have h1 : ContinuousAt (fun q : ℝ × ℝ => Kb * A₀ * Real.exp q.2 / q.1) (A₀, 0) :=
    ContinuousAt.div (by fun_prop) continuousAt_fst hA.ne'
  have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (A₀, 0), dist (Kb * A₀ * Real.exp q.2 / q.1) Kb < η ∧ 0 < q.1 := by
    refine Filter.Eventually.and ?_ (continuousAt_fst.eventually (lt_mem_nhds hA))
    have h3 := Metric.tendsto_nhds.1 h1 η hη
    have h4 : Kb * A₀ * Real.exp 0 / A₀ = Kb := by rw [Real.exp_zero, mul_one, mul_div_cancel_right₀ _ hA.ne']
    simpa only [h4] using h3
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨δ / 2, half_pos hδ, fun A v K h3 h4 h5 => ?_⟩
  obtain ⟨h6, h7⟩ := h (A, v) (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨h3.trans_lt (half_lt_self hδ), h4.trans_lt (half_lt_self hδ)⟩)
  have h8 : K = Kb * A₀ * Real.exp v / A := by rw [eq_div_iff h7.ne', h5]
  rw [h8]
  exact (Real.dist_eq _ _ ▸ h6).le

/-- the density of the background law in the coordinate `y` -/
theorem background_density (hF : Full D ϑ χ) {ε : Coeff} {lam : Fin d → ℝ} (hlam : ∀ i, ε.1 * lam i = (1 - D.α i ^ 2) / D.α i) {b : PTwo (E d)}
    (hb : IsBackground ε lam D.α D.u b) : ∃ Kb : ℝ, 0 < Kb ∧ b.meas = (volume : Measure (E d)).withDensity fun y =>
      ENNReal.ofReal (Kb * Real.exp (-(∑ i, lam i * y i ^ 2) / 2) * (D.u (rootInv ε D.α y) * heat 1 D.u (D.Az (rootInv ε D.α y)))) := by
  have hD := hF.ok
  obtain ⟨-, -, Z, hZ, h⟩ := background_map hF hlam hb
  obtain ⟨cu, -⟩ := Strip.exists_entire_of_isFactor hD.factor
  have cH := continuous_heat_factor hD
  have hA : Continuous D.Az := (dgL D.α).continuous
  have hr : Continuous (rootInv ε D.α) := (rootInv ε D.α).continuous
  obtain ⟨K₁, hK₁, hK⟩ := exists_volume_eq_map (T := rootMap ε D.α) (T' := rootInv ε D.α) (rootMap_rootInv hD.α_mem)
  have hg : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2) / Z / K₁, by positivity, ?_⟩
  rw [hK _ (Continuous.measurable (by fun_prop)), h]
  change Measure.map (rootMap ε D.α) _ = _
  congr 2
  funext w
  congr 1
  have hquad : ∑ i, lam i * (rootMap ε D.α w) i ^ 2 = ‖w‖ ^ 2 - ‖D.Az w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := hlam i
    rw [eq_div_iff (hD.α_mem i).1.ne'] at h2
    have h3 := Real.mul_self_sqrt (mul_pos ε.2 (hD.α_mem i).1).le
    change lam i * (√(ε.1 * D.α i) * w i) ^ 2 = ‖w i‖ ^ 2 - ‖D.α i * w i‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linear_combination (lam i * w i ^ 2) * h3 + w i ^ 2 * h2
  have hexp : Real.exp (-(‖w‖ ^ 2 - ‖D.Az w‖ ^ 2) / 2) = Real.exp (-‖w‖ ^ 2 / 2) * Real.exp (‖D.Az w‖ ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [rootInv_rootMap hD.α_mem, hquad, hexp, Data.env, g]
  have := hZ.ne'
  have := hK₁.ne'
  field_simp

/-- two continuous densities that differ by a factor `e^v` -/
theorem density_eq_of_logRatio {p b : PTwo (E d)} {g₁ g₂ v : E d → ℝ} (hv : HasLogRatio p b v) (h1 : p.meas = volume.withDensity fun y => ENNReal.ofReal (g₁ y))
    (h2 : b.meas = volume.withDensity fun y => ENNReal.ofReal (g₂ y)) (c1 : Continuous g₁) (c2 : Continuous g₂) (p1 : ∀ y, 0 ≤ g₁ y) (p2 : ∀ y, 0 ≤ g₂ y) (y : E d) :
    g₁ y = g₂ y * Real.exp (v y) := by
  have cv : Continuous v := hv.1.continuous
  have h3 : p.meas = volume.withDensity fun y => ENNReal.ofReal (g₂ y * Real.exp (v y)) := by
    rw [hv.2, h2, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    congr 1; funext y
    rw [Pi.mul_apply, ENNReal.ofReal_mul (p2 y)]
  have h4 : (fun y => ENNReal.ofReal (g₁ y)) =ᵐ[volume] fun y => ENNReal.ofReal (g₂ y * Real.exp (v y)) := by
    refine (withDensity_eq_iff (by fun_prop) (by fun_prop) ?_).1 (h1.symm.trans h3)
    have h5 : p.meas univ = 1 := measure_univ
    rw [h1, withDensity_apply _ .univ, setLIntegral_univ] at h5
    rw [h5]; exact ENNReal.one_ne_top
  have h5 : g₁ =ᵐ[volume] fun y => g₂ y * Real.exp (v y) :=
    h4.mono fun y hy => (ENNReal.ofReal_eq_ofReal_iff (p1 y) (mul_nonneg (p2 y) (Real.exp_pos _).le)).1 hy
  exact congrFun ((Continuous.ae_eq_iff_eq volume c1 (by fun_prop)).1 h5) y

/-- **l. 7864-7867** on an arbitrary compact set where the limit of the denominator does not vanish, for general `A` -/
theorem target_on_compact (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) {ε : Coeff} {lam : Fin d → ℝ} (hlam : ∀ i, ε.1 * lam i = (1 - D.α i ^ 2) / D.α i)
    {b : PTwo (E d)} (hb : IsBackground ε lam D.α D.u b) : ∃ (gb : E d → ℝ) (Fb : CE d → ℂ), IsDens b gb ∧ IsEntireExt gb Fb ∧
      ∀ ℋ : CE d → ℂ, IsEntireExt (heat 1 D.u) ℋ → ∀ K : Set (CE d), IsCompact K → (∀ z ∈ K, ℋ (scaleC D.α (coordC ε D.α z)) ≠ 0) → ∀ η : ℝ, 0 < η →
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p →
        ∃ (g' : E d → ℝ) (F : CE d → ℂ), IsDens p g' ∧ ExtendsPast g' K F ∧ ∀ z ∈ K, ‖F z - Fb z‖ ≤ η := by
  have hD := hF.ok
  obtain ⟨cu, ⟨c, hc, hcu⟩, ⟨U, hU⟩, 𝒰, h𝒰⟩ := Strip.exists_entire_of_isFactor hD.factor
  have hu0 : ∀ y, 0 < D.u y := fun y => hc.trans_le (hcu y)
  have hℋ' : IsEntireExt (heat 1 D.u) (Strip.heatC D.u) := ⟨Strip.differentiable_heatC cu hU, Strip.heatC_toC D.u⟩
  have hH0 : ∀ y, 0 < heat 1 D.u y := fun y => hc.trans_le (heat_mem_Icc cu hcu hU y).1
  have cH := continuous_heat_factor hD
  have hA : Continuous D.Az := (dgL D.α).continuous
  have hr : Continuous (rootInv ε D.α) := (rootInv ε D.α).continuous
  have hT : Differentiable ℂ (coordC ε D.α) := by rw [coordC_eq]; exact differentiable_scaleC _
  have hS : Differentiable ℂ (scaleC D.α) := differentiable_scaleC _
  obtain ⟨Kb, hKb, hbd⟩ := background_density hF hlam hb
  set E₀ : CE d → ℂ := fun z => Complex.exp (-(∑ i, (lam i : ℂ) * z i ^ 2) / 2) with hE₀
  have dE₀ : Differentiable ℂ E₀ := by rw [hE₀]; fun_prop
  have E₀r (y : E d) : E₀ (toC y) = (Real.exp (-(∑ i, lam i * y i ^ 2) / 2) : ℝ) := by
    rw [hE₀]; push_cast; simp only [toC_apply]
  have toSc (y : E d) : scaleC D.α (coordC ε D.α (toC y)) = toC (D.Az (rootInv ε D.α y)) := by rw [coordC_toC, scaleC_toC]; rfl
  refine ⟨fun y => Kb * Real.exp (-(∑ i, lam i * y i ^ 2) / 2) * (D.u (rootInv ε D.α y) * heat 1 D.u (D.Az (rootInv ε D.α y))),
    fun z => Kb * E₀ z * (𝒰 (coordC ε D.α z) * Strip.heatC D.u (scaleC D.α (coordC ε D.α z))), ⟨fun y => ?_, hbd⟩, ⟨?_, fun y => ?_⟩, fun ℋ hℋ K hK h0 η hη => ?_⟩
  · have := hu0 (rootInv ε D.α y); have := hH0 (D.Az (rootInv ε D.α y)); positivity
  · exact ((differentiable_const _).mul dE₀).mul ((h𝒰.1.comp hT).mul (hℋ'.1.comp (hS.comp hT)))
  · beta_reduce; rw [E₀r, toSc, coordC_toC, h𝒰.2, hℋ'.2]; push_cast; ring
  obtain rfl := hℋ.unique hℋ'
  set gb : E d → ℝ := fun y => Kb * Real.exp (-(∑ i, lam i * y i ^ 2) / 2) * (D.u (rootInv ε D.α y) * heat 1 D.u (D.Az (rootInv ε D.α y))) with hgb
  -- the compact set in the coordinate `w`, with the origin
  set K' : Set (CE d) := insert (toC 0) (coordC ε D.α '' K) with hK'
  have cK' : IsCompact K' := (hK.image hT.continuous).insert _
  have hA00 : D.Az 0 = 0 := map_zero (dgL D.α)
  have h0' : ∀ w ∈ K', Strip.heatC D.u (scaleC D.α w) ≠ 0 := by
    rintro w (rfl | ⟨z, hz, rfl⟩)
    · rw [scaleC_toC_Az, hℋ'.2]; exact Complex.ofReal_ne_zero.2 (hH0 _).ne'
    · exact h0 z hz
  obtain ⟨M₁, hM₁⟩ := cK'.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨M₂, hM₂⟩ := cK'.exists_bound_of_continuousOn hS.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := cK'.exists_bound_of_continuousOn h𝒰.1.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := cK'.exists_bound_of_continuousOn (hℋ'.1.comp hS).continuous.continuousOn
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn dE₀.continuous.continuousOn
  set B := max (max 1 |Kb|) (max B₁ B₂) with hB
  have hB1 : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hBK : |Kb| ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hBB₁ : B₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBB₂ : B₂ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  -- the choice of the error
  obtain ⟨δ₁, hδ₁, n1⟩ := exists_product_near (B := B) (η := η / (|M₀| + 1)) (by positivity) (by positivity)
  obtain ⟨δ₂, hδ₂, n2⟩ := exists_const_near (A₀ := D.u 0 * heat 1 D.u 0) (Kb := Kb) (mul_pos (hu0 0) (hH0 0)) hδ₁
  obtain ⟨δ₃, hδ₃, n3⟩ := exists_product_near (B := B) (by positivity) hδ₂
  obtain ⟨δ, hδ, l1, l2, l3⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ :=
    ⟨min δ₁ (min δ₂ δ₃), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C, C', r1, r2⟩ := complex_rate hF h𝒰 M₁
  have hLL := eventually_runs.1 (smallJets_L hF hR 0 (1 / 2) one_half_pos)
  filter_upwards [r1, r2.eventually_le_const hδ, complex_sums hF hℋ' M₂ hδ, complex_quotient_limit hF hR hℋ' cK' h0' hδ, target_log_ratio hF hR hlam hb 0 hδ,
    target_density hF ε hlam, eventually_target_facts hF ε, hLL] with a a1 a2 a3 a4 a5 a6 ⟨ha, hne, a7⟩ a8 X hX e he s p hp
  obtain ⟨𝒞, h𝒞, b1⟩ := a1 X hX e he
  obtain ⟨Φ, _, hΦ, _, b2⟩ := a3 X hX
  obtain ⟨Λ, Λ₀, hΛ, hΛ₀, b3⟩ := a4 X hX e he
  obtain ⟨v, hv, b4⟩ := a5 X hX e he s p hp
  obtain ⟨-, b5, Kp, hKp, hpd⟩ := a6 X hX e he s p hp
  obtain ⟨c1, c2, -, -, c5, c6, -⟩ := a7 X hX e he
  have b6 := a8 X e ⟨hX, he⟩
  have hL₀ (w : E d) : 0 < D.L₀ a X w := by rw [(b5 w).1]; exact hD.GD_pos ha hne X w
  have hLq (w : E d) : 0 < D.L ϑ a X e w / D.L₀ a X w := by
    have := (abs_le.1 (b6 w).abs_le).1; linarith
  have cLq : Continuous fun w => D.L ϑ a X e w / D.L₀ a X w :=
    ((contDiff_L hD ha X e).continuous).div (contDiff_L₀ hD ha X).continuous fun w => (hL₀ w).ne'
  set g' : E d → ℝ := fun y => Kp * Real.exp (-(∑ i, lam i * y i ^ 2) / 2) * (D.cX ϑ a X e (rootInv ε D.α y) * D.ρ a X (D.Az (rootInv ε D.α y))) *
    (D.L ϑ a X e (rootInv ε D.α y) / D.L₀ a X (rootInv ε D.α y)) with hg'
  have hg'0 (y : E d) : 0 < g' y := mul_pos (mul_pos (mul_pos hKp (Real.exp_pos _)) (mul_pos (c6 _) (c5 _))) (hLq _)
  have hpd' : p.meas = (volume : Measure (E d)).withDensity fun y => ENNReal.ofReal (g' y) := hpd
  -- the constants
  have hgb0 (y : E d) : 0 < gb y := mul_pos (mul_pos hKb (Real.exp_pos _)) (mul_pos (hu0 _) (hH0 _))
  have hKK : ‖(Kp : ℂ) - Kb‖ ≤ δ₁ := by
    have cg' : Continuous g' := ((by fun_prop : Continuous fun y : E d => Kp * Real.exp (-(∑ i, lam i * y i ^ 2) / 2)).mul ((c1.comp hr).mul (c2.comp (hA.comp hr)))).mul (cLq.comp hr)
    have k1 := density_eq_of_logRatio hv hpd' hbd cg' (by fun_prop) (fun y => (hg'0 y).le) (fun y => (hgb0 y).le) 0
    have hr0 : rootInv ε D.α 0 = 0 := map_zero _
    have k2 : (∑ i, lam i * (0 : E d) i ^ 2) = 0 := Finset.sum_eq_zero fun i _ => by rw [PiLp.zero_apply]; ring
    simp only [hg', hr0, hA00, k2, neg_zero, zero_div, Real.exp_zero, mul_one] at k1
    have m0 : toC 0 ∈ K' := mem_insert _ _
    have k3 := n3 1 1 (𝒞 (toC 0)) (𝒰 (toC 0)) (Φ (scaleC D.α (toC 0))) (Strip.heatC D.u (scaleC D.α (toC 0))) (Λ (toC 0) / Λ₀ (toC 0)) (by rw [norm_one]; exact hB1)
      ((hB₁ _ m0).trans hBB₁) ((hB₂ _ m0).trans hBB₂) (by rw [sub_self, norm_zero]; exact hδ₃.le) (((b1 _ (hM₁ _ m0)).trans a2).trans l3)
      ((b2 _ (hM₂ _ m0)).1.trans l3) ((b3 _ m0).2.trans l3)
    rw [scaleC_toC_Az, hA00, h𝒞.2, h𝒰.2, hΦ.2, hℋ'.2, hΛ.2, hΛ₀.2, one_mul, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at k3
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact n2 _ (v 0) Kp k3 (by have := b4 0 le_rfl 0; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; exact this.trans l2) (by rw [← mul_assoc]; exact k1)
  refine ⟨g', fun z => Kp * E₀ z * (𝒞 (coordC ε D.α z) * Φ (scaleC D.α (coordC ε D.α z))) * (Λ (coordC ε D.α z) / Λ₀ (coordC ε D.α z)), ⟨hg'0, hpd'⟩,
    ⟨{z | Λ₀ (coordC ε D.α z) ≠ 0}, isOpen_ne_fun (hΛ₀.1.comp hT).continuous continuous_const, fun z hz => (b3 _ (mem_insert_of_mem _ ⟨z, hz, rfl⟩)).1, ?_, fun y _ => ?_⟩, fun z hz => ?_⟩
  · exact ((((differentiable_const _).mul dE₀).mul ((h𝒞.1.comp hT).mul (hΦ.1.comp (hS.comp hT)))).differentiableOn).mul
      (((hΛ.1.comp hT).differentiableOn.mul
        ((hΛ₀.1.comp hT).differentiableOn.fun_inv fun z hz => hz)).congr fun z _ => div_eq_mul_inv _ _)
  · beta_reduce
    rw [E₀r, toSc, coordC_toC, h𝒞.2, hΦ.2, hΛ.2, hΛ₀.2, hg']; push_cast; ring
  · have m0 : coordC ε D.α z ∈ K' := mem_insert_of_mem _ ⟨z, hz, rfl⟩
    have k3 := n1 Kp Kb (𝒞 (coordC ε D.α z)) (𝒰 (coordC ε D.α z)) (Φ (scaleC D.α (coordC ε D.α z))) (Strip.heatC D.u (scaleC D.α (coordC ε D.α z)))
      (Λ (coordC ε D.α z) / Λ₀ (coordC ε D.α z)) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hBK)
      ((hB₁ _ m0).trans hBB₁) ((hB₂ _ m0).trans hBB₂) hKK (((b1 _ (hM₁ _ m0)).trans a2).trans l1) ((b2 _ (hM₂ _ m0)).1.trans l1) ((b3 _ m0).2.trans l1)
    have e1 : ∀ c φ q c₀ φ₀ : ℂ, Kp * E₀ z * (c * φ) * q - Kb * E₀ z * (c₀ * φ₀) = E₀ z * (Kp * (c * φ) * q - Kb * (c₀ * φ₀)) := fun c φ q c₀ φ₀ => by ring
    rw [e1, norm_mul]
    calc _ ≤ (|M₀| + 1) * (η / (|M₀| + 1)) := mul_le_mul ((hM₀ z hz).trans (by linarith [le_abs_self M₀])) k3 (norm_nonneg _) (by positivity)
      _ = η := by field_simp

/-- **l. 7825–7826 and 7864–7867, (N153)**: `p_a → b_u` uniformly on every box `D_j(ϱ)` with `ϱ < ε√m`, and `p_a` is holomorphic past the box. The
matrix `A` is `αI`, as in Subsection 5.7 -/
theorem target_on_boxes (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) {ε : Coeff} {α lam m : ℝ} (hα : D.α = fun _ => α) (h : ε.1 * lam = (1 - α ^ 2) / α)
    (hm : 0 < m) {b : PTwo (E d)} (hb : IsBackground ε (fun _ => lam) (fun _ => α) D.u b) (hbm : IsStronglyLogConcave m b) :
    ∃ (gb : E d → ℝ) (Fb : CE d → ℂ), IsDens b gb ∧ IsEntireExt gb Fb ∧ ∀ j ϱ : ℝ, ϱ < ε.1 * √m → ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p →
        ∃ (g' : E d → ℝ) (F : CE d → ℂ), IsDens p g' ∧ ExtendsPast g' (OneTarget.box d j ϱ) F ∧ ∀ z ∈ OneTarget.box d j ϱ, ‖F z - Fb z‖ ≤ η := by
  have hD := hF.ok
  have hα1 : 0 < α ∧ α < 1 := by
    have h1 := hD.α_mem ⟨0, hF.dim⟩
    rwa [hα] at h1
  obtain ⟨gb, Fb, h1, h2, h3⟩ := target_on_compact hF hR (ε := ε) (lam := fun _ => lam) (b := b) (fun i => by rw [hα]; exact h) (by rw [hα]; exact hb)
  obtain ⟨cu, -, ⟨U, hU⟩, -⟩ := Strip.exists_entire_of_isFactor hD.factor
  have hℋ : IsEntireExt (heat 1 D.u) (Strip.heatC D.u) := ⟨Strip.differentiable_heatC cu hU, Strip.heatC_toC D.u⟩
  refine ⟨gb, Fb, h1, h2, fun j ϱ hϱ η hη => h3 _ hℋ _ ?_ (fun z hz => ?_) η hη⟩
  · rw [OneTarget.box_eq]; exact Strip.isCompact_strip (OneTarget.isCompact_cube j) ϱ
  · rw [hα]; exact OneTarget.background_ne_zero hm hα1.1 hα1.2 h hD.factor hb hbm hℋ.1 hℋ.2 hϱ hz

end SGF.Arr
