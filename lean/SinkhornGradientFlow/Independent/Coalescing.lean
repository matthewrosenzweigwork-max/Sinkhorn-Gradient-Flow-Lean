module
public import SinkhornGradientFlow.Independent.OneTime
public import SinkhornGradientFlow.Independent.HermiteDensity
public import SinkhornGradientFlow.Independent.CoalescingHeat

/-! # The density when the endpoints coalesce

N246, `coalescing_limit` (manuscript l. 11423–11466) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Real Polynomial Filter Topology Set SGF
open scoped ENNReal NNReal Nat unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

/-- the law of `(z - b)/sd` for the limiting density -/
theorem lintegral_heatLim {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (b : ℝ) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    ∀ A : Set (Fin l → ℝ), MeasurableSet A →
      ∫⁻ z in {z | StrictMono z} ∩ (fun z => fun i => (z i - b) / √(τ * (1 - τ))) ⁻¹' A,
          ENNReal.ofReal (heatLim τ b z * heatLim (1 - τ) b z) =
        c * ∫⁻ w in {w | StrictMono w} ∩ A, ENNReal.ofReal (hermiteWeight w) := by
  have h1' : 0 < 1 - τ := sub_pos.2 h1
  set sd : ℝ := √(τ * (1 - τ)) with hsd
  have sc0 : 0 < sd := sqrt_pos.2 (mul_pos h0 h1')
  have sc2 : sd ^ 2 = τ * (1 - τ) := sq_sqrt (mul_pos h0 h1').le
  set V : ℝ := ∏ j : Fin l, sd ^ (j : ℕ) with hV
  have V0 : 0 < V := Finset.prod_pos fun _ _ => pow_pos sc0 _
  set N₁ : ℝ := ∏ j : Fin l, ((Nat.factorial j : ℝ) * τ ^ (j : ℕ)) with hN₁
  set N₂ : ℝ := ∏ j : Fin l, ((Nat.factorial j : ℝ) * (1 - τ) ^ (j : ℕ)) with hN₂
  have N10 : 0 < N₁ := Finset.prod_pos fun j _ => mul_pos (by exact_mod_cast Nat.factorial_pos _) (pow_pos h0 _)
  have N20 : 0 < N₂ := Finset.prod_pos fun j _ => mul_pos (by exact_mod_cast Nat.factorial_pos _) (pow_pos h1' _)
  set e₀ : ℝ := (√(2 * π * τ))⁻¹ * (√(2 * π * (1 - τ)))⁻¹ with he₀
  have e00 : 0 < e₀ := by
    have a : (0 : ℝ) < 2 * π * τ := by positivity
    have c : (0 : ℝ) < 2 * π * (1 - τ) := by
      have := Real.pi_pos
      positivity
    positivity
  set K : ℝ := V ^ 2 * e₀ ^ l / (N₁ * N₂) with hK
  have K0 : 0 < K := div_pos (mul_pos (pow_pos V0 2) (pow_pos e00 l)) (mul_pos N10 N20)
  set T : (Fin l → ℝ) → (Fin l → ℝ) := fun w i => b + sd * w i with hT
  have pt (w : Fin l → ℝ) : heatLim τ b (T w) * heatLim (1 - τ) b (T w) = K * hermiteWeight w := by
    have v : vander (T w) = vander w * V := by
      have h := vander_scale w (-(b / sd)) sd
      have e : (fun i => sd * (w i - -(b / sd))) = T w := by
        funext i
        simp only [hT]
        field_simp
        ring
      rwa [e] at h
    have p : (∏ i, heatKernel τ (T w i - b)) * ∏ i, heatKernel (1 - τ) (T w i - b) =
        e₀ ^ l * ∏ i, exp (-(w i) ^ 2 / 2) := by
      have c (i : Fin l) : heatKernel τ (T w i - b) * heatKernel (1 - τ) (T w i - b) =
          e₀ * exp (-(w i) ^ 2 / 2) := by
        have d : T w i - b = sd * w i := by simp only [hT]; ring
        have ex : exp (-(sd * w i) ^ 2 / (2 * τ)) * exp (-(sd * w i) ^ 2 / (2 * (1 - τ))) = exp (-(w i) ^ 2 / 2) := by
          rw [← exp_add]
          congr 1
          rw [mul_pow, sc2]
          field_simp
          ring
        rw [d, heatKernel, heatKernel, mul_mul_mul_comm, ex]
      rw [← Finset.prod_mul_distrib]
      simp only [c, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [heatLim, heatLim, v, ← hN₁, ← hN₂, hermiteWeight, hK]
    rw [div_mul_div_comm, div_mul_eq_mul_div]
    congr 1
    linear_combination (vander w) ^ 2 * V ^ 2 * p
  have sm (w : Fin l → ℝ) : StrictMono (T w) ↔ StrictMono w := by
    constructor
    · intro h x y hxy
      have := h hxy
      simp only [hT] at this
      exact lt_of_mul_lt_mul_left (by linarith) sc0.le
    · intro h x y hxy
      simp only [hT]
      have := mul_lt_mul_of_pos_left (h hxy) sc0
      linarith
  have back (w : Fin l → ℝ) : (fun i => (T w i - b) / sd) = w := by
    funext i
    simp only [hT]
    field_simp
    ring
  have mS : MeasurableSet {w : Fin l → ℝ | StrictMono w} := isOpen_strictMono_tuples.measurableSet
  have mb : Measurable fun z : Fin l → ℝ => fun i => (z i - b) / sd :=
    measurable_pi_iff.2 fun i => by fun_prop
  refine ⟨ENNReal.ofReal (sd ^ l) * ENNReal.ofReal K, mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos sc0 l)).ne'
    (ENNReal.ofReal_pos.2 K0).ne', ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun A hA => ?_⟩
  set F : (Fin l → ℝ) → ℝ≥0∞ := fun z => ({z | StrictMono z} ∩ (fun z => fun i => (z i - b) / sd) ⁻¹' A).indicator
    (fun z => ENNReal.ofReal (heatLim τ b z * heatLim (1 - τ) b z)) z with hF
  have mL (s : ℝ) : Measurable fun z : Fin l → ℝ => heatLim s b z := by
    have c : Continuous (heatKernel s) := by unfold heatKernel; fun_prop
    have c' : Continuous fun z : Fin l → ℝ => heatLim s b z := by
      unfold heatLim
      refine (continuous_vander.mul (continuous_finsetProd _ fun i _ => c.comp ((continuous_apply i).sub
        continuous_const))).div_const _
    exact c'.measurable
  have mF : Measurable F := ((mL τ).mul (mL (1 - τ))).ennreal_ofReal.indicator (mS.inter (mb hA))
  have mW : Measurable fun w : Fin l → ℝ => ENNReal.ofReal (hermiteWeight w) :=
    continuous_hermiteWeight.measurable.ennreal_ofReal
  have cv : ∫⁻ z, F z = ENNReal.ofReal (sd ^ l) * ∫⁻ w, F (T w) := by
    have s : ∫⁻ w : Fin l → ℝ, F (T w) = ENNReal.ofReal ((sd ^ l)⁻¹) * ∫⁻ z, F z := by
      have mt : Measurable fun z : Fin l → ℝ => F ((fun _ => b) + z) := mF.comp (measurable_const_add _)
      have e (w : Fin l → ℝ) : T w = (fun _ => b) + sd • w := funext fun i => by simp [hT, smul_eq_mul]
      simp only [e]
      rw [← lintegral_map (f := fun z => F ((fun _ => b) + z)) mt (measurable_const_smul sd),
        Measure.map_addHaar_smul volume sc0.ne', lintegral_smul_measure, lintegral_add_left_eq_self F,
        Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos sc0 l)), smul_eq_mul]
    rw [s, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos sc0 l).le, mul_inv_cancel₀ (pow_ne_zero l sc0.ne'),
      ENNReal.ofReal_one, one_mul]
  have val (w : Fin l → ℝ) : F (T w) = ENNReal.ofReal K *
      ({w | StrictMono w} ∩ A).indicator (fun w => ENNReal.ofReal (hermiteWeight w)) w := by
    have iff : T w ∈ {z | StrictMono z} ∩ (fun z => fun i => (z i - b) / sd) ⁻¹' A ↔ w ∈ {w | StrictMono w} ∩ A := by
      refine and_congr (sm w) ?_
      change (fun i => (T w i - b) / sd) ∈ A ↔ w ∈ A
      rw [back]
    by_cases hw : w ∈ {w | StrictMono w} ∩ A
    · simp only [hF]
      rw [indicator_of_mem (iff.2 hw), indicator_of_mem hw, pt, ENNReal.ofReal_mul K0.le]
    · simp only [hF]
      rw [indicator_of_notMem (fun c => hw (iff.1 c)), indicator_of_notMem hw, mul_zero]
  have mI : Measurable (({w : Fin l → ℝ | StrictMono w} ∩ A).indicator fun w => ENNReal.ofReal (hermiteWeight w)) :=
    mW.indicator (mS.inter hA)
  rw [← lintegral_indicator (mS.inter (mb hA)), ← lintegral_indicator (mS.inter hA)]
  change ∫⁻ z, F z = _
  rw [cv]
  simp only [val]
  rw [lintegral_const_mul _ mI, mul_assoc]

/-- **l. 11445-11466**: the limit of one divided determinant, and the limit law of `(z_i - b)/√(τ(1-τ))` as both
lists tend to `(b, …, b)` -/
theorem coalescing_limit (l : ℕ) {τ : I} (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    let F : Filter (Fin l → ℝ) := 𝓝[{Y | StrictMono Y}] fun _ => b
    (∀ z : Fin l → ℝ, Tendsto (fun Y => Matrix.det (.of fun i j => heatKernel τ (z i - Y j)) / vander Y) F
      (𝓝 (vander z * (∏ i, heatKernel τ (z i - b)) / ∏ j : Fin l, ((Nat.factorial j : ℝ) * (τ : ℝ) ^ (j : ℕ))))) ∧
    IsProbabilityMeasure (limitLaw l) ∧
    ∀ A, MeasurableSet A → Tendsto (fun Z : (Fin l → ℝ) × (Fin l → ℝ) =>
      orderedLaw Z.1 Z.2 {w | (fun i => (pathAt Z.1 Z.2 w τ i - b) / √((τ : ℝ) * (1 - τ))) ∈ A}) (F ×ˢ F)
        (𝓝 (limitLaw l A)) := by
  intro F
  have τ0 := hτ.1
  have τ1 := hτ.2
  have τ1' : 0 < 1 - (τ : ℝ) := sub_pos.2 τ1
  refine ⟨fun z => tendsto_heat_div τ0 b z, isProbabilityMeasure_limitLaw l, fun A hA => ?_⟩
  set sd : ℝ := √((τ : ℝ) * (1 - τ)) with hsd
  set S : Set (Fin l → ℝ) := {z | StrictMono z} with hS
  have mS : MeasurableSet S := isOpen_strictMono_tuples.measurableSet
  set T : (Fin l → ℝ) → (Fin l → ℝ) := fun z i => (z i - b) / sd with hT
  have mT : Measurable T := measurable_pi_iff.2 fun i => by fun_prop
  set a : (Fin l → ℝ) × (Fin l → ℝ) → (Fin l → ℝ) → ℝ := fun Z z =>
    (heatMat τ z Z.2).det / vander Z.2 * ((heatMat (1 - τ) z Z.1).det / vander Z.1) with ha
  have ma (Z) : Measurable (a Z) := by
    have c (s : ℝ) (V : Fin l → ℝ) : Continuous fun z : Fin l → ℝ => (heatMat s z V).det := by
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      simp only [heatMat, Matrix.of_apply]
      unfold heatKernel
      fun_prop
    exact (((c _ _).div_const _).mul ((c _ _).div_const _)).measurable
  -- eventually the lists are strictly increasing and close to `b`
  have near : ∀ᶠ Y in F, StrictMono Y ∧ ∀ j, |Y j - b| ≤ 1 := by
    have c : ∀ᶠ Y : Fin l → ℝ in 𝓝 (fun _ => b), ∀ j, |Y j - b| ≤ 1 := by
      refine eventually_all.2 fun j => ?_
      have t : Tendsto (fun Y : Fin l → ℝ => |Y j - b|) (𝓝 fun _ => b) (𝓝 |b - b|) :=
        ((continuous_apply j).sub continuous_const).abs.tendsto _
      rw [sub_self, abs_zero] at t
      exact t.eventually_le_const one_pos
    exact eventually_mem_nhdsWithin.and (c.filter_mono nhdsWithin_le_nhds)
  have near2 : ∀ᶠ Z in F ×ˢ F, (StrictMono Z.1 ∧ ∀ j, |Z.1 j - b| ≤ 1) ∧ (StrictMono Z.2 ∧ ∀ j, |Z.2 j - b| ≤ 1) :=
    near.prod_mk near
  -- dominated convergence on every set
  obtain ⟨C1, C10, h1⟩ := exists_heat_div_bound l τ0 b
  obtain ⟨C2, C20, h2⟩ := exists_heat_div_bound l τ1' b
  set bound : (Fin l → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (C1 * ∏ i, exp (-(z i - b) ^ 2 / (8 * τ))) *
    ENNReal.ofReal (C2 * 1) with hbound
  have conv (E : Set (Fin l → ℝ)) : Tendsto (fun Z => ∫⁻ z in E, ENNReal.ofReal (a Z z)) (F ×ˢ F)
      (𝓝 (∫⁻ z in E, ENNReal.ofReal (heatLim τ b z * heatLim (1 - τ) b z))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence bound
      (.of_forall fun Z => (ma Z).ennreal_ofReal) (near2.mono fun Z hZ => .of_forall fun z => ?_) ?_
      (.of_forall fun z => ?_)
    · rw [hbound]
      dsimp only
      have p2 : (∏ i, exp (-(z i - b) ^ 2 / (8 * (1 - τ)))) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => (exp_pos _).le) fun i _ =>
          exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by linarith))
      have q1 : 0 ≤ C1 * ∏ i, exp (-(z i - b) ^ 2 / (8 * τ)) :=
        mul_nonneg C10 (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
      rw [← ENNReal.ofReal_mul q1]
      refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
      rw [ha]
      dsimp only
      rw [abs_mul]
      exact mul_le_mul (h1 z Z.2 hZ.2.1 hZ.2.2) ((h2 z Z.1 hZ.1.1 hZ.1.2).trans
        (mul_le_mul_of_nonneg_left p2 C20)) (abs_nonneg _) q1
    · refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
      have i := ((integrable_gauss_prod l τ0 b).const_mul C1).lintegral_lt_top
      have m : Measurable fun z : Fin l → ℝ => ENNReal.ofReal (C1 * ∏ i, exp (-(z i - b) ^ 2 / (8 * τ))) := by
        fun_prop
      rw [hbound, lintegral_mul_const _ m]
      exact ENNReal.mul_ne_top i.ne ENNReal.ofReal_ne_top
    · have t1 := (tendsto_heat_div τ0 b z).comp (tendsto_snd (f := F) (g := F))
      have t2 := (tendsto_heat_div τ1' b z).comp (tendsto_fst (f := F) (g := F))
      exact ENNReal.tendsto_ofReal (t1.mul t2)
  obtain ⟨c, c0, ct, hc⟩ := lintegral_heatLim (l := l) τ0 τ1 b
  have W := lintegral_weight_ordered l
  set Zw := ∫⁻ w in S, ENNReal.ofReal (hermiteWeight w) with hZw
  have Zw0 : Zw ≠ 0 := fun h => by
    rw [h, mul_zero] at W
    exact zero_ne_one W
  have Zwt : Zw ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top] at W
    · exact ENNReal.top_ne_one W
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (hermiteConst_pos l)).ne' (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l))
  have full : ∫⁻ z in S, ENNReal.ofReal (heatLim τ b z * heatLim (1 - τ) b z) = c * Zw := by
    have h := hc univ .univ
    simpa only [preimage_univ, inter_univ] using h
  have value : limitLaw l A = (c * ∫⁻ w in S ∩ A, ENNReal.ofReal (hermiteWeight w)) / (c * Zw) := by
    rw [ENNReal.mul_div_mul_left _ _ c0 ct, limitLaw_eq, cond_apply mS, withDensity_apply _ mS,
      withDensity_apply _ (mS.inter hA), ← hZw, ENNReal.div_eq_inv_mul]
  have num := conv (S ∩ T ⁻¹' A)
  have den := conv S
  rw [show ∫⁻ z in S ∩ T ⁻¹' A, ENNReal.ofReal (heatLim τ b z * heatLim (1 - τ) b z) =
      c * ∫⁻ w in S ∩ A, ENNReal.ofReal (hermiteWeight w) from hc A hA] at num
  rw [full] at den
  have lim := ENNReal.Tendsto.div num (Or.inr (mul_ne_zero c0 Zw0)) den (Or.inl (ENNReal.mul_ne_top ct Zwt))
  rw [← value] at lim
  refine lim.congr' (near2.mono fun Z hZ => ?_)
  obtain ⟨⟨hX, -⟩, hY, -⟩ := hZ
  have hd := one_time_density hX hY hτ
  have mpos : Measurable fun w : Fin l → C(I, ℝ) => pathAt Z.1 Z.2 w τ := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (continuous_pathAt_paths Z.1 Z.2 τ i).measurable
  set D : ℝ := Matrix.det (.of fun i j => heatKernel 1 (Z.1 i - Z.2 j)) with hD
  have D0 : 0 < D := (freeLaw_ordered_eq hX hY).2
  have vX := vander_pos hX
  have vY := vander_pos hY
  set N : ℝ := D / (vander Z.2 * vander Z.1) with hN
  have N0 : 0 < N := div_pos D0 (mul_pos vY vX)
  have dens (z : Fin l → ℝ) : Matrix.det (.of fun i j => heatKernel τ (z i - Z.2 j)) *
      Matrix.det (.of fun i j => heatKernel (1 - τ) (z i - Z.1 j)) / D = a Z z / N := by
    rw [ha, hN]
    dsimp only [heatMat]
    rw [div_mul_div_comm, div_div_div_cancel_right₀ (mul_pos vY vX).ne']
  have law (E : Set (Fin l → ℝ)) (hE : MeasurableSet E) :
      (orderedLaw Z.1 Z.2).map (fun w => pathAt Z.1 Z.2 w τ) E =
        (∫⁻ z in S ∩ E, ENNReal.ofReal (a Z z)) * (ENNReal.ofReal N)⁻¹ := by
    have m : Measurable fun z => ENNReal.ofReal (a Z z) := (ma Z).ennreal_ofReal
    rw [hd, withDensity_apply _ hE, Measure.restrict_restrict hE, inter_comm]
    change ∫⁻ z in S ∩ E, ENNReal.ofReal (_ / D) = _
    simp only [dens, ENNReal.ofReal_div_of_pos N0]
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const _ m
  have one : ∫⁻ z in S, ENNReal.ofReal (a Z z) = ENNReal.ofReal N := by
    obtain ⟨mO, pos, -⟩ := karlin_mcgregor isBridgePotential_zero hX hY
    have : IsProbabilityMeasure (orderedLaw Z.1 Z.2) := cond_isProbabilityMeasure pos.ne'
    have h := law univ .univ
    rw [Measure.map_apply mpos .univ, preimage_univ, measure_univ, inter_univ] at h
    have N1 : ENNReal.ofReal N ≠ 0 := (ENNReal.ofReal_pos.2 N0).ne'
    have k := congrArg (fun x => x * ENNReal.ofReal N) h
    simp only [one_mul, mul_assoc, ENNReal.inv_mul_cancel N1 ENNReal.ofReal_ne_top, mul_one] at k
    exact k.symm
  have h := law (T ⁻¹' A) (mT hA)
  rw [Measure.map_apply mpos (mT hA)] at h
  change _ = orderedLaw Z.1 Z.2 ((fun w => pathAt Z.1 Z.2 w τ) ⁻¹' (T ⁻¹' A))
  rw [h, one, div_eq_mul_inv]

end SGF.BridgeText
