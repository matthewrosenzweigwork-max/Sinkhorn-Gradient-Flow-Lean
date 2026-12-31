module
public import SinkhornGradientFlow.Line.TwoSiteEnergy
public import SinkhornGradientFlow.Flow.Continuity
public import SinkhornGradientFlow.Flow.Energy
public import SinkhornGradientFlow.Flow.Realize

/-!
# Necessity of the logarithm for descent (Proposition `logstep`, line 3516)
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Real Asymptotics
open scoped NNReal ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Line

variable {ε : Coeff}

/-! ### dependence on the target -/

lemma payoff_comm (ε : Coeff) (q ν : PTwo ℝ) : payoff ε q ν = payoff ε ν q := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  rw [(payoff_spec ε q ν).1 f g h, (payoff_spec ε ν q).1 g f h.swap, add_comm]

/-- the cross mean at a particle depends continuously on the target in `W₂` -/
lemma tendsto_condMean_target (ε : Coeff) {N : ℕ} [NeZero N] (X : Fin N → ℝ) (γ : PTwo ℝ)
    (i : Fin N) : Tendsto (fun ν => condMean ε (empirical X) ν (X i)) (𝓝 γ)
      (𝓝 (condMean ε (empirical X) γ (X i))) := by
  choose pm hpm Y Y' h1 h2 h3 hY hY' hd using fun ν : PTwo ℝ => exists_isCoupling_norm_eq_dist γ ν
  have dY : Tendsto (fun ν => ‖Y ν - Y' ν‖) (𝓝 γ) (𝓝 0) := by
    simp only [hd]
    exact (tendsto_iff_dist_tendsto_zero.1 (tendsto_id (x := 𝓝 γ))).congr fun ν => dist_comm _ _
  have h := tendsto_eLpNorm_condMean_sub (L := 𝓝 γ) (l₁ := fun _ => labelLaw N) (l₂ := pm) (ε := ε)
    (εn := fun _ => ε) tendsto_const_nhds (q := empirical X) (ν := γ) (X := fun _ => toLabel X)
    (X' := fun _ => toLabel X) (Y := Y) (Y' := Y') (fun _ => lawOf_toLabel X) hY
    (by simp) dY
  simp only [lawOf_toLabel, hY', toLabel_apply] at h
  rw [tendsto_iff_dist_tendsto_zero]
  set d : PTwo ℝ → Fin N → ℝ := fun ν j =>
    condMean ε (empirical X) γ (X j) - condMean ε (empirical X) ν (X j) with hdd
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hb : ∀ ν, ENNReal.ofReal (dist (condMean ε (empirical X) ν (X i))
        (condMean ε (empirical X) γ (X i)))
      ≤ ENNReal.ofReal (√N) * eLpNorm (fun w => condMean ε (empirical X) γ (X w)
          - condMean ε (empirical X) ν (X w)) 2 (labelLaw N) := by
    intro ν
    have m : MemLp (d ν) 2 (labelLaw N) := MemLp.of_discrete
    change _ ≤ _ * eLpNorm (d ν) 2 (labelLaw N)
    rw [← eLpNorm_congr_ae m.coeFn_toLp,
      eLpNorm_eq_ofReal_norm, ← ENNReal.ofReal_mul (sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : ‖m.toLp (d ν)‖ ^ 2 = (N : ℝ)⁻¹ * ∑ j, d ν j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_labelLaw]
      refine integral_congr_ae ?_
      filter_upwards [m.coeFn_toLp] with w hw
      simp only [hw, inner_real, sq]
    have h5 : d ν i ^ 2 ≤ N * ‖m.toLp (d ν)‖ ^ 2 := by
      rw [h4, mul_inv_cancel_left₀ hN.ne']
      exact Finset.single_le_sum (f := fun j => d ν j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [dist_comm, Real.dist_eq]
    change |d ν i| ≤ _
    refine (abs_le_of_sq_le_sq ?_ (by positivity))
    rwa [mul_pow, sq_sqrt hN.le]
  have h6 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (√N)) h (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h6
  have h7 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6
    (fun _ => zero_le) hb
  have h8 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h7
  refine h8.congr fun ν => ?_
  simp [ENNReal.toReal_ofReal dist_nonneg]

lemma dist_empirical_le {N : ℕ} [NeZero N] (Z Z' : Fin N → ℝ) :
    dist (empirical Z) (empirical Z') ≤ ‖toLabel Z - toLabel Z'‖ := by
  have h := dist_lawOf_le (toLabel Z) (toLabel Z')
  rwa [lawOf_toLabel, lawOf_toLabel] at h

lemma tendsto_empirical {N : ℕ} [NeZero N] {α : Type*} {l : Filter α} {Z : α → Fin N → ℝ}
    {Z0 : Fin N → ℝ} (h : ∀ i, Tendsto (fun a => Z a i) l (𝓝 (Z0 i))) :
    Tendsto (fun a => empirical (Z a)) l (𝓝 (empirical Z0)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 : Tendsto (fun a => √((N : ℝ)⁻¹ * ∑ i, (Z a i - Z0 i) ^ 2)) l (𝓝 0) := by
    have h2 : Tendsto (fun a => (N : ℝ)⁻¹ * ∑ i, (Z a i - Z0 i) ^ 2) l
        (𝓝 ((N : ℝ)⁻¹ * ∑ i : Fin N, (Z0 i - Z0 i) ^ 2)) :=
      (tendsto_finsetSum _ fun i _ => ((h i).sub_const (Z0 i)).pow 2).const_mul _
    simpa using h2.sqrt
  refine squeeze_zero (fun _ => dist_nonneg) (fun a => (dist_empirical_le _ _).trans_eq ?_) h1
  rw [← sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_labelLaw]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (toLabel (Z a)) (toLabel Z0)] with w w1
  rw [w1, Pi.sub_apply, toLabel_apply, toLabel_apply, inner_real, sq]

/-- the change of the divergence in one step is continuous in the target -/
lemma tendsto_stepChange (ε : Coeff) {N : ℕ} [NeZero N] (X : Fin N → ℝ) (h : ℝ) (γ : PTwo ℝ) :
    Tendsto (fun ν => sinkhornDiv ε (empirical (particleStep ε ν h X)) ν
        - sinkhornDiv ε (empirical X) ν) (𝓝 γ)
      (𝓝 (sinkhornDiv ε (empirical (particleStep ε γ h X)) γ - sinkhornDiv ε (empirical X) γ)) := by
  set S : PTwo ℝ → ℝ := fun q => payoff ε q q / 2 with hS
  have e : ∀ q ν : PTwo ℝ, sinkhornDiv ε q ν - sinkhornDiv ε (empirical X) ν
      = (S q - S (empirical X)) - (payoff ε q ν - payoff ε (empirical X) ν) := by
    intro q ν
    simp only [sinkhornDiv_eq_payoff, hS]
    ring
  simp only [e]
  have hZ : Tendsto (fun ν => empirical (particleStep ε ν h X)) (𝓝 γ)
      (𝓝 (empirical (particleStep ε γ h X))) := by
    refine tendsto_empirical fun i => ?_
    simp only [particleStep, velocity]
    exact (((tendsto_condMean_target ε X γ i).sub_const _).const_smul h).const_add _
  have dZ := tendsto_iff_dist_tendsto_zero.1 hZ
  have dν : Tendsto (fun ν : PTwo ℝ => dist ν γ) (𝓝 γ) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 tendsto_id
  set q0 := empirical (particleStep ε γ h X) with hq0
  -- payoff against a moving target
  have pc : ∀ q : PTwo ℝ, Tendsto (fun ν => payoff ε q ν) (𝓝 γ) (𝓝 (payoff ε q γ)) := by
    intro q
    rw [tendsto_iff_dist_tendsto_zero]
    have hz : Tendsto (fun ν : PTwo ℝ => √(∫ y, ‖y‖ ^ 2 ∂q.meas) * dist ν γ) (𝓝 γ) (𝓝 0) := by
      have := dν.const_mul (√(∫ y, ‖y‖ ^ 2 ∂q.meas))
      rwa [mul_zero] at this
    refine squeeze_zero (g := fun ν => √(∫ y, ‖y‖ ^ 2 ∂q.meas) * dist ν γ)
      (fun _ => dist_nonneg) (fun ν => ?_) hz
    rw [Real.dist_eq, payoff_comm ε q ν, payoff_comm ε q γ]
    exact abs_payoff_sub_le ε q ν γ
  have hself : Tendsto (fun ν => S (empirical (particleStep ε ν h X))) (𝓝 γ) (𝓝 (S q0)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    set c := √(∫ y, ‖y‖ ^ 2 ∂q0.meas)
    refine squeeze_zero (g := fun ν => (2 * c + dist (empirical (particleStep ε ν h X)) q0)
      * dist (empirical (particleStep ε ν h X)) q0) (fun _ => dist_nonneg) (fun ν => ?_)
      (by simpa using (dZ.const_add (2 * c)).mul dZ)
    rw [Real.dist_eq]
    refine (abs_payoff_self_sub_le ε _ q0).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    have := sqrt_integral_sq_le_add_dist (empirical (particleStep ε ν h X)) q0
    linarith
  have hcross : Tendsto (fun ν => payoff ε (empirical (particleStep ε ν h X)) ν) (𝓝 γ)
      (𝓝 (payoff ε q0 γ)) := by
    have h1 : Tendsto (fun ν => payoff ε (empirical (particleStep ε ν h X)) ν - payoff ε q0 ν)
        (𝓝 γ) (𝓝 0) := by
      set c := √(∫ y, ‖y‖ ^ 2 ∂γ.meas)
      refine squeeze_zero_norm (a := fun ν => (c + dist ν γ)
        * dist (empirical (particleStep ε ν h X)) q0) (fun ν => ?_)
        (by simpa using (dν.const_add c).mul dZ)
      rw [Real.norm_eq_abs]
      refine (abs_payoff_sub_le ε ν _ q0).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      have := sqrt_integral_sq_le_add_dist ν γ
      linarith
    have h2 := h1.add (pc q0)
    rw [zero_add] at h2
    exact h2.congr fun ν => by ring
  exact (hself.sub_const _).sub (hcross.sub (pc (empirical X)))

/-! ### the step increases the energy -/

/-- if `E' = g`, `g(x) = 0`, `g'(x) = κ > 0` and `x + u(t)` is farther from `x` than `x + t`, then
`E` is larger there -/
lemma exists_increase {E g u : ℝ → ℝ} {x κ c : ℝ} (hE : ∀ᶠ r in 𝓝 x, HasDerivAt E (g r) r)
    (hg : HasDerivAt g κ x) (hg0 : g x = 0) (hκ : 0 < κ) (hu : HasDerivAt u c 0) (hu0 : u 0 = 0)
    (hc : 1 < |c|) : ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ → E (x + t) < E (x + u t) := by
  set m := (1 + |c|) / 2 with hm
  have hm1 : 1 < m := by rw [hm]; linarith
  have hmc : m < |c| := by rw [hm]; linarith
  set M := |c| + 1 with hM
  set η := κ * (m ^ 2 - 1) / (4 * (m ^ 2 + 1)) with hη
  have hm2 : 1 < m ^ 2 := one_lt_pow₀ hm1 two_ne_zero
  have hη0 : 0 < η := by
    rw [hη]
    exact div_pos (mul_pos hκ (sub_pos.2 hm2)) (by positivity)
  -- the Taylor estimate
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt E (g (x + t)) (x + t) ∧ |g (x + t) - κ * t| ≤ η * |t| := by
    have h1 : Tendsto (fun t : ℝ => x + t) (𝓝 0) (𝓝 x) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add x
    have h2 := (hasDerivAt_iff_isLittleO_nhds_zero.1 hg)
    have h3 := isLittleO_iff.1 h2 hη0
    filter_upwards [h1.eventually hE, h3] with t ht ht2
    refine ⟨ht, ?_⟩
    simpa only [hg0, sub_zero, smul_eq_mul, mul_comm t, Real.norm_eq_abs] using ht2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hb
  have taylor : ∀ t : ℝ, |t| < δ → |E (x + t) - E x - κ * t ^ 2 / 2| ≤ η * t ^ 2 := by
    intro t ht
    have hs : ∀ s ∈ uIcc 0 t, |s| ≤ |t| := by
      intro s hs
      have := abs_sub_left_of_mem_uIcc hs
      simpa using this
    have h := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => E (x + s) - κ * s ^ 2 / 2) (f' := fun s => g (x + s) - κ * s)
      (C := η * |t|) (x := 0) (y := t) (fun s hs' => by
        have hsδ : dist s 0 < δ := by
          rw [dist_zero_right, Real.norm_eq_abs]; exact (hs s hs').trans_lt ht
        have h1 := (hball hsδ).1.comp_const_add x s
        have h2 := ((hasDerivAt_pow 2 s).const_mul κ).div_const 2
        refine (h1.sub (h2.congr_deriv ?_)).hasDerivWithinAt
        push_cast; ring) (fun s hs' => by
        have hsδ : dist s 0 < δ := by
          rw [dist_zero_right, Real.norm_eq_abs]; exact (hs s hs').trans_lt ht
        rw [Real.norm_eq_abs]
        exact (hball hsδ).2.trans (mul_le_mul_of_nonneg_left (hs s hs') hη0.le))
      left_mem_uIcc right_mem_uIcc
    simp only [add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, Real.norm_eq_abs] at h
    rw [mul_assoc, abs_mul_abs_self, ← sq] at h
    rwa [show E (x + t) - E x - κ * t ^ 2 / 2 = E (x + t) - κ * t ^ 2 / 2 - E x by ring]
  -- the size of `u t`
  have hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), m < |u t / t| ∧ |u t / t| < M := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.1 hu).abs
    have h' : Tendsto (fun t => |u t / t|) (𝓝[≠] 0) (𝓝 |c|) := by
      refine h.congr fun t => ?_
      rw [zero_add, hu0, sub_zero, smul_eq_mul, inv_mul_eq_div]
    exact (h'.eventually_const_lt hmc).and (h'.eventually_lt_const (by rw [hM]; linarith))
  obtain ⟨δ2, hδ2, hball2⟩ := Metric.mem_nhdsWithin_iff.1 hr
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨min δ2 (min δ (δ / M)), lt_min hδ2 (lt_min hδ (div_pos hδ hM0)), fun t ht0 ht => ?_⟩
  have t2 : |t| < δ2 := ht.trans_le (min_le_left _ _)
  have td : |t| < δ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have tM : |t| < δ / M := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hq : m < |u t / t| ∧ |u t / t| < M :=
    hball2 ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact t2, ht0⟩
  have ht' : 0 < |t| := abs_pos.2 ht0
  rw [abs_div, lt_div_iff₀ ht', div_lt_iff₀ ht'] at hq
  have uδ : |u t| < δ := by
    refine hq.2.trans_le ?_
    have := mul_le_mul_of_nonneg_left tM.le hM0.le
    rwa [mul_div_cancel₀ _ hM0.ne'] at this
  have a1 := abs_le.1 (taylor t td)
  have a2 := abs_le.1 (taylor (u t) uδ)
  have hsq : m ^ 2 * t ^ 2 ≤ u t ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hm1.le) ht'.le) hq.1.le 2
    rwa [mul_pow, sq_abs, sq_abs] at this
  have ht2 : 0 < t ^ 2 := pow_two_pos_of_ne_zero ht0
  have hηm : η * (m ^ 2 + 1) = κ * (m ^ 2 - 1) / 4 := by
    rw [hη]
    have : (m ^ 2 + 1) ≠ 0 := by positivity
    field_simp
  have hηκ : η ≤ κ / 4 := by
    rw [hη, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have key : (κ / 2 + η) * t ^ 2 < (κ / 2 - η) * u t ^ 2 := by
    have h1 : (κ / 2 - η) * (m ^ 2 * t ^ 2) ≤ (κ / 2 - η) * u t ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    have h2 : 0 < (κ * (m ^ 2 - 1) / 2 - η * (m ^ 2 + 1)) * t ^ 2 := by
      refine mul_pos ?_ ht2
      rw [hηm]
      have := mul_pos hκ (sub_pos.2 hm2)
      linarith
    nlinarith
  nlinarith [a1.2, a2.1]

/-- **Proposition `logstep`** (line 3516). -/
theorem log_step_necessary_aux (ε : Coeff) (hN : ℕ → ℝ)
    (hlog : (6 : EReal) < liminf (fun N : ℕ => ((hN N * Real.log N : ℝ) : EReal)) atTop)
    {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 (Coeff.nn ε / 2)) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∃ X : Fin N → ℝ,
      sinkhornDiv ε (empirical X) γ < sinkhornDiv ε (empirical (particleStep ε γ (hN N) X)) γ ∧
      ∃ ρ > 0, ∀ ν : PTwo ℝ, ν.meas.support.Finite → dist ν γ < ρ →
        sinkhornDiv ε (empirical X) ν < sinkhornDiv ε (empirical (particleStep ε ν (hN N) X)) ν := by
  classical
  have hγ' : γ.meas = gam ε := hγ
  -- a real constant above `6`
  obtain ⟨c, hc6, hc⟩ := EReal.exists_between_coe_real hlog
  have hc6' : (6 : ℝ) < c := EReal.coe_lt_coe_iff.1 hc6
  have hbig : ∀ᶠ N : ℕ in atTop, c < hN N * Real.log N :=
    (eventually_lt_of_lt_liminf hc).mono fun N h => EReal.coe_lt_coe_iff.1 h
  -- the zeros
  set Rs : ℕ → ℝ := fun N => if h : ∃ R, InWindow ε N R ∧ sepF ε (N : ℝ)⁻¹ R = 0 then h.choose
    else 0 with hRs
  have hR : ∀ᶠ N : ℕ in atTop, InWindow ε N (Rs N) ∧ sepF ε (N : ℝ)⁻¹ (Rs N) = 0 := by
    filter_upwards [exists_zero_sepF ε] with N h
    simp only [hRs, dif_pos h]
    exact h.choose_spec
  have hlim := (slope_at_zero ε Rs hR).2.2.2.2
  have h2c : 2 / c < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  filter_upwards [hR, hbig, hlim.eventually_const_lt h2c, eventually_ge_atTop 2,
    (two_site_energy ε hγ).2] with N hz hb hs hN2 hmin _
  obtain ⟨hwin, h0⟩ := hz
  obtain ⟨hw, hw1⟩ := inv_nat_mem hN2
  set R := Rs N with hRN
  set h := hN N with hhN
  set w := (N : ℝ)⁻¹ with hwN
  obtain ⟨-, hdd, hκ⟩ := hmin R hwin h0
  rw [hdd.deriv] at hκ
  have hR0 := hwin.1
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
  have hh : 0 < h := by
    have : 0 < h * Real.log N := lt_trans (by linarith) hb
    exact pos_of_mul_pos_left this hlogN.le
  set F' := deriv (sepF ε w) R with hF'
  have hF : HasDerivAt (sepF ε w) F' R :=
    (hasDerivAt_sepF hw hw1 hR0 h0).differentiableAt.hasDerivAt
  have hstep : 2 < -(h * F') := by
    have h1 : 2 / c * Real.log N < -F' := (lt_div_iff₀ hlogN).1 hs
    have h2 := mul_lt_mul_of_pos_left h1 hh
    have h3 : 2 < h * (2 / c * Real.log N) := by
      have e : h * (2 / c * Real.log N) = 2 * (h * Real.log N) / c := by ring
      rw [e, lt_div_iff₀ (by linarith)]
      linarith
    linarith
  set k := w * (1 - w) with hk
  have hk0 : 0 < k := mul_pos hw (sub_pos.2 hw1)
  set g : ℝ → ℝ := fun r => -(k * sepF ε w r) with hg
  set u : ℝ → ℝ := fun t => t + h * sepF ε w (R + t) with hu
  have hud : HasDerivAt u (1 + h * F') 0 := by
    have h1 : HasDerivAt (sepF ε w) F' (R + 0) := by rwa [add_zero]
    exact (hasDerivAt_id (0 : ℝ)).add ((h1.comp_const_add R 0).const_mul h)
  have hE : ∀ᶠ r in 𝓝 R, HasDerivAt (energy ε γ N) (g r) r := by
    filter_upwards [lt_mem_nhds hR0] with r hr
    refine ((two_site_energy ε hγ).1 N hN2 r hr).congr_deriv ?_
    rw [neg_mul]
  have hgd : HasDerivAt g (-(k * F')) R := (hF.const_mul k).neg
  have hκ' : 0 < -(k * F') := by rwa [neg_mul] at hκ
  obtain ⟨δ, hδ, hinc⟩ := exists_increase (x := R) (u := u) (c := 1 + h * F') hE hgd
    (by simp only [hg, h0, mul_zero, neg_zero]) hκ' hud
    (by simp only [hu, add_zero, h0, mul_zero])
    (by rw [lt_abs]; right; linarith)
  set t := min (δ / 2) (R / 2) with ht
  have ht0 : 0 < t := lt_min (half_pos hδ) (half_pos hR0)
  have htd : |t| < δ := by
    rw [abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hinc' := hinc t ht0.ne' htd
  have hRt : 0 < R + t := add_pos hR0 ht0
  set X := config N (R + t) with hX
  have hstepX : particleStep ε γ h X = config N (R + u t) := by
    rw [hX, particleStep_config hN2 hRt h hγ']
    congr 1
    simp only [hu, ← hwN]
    ring
  have hpos : sinkhornDiv ε (empirical X) γ
      < sinkhornDiv ε (empirical (particleStep ε γ h X)) γ := by
    rw [hstepX]
    exact hinc'
  refine ⟨X, hpos, ?_⟩
  have htend := tendsto_stepChange ε X h γ
  have hev := htend.eventually_const_lt (sub_pos.2 hpos)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ρ, hρ, fun ν _ hν => sub_pos.1 (hball hν)⟩

end SGF.Line
