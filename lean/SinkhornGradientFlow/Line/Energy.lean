module
public import SinkhornGradientFlow.Line.Slope
public import SinkhornGradientFlow.Empirical.Labels
public import SinkhornGradientFlow.Plans.SelfFactor

/-!
# The energy along the two-site configurations (lines 3601-3613)

`E(R) = S_ε(q_{X(R)}, p)` satisfies `E'(R) = -w(1-w) F(R)`; at a zero `R_*` of `F` in the window,
`E'(R_*) = 0` and `E''(R_*) = -w(1-w) F'(R_*) > 0` for all large `N`.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Real Asymptotics
open scoped NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Line

variable {ε : Coeff}

/-- a supporting inequality with a continuous slope gives the derivative -/
lemma hasDerivAt_of_support {φ g : ℝ → ℝ} {x : ℝ}
    (h : ∀ᶠ r in 𝓝 x, (r - x) * g x ≤ φ r - φ x ∧ (x - r) * g r ≤ φ x - φ r)
    (hg : ContinuousAt g x) : HasDerivAt φ (g x) x := by
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  have h2 : ∀ᶠ r in 𝓝 x, |g r - g x| ≤ c := by
    have := (Metric.tendsto_nhds.1 hg) c hc
    exact this.mono fun r hr => (Real.dist_eq _ _ ▸ hr).le
  filter_upwards [h, h2] with r hr hr2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have h0 : 0 ≤ φ r - φ x - (r - x) * g x := by linarith [hr.1]
  have h1 : φ r - φ x - (r - x) * g x ≤ (r - x) * (g r - g x) := by nlinarith [hr.2]
  rw [abs_of_nonneg h0]
  refine h1.trans ((le_abs_self _).trans ?_)
  rw [abs_mul, mul_comm c]
  exact mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)

lemma sum_config {N : ℕ} [NeZero N] (hN : 2 ≤ N) (R R' : ℝ) (B : ℝ → ℝ) :
    (N : ℝ)⁻¹ * ∑ i, ⟪config N R' i - config N R i, B (config N R i)⟫
      = (R' - R) * ((N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹)
        * (B ((1 - (N : ℝ)⁻¹) * R) - B (-((N : ℝ)⁻¹ * R)))) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  have h0 : ∀ r : ℝ, config (n + 1) r 0 = (1 - (((n + 1 : ℕ) : ℝ))⁻¹) * r := fun r => by
    simp [config]
  have h1 : ∀ (r : ℝ) (i : Fin n), config (n + 1) r i.succ = -((((n + 1 : ℕ) : ℝ))⁻¹ * r) :=
    fun r i => by simp [config, Fin.succ_ne_zero]
  simp only [h0, h1, inner_real, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- the step of the configuration is again such a configuration, at separation `R + h F(R)` -/
lemma particleStep_config {N : ℕ} [NeZero N] (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) (h : ℝ)
    {γ : PTwo ℝ} (hγ : γ.meas = gam ε) :
    particleStep ε γ h (config N R) = config N (R + h * sepF ε (N : ℝ)⁻¹ R) := by
  obtain ⟨hw, hw1⟩ := inv_nat_mem hN
  obtain ⟨m0, msep⟩ := velocity_twoSite (ε := ε) hw hw1 hR (isTwoSite_config N hN R) hγ
  set w := (N : ℝ)⁻¹ with hwN
  set q := empirical (config N R) with hq
  have vu : velocity ε q γ ((1 - w) * R) = (1 - w) * sepF ε w R := by
    linear_combination m0 + (1 - w) * msep
  have vl : velocity ε q γ (-(w * R)) = -(w * sepF ε w R) := by
    linear_combination m0 - w * msep
  funext i
  rcases eq_or_ne i 0 with hi | hi
  · have e : ∀ r, config N r i = (1 - w) * r := fun r => by simp [config, hi, hwN]
    simp only [particleStep, e, ← hq, vu, smul_eq_mul]
    ring
  · have e : ∀ r, config N r i = -(w * r) := fun r => by simp [config, hi, hwN]
    simp only [particleStep, e, ← hq, vl, smul_eq_mul]
    ring

/-- `E(R) = S_ε(q_{X(R)}, p)` -/
def energy (ε : Coeff) (γ : PTwo ℝ) (N : ℕ) [NeZero N] (R : ℝ) : ℝ :=
  sinkhornDiv ε (empirical (config N R)) γ

/-- `E'(R) = -w(1-w) F(R)` -/
theorem hasDerivAt_energy {N : ℕ} [NeZero N] (hN : 2 ≤ N) {γ : PTwo ℝ} (hγ : γ.meas = gam ε)
    {R : ℝ} (hR : 0 < R) :
    HasDerivAt (energy ε γ N)
      (-((N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) * sepF ε (N : ℝ)⁻¹ R)) R := by
  obtain ⟨hw, hw1⟩ := inv_nat_mem hN
  have h1w : (1 - (N : ℝ)⁻¹) ≠ 0 := (sub_pos.2 hw1).ne'
  set w := (N : ℝ)⁻¹ with hwN
  -- the cross and self payoffs and their slopes
  set Pc : ℝ → ℝ := fun r => payoff ε (empirical (config N r)) γ with hPc
  set Ps : ℝ → ℝ := fun r => payoff ε (empirical (config N r)) (empirical (config N r)) / 2 with hPs
  set gc : ℝ → ℝ := fun r => w * (r * (1 - crossB ε w r) / 2) with hgc
  set gs : ℝ → ℝ := fun r => w * (r * (selfProb ε w r - w)) with hgs
  have suppc : ∀ r r', 0 < r → (r' - r) * gc r ≤ Pc r' - Pc r := by
    intro r r' hr
    have h := average_inner_le_payoff_sub ε γ (config N r) (config N r')
    rw [sum_config hN r r' (fun x => condMean ε (empirical (config N r)) γ x)] at h
    obtain ⟨c0, c1⟩ := condMean_cross (ε := ε) hw hw1 hr (isTwoSite_config N hN r) hγ
    rw [← hwN, c0, c1] at h
    refine le_of_eq_of_le ?_ h
    simp only [hgc]
    field_simp
    ring
  have supps : ∀ r r', 0 < r → (r' - r) * gs r ≤ Ps r' - Ps r := by
    intro r r' hr
    have h := average_inner_self_le_payoff_sub ε (config N r) (config N r')
    rw [sum_config hN r r' (fun x => condMean ε (empirical (config N r)) (empirical (config N r)) x)]
      at h
    obtain ⟨c0, c1⟩ := condMean_self (ε := ε) hw hw1 (isTwoSite_config N hN r)
    rw [← hwN, c0, c1] at h
    refine le_of_eq_of_le ?_ h
    simp only [hgs]
    field_simp
    ring
  have pos : ∀ᶠ r in 𝓝 R, 0 < r := lt_mem_nhds hR
  have cb : ContinuousAt (crossB ε w) R := (hasDerivAt_crossB hw hw1 R).continuousAt
  have cs : ContinuousAt (selfProb ε w) R := (contDiff_selfProb hw hw1).continuous.continuousAt
  have dc : HasDerivAt Pc (gc R) R := by
    refine hasDerivAt_of_support (pos.mono fun r hr => ⟨suppc R r hR, suppc r R hr⟩) ?_
    exact continuousAt_const.mul
      ((continuousAt_id.mul (continuousAt_const.sub cb)).div_const 2)
  have ds : HasDerivAt Ps (gs R) R := by
    refine hasDerivAt_of_support (pos.mono fun r hr => ⟨supps R r hR, supps r R hr⟩) ?_
    exact continuousAt_const.mul (continuousAt_id.mul (cs.sub continuousAt_const))
  have h := (ds.add_const (payoff ε γ γ / 2)).sub dc
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · simp only [energy, sinkhornDiv_eq_payoff, Pi.sub_apply, hPs, hPc]
  · simp only [hgs, hgc, sepF]
    field_simp
    ring

/-- for all large `N`, `F' < 0` at every zero of `F` in the window -/
lemma eventually_deriv_sepF_neg (ε : Coeff) : ∀ᶠ N : ℕ in atTop, ∀ R, InWindow ε N R →
    sepF ε (N : ℝ)⁻¹ R = 0 → deriv (sepF ε (N : ℝ)⁻¹) R < 0 := by
  classical
  set Good : ℕ → ℝ → Prop := fun N R => InWindow ε N R ∧ sepF ε (N : ℝ)⁻¹ R = 0 with hGood
  set Bad : ℕ → ℝ → Prop := fun N R => Good N R ∧ ¬deriv (sepF ε (N : ℝ)⁻¹) R < 0 with hBad
  set Rs : ℕ → ℝ := fun N => if h : ∃ R, Bad N R then h.choose else
    if h' : ∃ R, Good N R then h'.choose else 0 with hRs
  have hR : ∀ᶠ N : ℕ in atTop, Good N (Rs N) := by
    filter_upwards [exists_zero_sepF ε] with N h
    have h' : ∃ R, Good N R := h
    by_cases hb : ∃ R, Bad N R
    · simp only [hRs, dif_pos hb]; exact hb.choose_spec.1
    · simp only [hRs, dif_neg hb, dif_pos h']; exact h'.choose_spec
  have hlim := (slope_at_zero ε Rs hR).2.2.2.2
  filter_upwards [hlim.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 3),
    eventually_ge_atTop 2] with N h hN R hw h0
  by_contra hcon
  have hb : ∃ R, Bad N R := ⟨R, ⟨hw, h0⟩, hcon⟩
  have e : Rs N = hb.choose := by simp only [hRs, dif_pos hb]
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h1 := (div_pos_iff_of_pos_right hlog).1 h
  rw [e] at h1
  exact hb.choose_spec.2 (neg_pos.1 h1)

/-- **The local minimum of the energy (lines 3607-3613).**  For all large `N`, at every zero `R_*`
of `F` in the window, `E'(R_*) = 0` and `E''(R_*) = -w(1-w) F'(R_*) > 0`, `w = 1/N`. -/
theorem energy_local_min (ε : Coeff) {γ : PTwo ℝ}
    (hγ : γ.meas = gaussianReal 0 (Coeff.nn ε / 2)) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ R, InWindow ε N R → sepF ε (N : ℝ)⁻¹ R = 0 →
      HasDerivAt (energy ε γ N) 0 R ∧
      HasDerivAt (deriv (energy ε γ N))
        (-((N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) * deriv (sepF ε (N : ℝ)⁻¹) R)) R ∧
      0 < -((N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) * deriv (sepF ε (N : ℝ)⁻¹) R) := by
  change γ.meas = gam ε at hγ
  filter_upwards [eventually_deriv_sepF_neg ε, eventually_ge_atTop 2] with N hneg hN _ R hwin h0
  obtain ⟨hw, hw1⟩ := inv_nat_mem hN
  have hR := hwin.1
  have hd := hasDerivAt_energy (ε := ε) hN hγ hR
  rw [h0, mul_zero, neg_zero] at hd
  have hF : HasDerivAt (sepF ε (N : ℝ)⁻¹) (deriv (sepF ε (N : ℝ)⁻¹) R) R :=
    (hasDerivAt_sepF hw hw1 hR h0).differentiableAt.hasDerivAt
  refine ⟨hd, ?_, ?_⟩
  · refine ((hF.const_mul ((N : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹))).neg).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hR] with r hr
    exact (hasDerivAt_energy hN hγ hr).deriv
  · exact neg_pos.2 (mul_neg_of_pos_of_neg (mul_pos hw (sub_pos.2 hw1)) (hneg R hwin h0))

end SGF.Line
