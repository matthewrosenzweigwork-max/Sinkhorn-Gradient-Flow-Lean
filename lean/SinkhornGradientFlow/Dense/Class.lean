module
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Flow.ConditionalMeanL2
import SinkhornGradientFlow.Functional.Moments
import SinkhornGradientFlow.Strict.TargetBounds

/-! # The curvature class with its local topology

Manuscript, l. 7613–7621: within the class, local uniform convergence of the potentials gives convergence of the normalisers and in `W₂`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Dense
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {m L : ℝ}

/-- `U` lies in the class of l. 7667–7670, without the normalisation `U(0) = 0` -/
def IsClass (m L : ℝ) (U : V → ℝ) : Prop := ContDiff ℝ ∞ U ∧ HessianGE m U ∧ HessianLE L U

/-- `U'` is within `δ` of `U` on the ball of radius `R` through order `k` -/
def Near (R δ : ℝ) (k : ℕ) (U' U : V → ℝ) : Prop := ∀ i ≤ k, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ i U' x - iteratedFDeriv ℝ i U x‖ ≤ δ

/-- `s` is a strict finite equilibrium of a target of the class at distance less than `r`, l. 7638–7643 with `r/3` for `r` -/
def IsStrictPair (ε : Coeff) (m L r : ℝ) (p s : PTwo V) : Prop := p ∈ targetClass ⊤ m L ∧ HasStrictEquilibrium ε p s ∧ dist s p < r

variable {U : V → ℝ}

theorem IsClass.contDiff_two (h : IsClass m L U) : ContDiff ℝ 2 U := h.1.of_le (by simp)

theorem IsClass.mem (h : IsClass m L U) {p : PTwo V} (hp : HasPotential p U) : p ∈ targetClass ⊤ m L := ⟨U, h.1, h.2.1, h.2.2, hp⟩

theorem exists_isClass_of_mem {p : PTwo V} (hp : p ∈ targetClass ⊤ m L) : ∃ U, IsClass m L U ∧ HasPotential p U := by
  obtain ⟨U, h1, h2, h3, h4⟩ := hp
  exact ⟨U, ⟨h1, h2, h3⟩, h4⟩

theorem IsClass.mono (h : IsClass m L U) {m' L' : ℝ} (hm : m' ≤ m) (hL : L ≤ L') : IsClass m' L' U :=
  ⟨h.1, fun x v => (by gcongr : m' * ‖v‖ ^ 2 ≤ m * ‖v‖ ^ 2).trans (h.2.1 x v), fun x v => (h.2.2 x v).trans (by gcongr)⟩

/-- a function of the class with `m > 0` is the potential of a law -/
theorem IsClass.exists_law (h : IsClass m L U) (hm : 0 < m) : ∃ p : PTwo V, HasPotential p U := by
  obtain ⟨-, h1, h2, -⟩ := target_moments hm h.contDiff_two h.2.1
  exact ⟨WassersteinSpace.mk ⟨_, h1⟩ h2, PTwo.meas_mk _ _⟩

/-- values on the unit ball control the growth -/
theorem growth_of_ball (hU : ContDiff ℝ 2 U) (hH : HessianGE m U) (hm : 0 < m) {M : ℝ} (hM : ∀ x, ‖x‖ ≤ 1 → |U x| ≤ M) (x : V) :
    m / 4 * ‖x‖ ^ 2 - (M + (2 * M + m) ^ 2 / m) ≤ U x := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp))
  have hsq : m / 4 * ‖x‖ ^ 2 - (M + (2 * M + m) ^ 2 / m) ≤ m / 2 * ‖x‖ ^ 2 - (2 * M + m / 2) * ‖x‖ - M := by
    have h1 : (2 * M + m / 2) * ‖x‖ ≤ m / 4 * ‖x‖ ^ 2 + (2 * M + m) ^ 2 / m := by
      have h2 : (2 * M + m) ^ 2 / m = (2 * M + m) * ((2 * M + m) / m) := by ring
      have h3 : 0 ≤ m / 4 * (‖x‖ - 2 * ((2 * M + m) / m)) ^ 2 := by positivity
      have h4 : m * ((2 * M + m) / m) = 2 * M + m := by field_simp
      have h5 : m / 4 * (‖x‖ - 2 * ((2 * M + m) / m)) ^ 2 = m / 4 * ‖x‖ ^ 2 - (m * ((2 * M + m) / m)) * ‖x‖ + (m * ((2 * M + m) / m)) * ((2 * M + m) / m) := by ring
      rw [h5, h4] at h3
      rw [h2]
      nlinarith [norm_nonneg x, mul_nonneg hm.le (norm_nonneg x)]
    linarith
  refine hsq.trans ?_
  by_cases hx : ‖x‖ ≤ 1
  · have h1 := (abs_le.1 (hM x hx)).1
    nlinarith [norm_nonneg x, mul_nonneg hm.le (norm_nonneg x), mul_nonneg hM0 (norm_nonneg x)]
  · rw [not_le] at hx
    have hr : 0 < ‖x‖ := by linarith
    set r := ‖x‖ with hrd
    obtain ⟨-, h0⟩ := HessianGE.strongConvexOn hU hH
    have h1 := @h0 0 (mem_univ _) x (mem_univ _) (1 - r⁻¹) r⁻¹
      (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hx.le) (by positivity) (by ring)
    have h2 := (abs_le.1 (hM (r⁻¹ • x) (by rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← hrd, inv_mul_cancel₀ hr.ne']))).1
    have h3 := (abs_le.1 (hM 0 (by simp))).2
    simp only [smul_zero, zero_add, smul_eq_mul, zero_sub, norm_neg, ← hrd] at h1
    have h4 : (1 - r⁻¹) * r⁻¹ * (m / 2 * r ^ 2) = m / 2 * (r - 1) := by field_simp
    rw [h4] at h1
    have h5 : -M * r ≤ (r - 1) * M + U x - m / 2 * (r - 1) * r := by
      have h6 := mul_le_mul_of_nonneg_right (h2.trans h1) hr.le
      have h7 : ((1 - r⁻¹) * U 0 + r⁻¹ * U x - m / 2 * (r - 1)) * r = (r - 1) * U 0 + U x - m / 2 * (r - 1) * r := by field_simp
      rw [h7] at h6
      nlinarith
    nlinarith

/-- **l. 7613–7619**: within the class, local uniform convergence of the potentials gives convergence of the normalisers and convergence in `W₂` -/
theorem tendsto_of_local (hm : 0 < m) {Uj : ℕ → V → ℝ} {U : V → ℝ} (hj : ∀ j, IsClass m L (Uj j)) (hU : IsClass m L U) (h : TendstoLocallyUniformly Uj U atTop)
    {pj : ℕ → PTwo V} {p : PTwo V} (hpj : ∀ j, HasPotential (pj j) (Uj j)) (hp : HasPotential p U) :
    Tendsto (fun j => ∫ x, Real.exp (-Uj j x)) atTop (𝓝 (∫ x, Real.exp (-U x))) ∧ Tendsto pj atTop (𝓝 p) := by
  have cU := hU.1.continuous
  have cj := fun j => (hj j).1.continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn cU.continuousOn
  have h1 : ∀ᶠ j in atTop, ∀ x, ‖x‖ ≤ 1 → |Uj j x| ≤ M + 1 := by
    have h2 := Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0 : V) 1)).1
      (h.tendstoLocallyUniformlyOn (s := Metric.closedBall 0 1))) 1 one_pos
    filter_upwards [h2] with j hj x hx
    have h3 := hj x (mem_closedBall_zero_iff.2 hx)
    have h4 := hM x (mem_closedBall_zero_iff.2 hx)
    rw [Real.dist_eq] at h3
    rw [Real.norm_eq_abs] at h4
    have := abs_sub_abs_le_abs_sub (Uj j x) (U x)
    rw [abs_sub_comm] at this
    linarith
  set K := (M + 1) + (2 * (M + 1) + m) ^ 2 / m with hK
  have hgrow : ∀ᶠ j in atTop, ∀ x, Real.exp (-Uj j x) ≤ Real.exp K * Real.exp (-(m / 4) * ‖x‖ ^ 2) := by
    filter_upwards [h1] with j hj' x
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [growth_of_ball (hj j).contDiff_two (hj j).2.1 hm hj' x])
  have hpt : ∀ x, Tendsto (fun j => Uj j x) atTop (𝓝 (U x)) := fun x => h.tendsto_at x
  have hdom : ∀ {c : ℝ}, 0 < c → Integrable fun x : V => Real.exp (-c * ‖x‖ ^ 2) := fun hc => integrable_exp_neg_mul_sq_norm hc
  -- the normalisers
  have hZ : Tendsto (fun j => ∫ x, Real.exp (-Uj j x)) atTop (𝓝 (∫ x, Real.exp (-U x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp K * Real.exp (-(m / 4) * ‖x‖ ^ 2)) (.of_forall fun j => ?_) ?_
      ((hdom (by positivity)).const_mul _) (ae_of_all _ fun x => ?_)
    · have := cj j; fun_prop
    · filter_upwards [hgrow] with j hj
      exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hj x
    · exact (Real.continuous_exp.tendsto _).comp (hpt x).neg
  refine ⟨hZ, ?_⟩
  obtain ⟨hZ0, hpd⟩ := hp.density
  set Z := ∫ x, Real.exp (-U x) with hZd
  have hZj := fun j => (hpj j).density
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hgrow.and (hZ.eventually (lt_mem_nhds (half_lt_self hZ0))))
  refine (tendsto_add_atTop_iff_nat j₀).1 (tendsto_of_weak_of_gaussian ?_ ?_)
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ => ?_
    have e : ∀ {q : PTwo V} {W : V → ℝ}, Continuous W → 0 < ∫ x, Real.exp (-W x) → (q.meas = volume.withDensity fun x => ENNReal.ofReal ((∫ x, Real.exp (-W x))⁻¹ * Real.exp (-W x))) →
        ∫ x, φ x ∂((q : ProbabilityMeasure V) : Measure V) = (∫ x, Real.exp (-W x))⁻¹ * ∫ x, Real.exp (-W x) * φ x := fun {q W} hW hW0 hq => by
      change ∫ x, φ x ∂q.meas = _
      rw [hq, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [ENNReal.toReal_ofReal (mul_pos (inv_pos.2 hW0) (Real.exp_pos (-W x))).le, smul_eq_mul]; ring
    rw [e cU hZ0 hpd]
    simp_rw [fun j => e (cj j) (hZj j).1 (hZj j).2]
    have h5 : Tendsto (fun j => ∫ x, Real.exp (-Uj j x) * φ x) atTop (𝓝 (∫ x, Real.exp (-U x) * φ x)) := ?_
    · exact ((hZ.inv₀ hZ0.ne').mul h5).comp (tendsto_add_atTop_nat j₀)
    refine tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp K * Real.exp (-(m / 4) * ‖x‖ ^ 2) * ‖φ‖) (.of_forall fun j => ?_) ?_
      (((hdom (by positivity)).const_mul _).mul_const _) (ae_of_all _ fun x => ?_)
    · have := cj j; fun_prop
    · filter_upwards [hgrow] with j hj
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (hj x) (φ.norm_coe_le_norm x) (norm_nonneg _) (by positivity)
    · exact ((Real.continuous_exp.tendsto _).comp (hpt x).neg).mul_const _
  · set B := ∫ x : V, Real.exp (-(m / 8) * ‖x‖ ^ 2) with hB
    refine ⟨m / 8, by positivity, ((Z / 2)⁻¹ * Real.exp K * B).toNNReal, fun j => ?_⟩
    obtain ⟨h2, h3⟩ := hj₀ (j + j₀) (Nat.le_add_left _ _)
    have c1 := cj (j + j₀)
    have hB0 : 0 ≤ B := integral_nonneg fun x => (Real.exp_pos _).le
    have hZ2 := (hZj (j + j₀)).1
    rw [(hZj (j + j₀)).2, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have h4 : ∀ x : V, (((fun x => ENNReal.ofReal ((∫ x, Real.exp (-Uj (j + j₀) x))⁻¹ * Real.exp (-Uj (j + j₀) x))) * fun y => ENNReal.ofReal (Real.exp (m / 8 * ‖y‖ ^ 2)) : V → ℝ≥0∞)) x ≤
        ENNReal.ofReal ((Z / 2)⁻¹ * Real.exp K * Real.exp (-(m / 8) * ‖x‖ ^ 2)) := fun x => by
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : Real.exp (-(m / 4) * ‖x‖ ^ 2) * Real.exp (m / 8 * ‖x‖ ^ 2) = Real.exp (-(m / 8) * ‖x‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ (Z / 2)⁻¹ * (Real.exp K * Real.exp (-(m / 4) * ‖x‖ ^ 2)) * Real.exp (m / 8 * ‖x‖ ^ 2) := by
            gcongr
            exact h2 x
        _ = (Z / 2)⁻¹ * Real.exp K * (Real.exp (-(m / 4) * ‖x‖ ^ 2) * Real.exp (m / 8 * ‖x‖ ^ 2)) := by ring
        _ = _ := by rw [h5]
    refine (lintegral_mono h4).trans (le_of_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hdom (by positivity)).const_mul _) (ae_of_all _ fun x => by positivity), integral_const_mul]
    rfl

end SGF.Dense
