module
public import SinkhornGradientFlow.Violation.EmpOuter
import SinkhornGradientFlow.RankEstimate.RowTilt
import SinkhornGradientFlow.Flow.RowCov

/-! # The cross mean near the largest target observation

Manuscript, Appendix B, lines 12393–12435: (sc:crossfar). The convexity of the logarithm of the Laplace transform is used through the relative entropy of two rows. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the row at a larger position has a mean at least `a - log(1/u)/(y-x)` if the row at `x` gives `[a,∞)` the mass `u`, l. 12425–12432 -/
theorem tilt_lower {q ν : PTwo ℝ} {f g : ℝ → ℝ} (hd : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas) {x y a u : ℝ} (hxy : x < y) (hu : 0 < u)
    (h : u ≤ (rowLaw unitCoeff ν g x).real (Ici a)) : a - Real.log (1 / u) / (y - x) ≤ condMean unitCoeff q ν y := by
  have hG : HasGaussianMoment ν.meas ∨ ν = q := .inl hν
  have s0 : 0 < y - x := sub_pos.2 hxy
  have p1 := hd.isProbabilityMeasure_rowLaw hG x
  have p2 := hd.isProbabilityMeasure_rowLaw hG y
  obtain ⟨Z, Z0, e, -⟩ := hd.row_tilt hG hxy
  set lx := rowLaw unitCoeff ν g x with hlx
  set ly := rowLaw unitCoeff ν g y with hly
  obtain ⟨M, -, -, hi⟩ := hd.exists_moments hG
  have i1 : Integrable (fun w : ℝ => w) ly := by simpa using (hi 1 y).1
  have mρ : Measurable fun w : ℝ => ENNReal.ofReal (Real.exp ((y - x) * w) / Z) := by fun_prop
  -- the total mass
  have m1 : ∫⁻ w, ENNReal.ofReal (Real.exp ((y - x) * w) / Z) ∂lx = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← e]; exact measure_univ
  have iE : Integrable (fun w => Real.exp ((y - x) * w) / Z) lx :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun w => by positivity)).1 (by rw [m1]; exact ENNReal.one_ne_top)
  have eE : ∫ w, Real.exp ((y - x) * w) / Z ∂lx = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => by positivity) (by fun_prop), m1, ENNReal.toReal_one]
  -- the lower bound of `Z`
  have hZ : u * Real.exp ((y - x) * a) ≤ Z := by
    have k1 : ∫ w in Ici a, Real.exp ((y - x) * a) / Z ∂lx ≤ ∫ w in Ici a, Real.exp ((y - x) * w) / Z ∂lx :=
      setIntegral_mono_on (integrable_const _).integrableOn iE.integrableOn measurableSet_Ici fun w (hw : a ≤ w) => by gcongr
    have k2 : ∫ w in Ici a, Real.exp ((y - x) * w) / Z ∂lx ≤ 1 := by
      rw [← eE]; exact setIntegral_le_integral iE (ae_of_all _ fun w => by positivity)
    rw [setIntegral_const, smul_eq_mul] at k1
    have k3 : u * (Real.exp ((y - x) * a) / Z) ≤ 1 := (mul_le_mul_of_nonneg_right h (by positivity)).trans (k1.trans k2)
    rwa [mul_div_assoc', div_le_one Z0] at k3
  -- the inverse density
  have e' : lx = ly.withDensity fun w => ENNReal.ofReal (Real.exp (-((y - x) * w)) * Z) := by
    rw [e, ← withDensity_mul _ mρ (by fun_prop)]
    have : ((fun w : ℝ => ENNReal.ofReal (Real.exp ((y - x) * w) / Z)) * fun w => ENNReal.ofReal (Real.exp (-((y - x) * w)) * Z)) = 1 := by
      funext w
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), Pi.one_apply, ENNReal.ofReal_eq_one]
      have : Real.exp ((y - x) * w) / Z * (Real.exp (-((y - x) * w)) * Z) = Real.exp ((y - x) * w) * Real.exp (-((y - x) * w)) := by field_simp
      rw [this, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [this, withDensity_one]
  have m2 : ∫⁻ w, ENNReal.ofReal (Real.exp (-((y - x) * w)) * Z) ∂ly = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← e']; exact measure_univ
  have iF : Integrable (fun w => Real.exp (-((y - x) * w)) * Z) ly :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun w => by positivity)).1 (by rw [m2]; exact ENNReal.one_ne_top)
  have eF : ∫ w, Real.exp (-((y - x) * w)) * Z ∂ly = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => by positivity) (by fun_prop), m2, ENNReal.toReal_one]
  -- Jensen
  have key : Real.log Z ≤ (y - x) * condMean unitCoeff q ν y := by
    have k1 : ∫ w, (Real.log Z - (y - x) * w + 1) ∂ly ≤ ∫ w, Real.exp (-((y - x) * w)) * Z ∂ly := by
      refine integral_mono (((integrable_const _).sub (i1.const_mul _)).add (integrable_const _)) iF fun w => ?_
      have := Real.add_one_le_exp (Real.log Z - (y - x) * w)
      rw [sub_eq_neg_add, Real.exp_add, Real.exp_log Z0, ← sub_eq_neg_add] at this
      exact this
    have k0 : ∫ w, (Real.log Z - (y - x) * w + 1) ∂ly = Real.log Z - (y - x) * (∫ w, w ∂ly) + 1 := by
      rw [integral_add (f := fun w => Real.log Z - (y - x) * w) ((integrable_const _).sub (i1.const_mul _)) (integrable_const _), integral_sub (integrable_const _) (i1.const_mul _), integral_const_mul]
      simp
    rw [eF, k0, ← hd.condMean_eq] at k1
    linarith
  have k2 : Real.log u + (y - x) * a ≤ Real.log Z := by
    have := Real.log_le_log (by positivity) hZ
    rwa [Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have k3 : Real.log (1 / u) = -Real.log u := by rw [one_div, Real.log_inv]
  have k4 : (y - x) * (a - Real.log (1 / u) / (y - x)) = (y - x) * a + Real.log u := by rw [k3]; field_simp; ring
  exact le_of_mul_le_mul_left (by rw [k4]; linarith) s0

/-- some row at a position `x ≤ m` gives a set at least the mass that the positions beyond `m` leave, l. 12423 and 12514–12518 -/
theorem exists_row {q ν : PTwo ℝ} {f g : ℝ → ℝ} (hd : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas) {A : Set ℝ} (hA : MeasurableSet A) {m v w : ℝ}
    (h1 : v ≤ ν.meas.real A) (h2 : q.meas.real (Ioi m) < w) (hvw : w ≤ v) : ∃ x ≤ m, v - w ≤ (rowLaw unitCoeff ν g x).real A := by
  by_contra! hcon
  have hG : HasGaussianMoment ν.meas ∨ ν = q := .inl hν
  have hp (x : ℝ) : IsProbabilityMeasure (rowLaw unitCoeff ν g x) := hd.isProbabilityMeasure_rowLaw hG x
  have ml : Measurable fun x => rowLaw unitCoeff ν g x A := (Measure.measurable_coe hA).comp (measurable_rowLaw _ _ hd.measurable_right)
  have k := hd.lintegral_lintegral_rowLaw (F := A.indicator 1) (measurable_one.indicator hA)
  simp only [lintegral_indicator_one hA] at k
  have b1 : ∫⁻ x in Iic m, rowLaw unitCoeff ν g x A ∂q.meas ≤ ENNReal.ofReal (v - w) := by
    calc _ ≤ ∫⁻ _ in Iic m, ENNReal.ofReal (v - w) ∂q.meas := setLIntegral_mono' measurableSet_Iic fun x hx =>
          (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (sub_nonneg.2 hvw)).2 (hcon x hx).le
      _ ≤ _ := by rw [setLIntegral_const]; exact mul_le_of_le_one_right' prob_le_one
  have b2 : ∫⁻ x in Ioi m, rowLaw unitCoeff ν g x A ∂q.meas ≤ q.meas (Ioi m) := by
    calc _ ≤ ∫⁻ _ in Ioi m, 1 ∂q.meas := lintegral_mono fun x => prob_le_one
      _ = _ := setLIntegral_one _
  have b3 : q.meas (Ioi m) < ENNReal.ofReal w := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 h2
  have w0 : 0 ≤ w := measureReal_nonneg.trans h2.le
  have : ν.meas A < ENNReal.ofReal v := by
    rw [← k, ← lintegral_add_compl _ (measurableSet_Iic (a := m)), compl_Iic]
    calc _ ≤ ENNReal.ofReal (v - w) + q.meas (Ioi m) := add_le_add b1 b2
      _ < ENNReal.ofReal (v - w) + ENNReal.ofReal w := ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top le_rfl b3
      _ = _ := by rw [← ENNReal.ofReal_add (sub_nonneg.2 hvw) w0, sub_add_cancel]
  exact absurd h1 (not_le.2 ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 this))

/-- **l. 12393–12435, (sc:crossfar)**, with the first claim of its proof, l. 12400 -/
theorem cross_far {c C z₀ ξ₀ : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ (P q₀ ν : PTwo ℝ) (M : ℕ) (b : ℝ),
    TailEvent c C z₀ ξ₀ τ P q₀ ν M b → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ j : ℕ, firstTime τ ≤ j →
      (orbit ν q₀ h j).meas.real (Ioi (2 * b)) < 1 / (2 * M) ∧
      ∀ y : ℝ, 4 * b ≤ y → b - b ^ 2 / (32 * y) ≤ condMean unitCoeff (orbit ν q₀ h j) ν y := by
  obtain ⟨Cs, C', Cs0, C'0, t₁, t10, H⟩ := emp_outer (C := C) hc
  -- the size of `b`
  have big : ∀ᶠ b : ℝ in atTop, 4 ≤ b ∧ Real.log (2 * C') + Real.log 2 < b ^ 2 / 4 ∧ 64 * Real.log 2 ≤ b ^ 2 / 2 := by
    have t : Tendsto (fun b : ℝ => b ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    refine (eventually_ge_atTop 4).and (((t.atTop_div_const (by norm_num : (0 : ℝ) < 4)).eventually_gt_atTop _).and ((t.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop _))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 big
  have B0 : 0 < max b₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨min t₁ (min (max b₀ 1)⁻¹ (1 / (128 * (C + 1)))), by positivity, fun τ τ0 hτ P q₀ ν M b T h hh j hj => ?_⟩
  simp only [le_min_iff] at hτ
  obtain ⟨u1, u2, u3⟩ := hτ
  have τ1 : τ ≤ 1 := u2.trans (inv_le_one_of_one_le₀ (le_max_right _ _))
  have hb : 1 / τ ≤ b := by
    refine le_trans ?_ T.size.1
    exact one_div_le_one_div_of_le (by positivity) (pow_le_of_le_one τ0.le τ1 (by norm_num))
  obtain ⟨b4, b5, b6⟩ := hb₀ b (((le_max_left _ _).trans (by rw [one_div]; exact (le_inv_comm₀ τ0 B0).1 u2)).trans hb)
  have b0 : 0 < b := by linarith
  have hν : HasGaussianMoment ν.meas := hasGaussianMoment_of_le (by positivity) T.target
  have M0 : (0 : ℝ) < M := by exact_mod_cast T.top.1
  have hM : Real.log M ≤ b ^ 2 / 128 := by
    refine T.size.2.trans ?_
    have k1 : C * τ ≤ 1 / 128 := by
      rw [le_div_iff₀ (by positivity)] at u3
      nlinarith
    calc C * (τ * b) ^ 2 = C * τ * τ * b ^ 2 := by ring
      _ ≤ 1 / 128 * 1 * b ^ 2 := by gcongr
      _ = _ := by ring
  obtain ⟨e1, e2⟩ := H τ τ0 u1 q₀ ν b T.source hν b0.le T.top.2.1 h hh j hj
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - Cs / τ * (1 - h) ^ j := ⟨_, rfl⟩
  have r0 : 31 / 32 ≤ r := by rw [hr]; linarith [hh.1]
  have first : (orbit ν q₀ h j).meas.real (Ioi (2 * b)) < 1 / (2 * M) := by
    have k1 := (e2 b b4).1
    rw [← hr] at k1
    calc _ ≤ (orbit ν q₀ h j).meas.real (Ici (b + b)) := measureReal_mono (by rw [two_mul]; exact Ioi_subset_Ici_self)
      _ ≤ C' * Real.exp (-(r ^ 2 * b ^ 2)) := k1
      _ ≤ C' * Real.exp (-(b ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) C'0.le
          have : 1 / 2 ≤ r ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg b)]
      _ < 1 / (2 * M) := by
          rw [lt_div_iff₀ (by positivity)]
          calc C' * Real.exp (-(b ^ 2 / 2)) * (2 * M) = Real.exp (Real.log (2 * C') + Real.log M - b ^ 2 / 2) := by
                rw [Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log M0, Real.exp_neg]; field_simp
            _ < 1 := Real.exp_lt_one_iff.2 (by have := Real.log_pos one_lt_two; nlinarith [sq_nonneg b])
  refine ⟨first, fun y hy => ?_⟩
  obtain ⟨f, g, hd⟩ := exists_isDualPair unitCoeff (orbit ν q₀ h j) ν
  obtain ⟨x, hx, k⟩ := exists_row hd hν (measurableSet_singleton b) T.top.2.2 first (by gcongr; linarith)
  have k0 : 1 / (M : ℝ) - 1 / (2 * M) = 1 / (2 * M) := by field_simp; norm_num
  rw [k0] at k
  have hp := hd.isProbabilityMeasure_rowLaw (.inl hν) x
  have y0 : 0 < y := by linarith
  have k1 := tilt_lower hd hν (x := x) (y := y) (a := b) (by linarith) (by positivity) (k.trans (measureReal_mono (singleton_subset_iff.2 self_mem_Ici)))
  refine le_trans (sub_le_sub_left ?_ b) k1
  rw [one_div_one_div, Real.log_mul two_ne_zero M0.ne']
  have k2 : 0 ≤ Real.log 2 + Real.log M := add_nonneg (Real.log_nonneg one_le_two) (Real.log_natCast_nonneg M)
  calc (Real.log 2 + Real.log M) / (y - x) ≤ (Real.log 2 + Real.log M) / (y / 2) := by gcongr; linarith
    _ = 64 * (Real.log 2 + Real.log M) / (32 * y) := by field_simp; norm_num
    _ ≤ b ^ 2 / (32 * y) := by gcongr; linarith

end RankData
end SGF
