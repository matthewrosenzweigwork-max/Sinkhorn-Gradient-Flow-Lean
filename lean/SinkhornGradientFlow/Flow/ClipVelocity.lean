module
public import SinkhornGradientFlow.Independent.EndSetup
import SinkhornGradientFlow.Independent.TransferRows
import SinkhornGradientFlow.Flow.EndClip
import SinkhornGradientFlow.Flow.IsometryFlow

/-! # The velocity of the clipped Gaussian coordinate, l. 18381–18385

The rows of Lemma C.1 are carried from `ℝ^d` to every finite-dimensional space by an isometry. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

section transfer
variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the change of the velocity in Lemma C.1 on every finite-dimensional space, with the bound for the derivative -/
theorem exists_transfer_rows (C₀ : ℝ) {a : ℝ} (ha : 0 < a) (C₁ : ℝ) : ∃ C : ℝ, ∀ (t L : ℝ) (ε : Coeff),
    0 < t → t ≤ 1 → √t * L ≤ 1 → ε.1 = t⁻¹ → ∀ p' pₛ : PTwo V, GaussianMomentLE a C₁ p'.meas → GaussianMomentLE a C₁ pₛ.meas →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X A : Lp V 2 P),
      ‖X‖ + ‖A‖ ≤ C₀ * t ^ (-(1 / 2) : ℝ) → ∀ x : V, ‖x‖ ≤ 2 * L →
        ‖velocity ε (lawOf X) p' x - velocity ε (lawOf A) pₛ x‖ ≤ C * t ^ (-(1 / 4) : ℝ) * √(‖X - A‖ + dist p' pₛ) ∧
        DifferentiableAt ℝ (velocity ε (lawOf X) p') x ∧ ‖fderiv ℝ (velocity ε (lawOf X) p') x‖ ≤ C := by
  obtain ⟨C, H⟩ := transfer_rows (Module.finrank ℝ V) C₀ a C₁ ha
  refine ⟨C, fun t L ε h0 h1 h2 hε p' ps hp' hps Ω _ P _ X A hXA x hx => ?_⟩
  set T₀ : V ≃ₗᵢ[ℝ] E (Module.finrank ℝ V) := (stdOrthonormalBasis ℝ V).repr
  set T : V ≃ᵃⁱ[ℝ] E (Module.finrank ℝ V) := T₀.toAffineIsometryEquiv
  have hT : ∀ y, T y = T₀ y := fun _ => rfl
  have hTl : ∀ y, T.linearIsometryEquiv y = T₀ y := fun _ => rfl
  have hG : ∀ {p : PTwo V}, GaussianMomentLE a C₁ p.meas → GaussianMomentLE a C₁ (PTwo.mapIso T p).meas := fun {p} hp => by
    have : ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂(p.meas.map T) = ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p.meas := by
      rw [lintegral_map (by fun_prop) T.continuous.measurable]
      simp only [hT, LinearIsometryEquiv.norm_map]
    rw [GaussianMomentLE, PTwo.mapIso_meas, this]
    exact hp
  have hGm : ∀ {p : PTwo V}, GaussianMomentLE a C₁ p.meas → HasGaussianMoment p.meas := fun hp =>
    ⟨a, ha, (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp)⟩
  have hsub : ∀ Y Z : Lp V 2 P, ‖isoLp T P Y - isoLp T P Z‖ = ‖Y - Z‖ := fun Y Z => by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (isoLp T P Y) (isoLp T P Z), Lp.coeFn_sub Y Z, coeFn_isoLp (T := T) (P := P) Y, coeFn_isoLp (T := T) (P := P) Z] with w e1 e2 e3 e4
    rw [e1, e2, Pi.sub_apply, Pi.sub_apply, e3, e4, hT, hT, ← map_sub, LinearIsometryEquiv.norm_map]
  have hnorm : ∀ Y : Lp V 2 P, ‖isoLp T P Y‖ = ‖Y‖ := fun Y => by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [coeFn_isoLp (T := T) (P := P) Y] with w e3
    rw [e3, hT, LinearIsometryEquiv.norm_map]
  have hv : ∀ (Y : Lp V 2 P) {p : PTwo V}, GaussianMomentLE a C₁ p.meas → ∀ y, velocity ε (lawOf (isoLp T P Y)) (PTwo.mapIso T p) (T₀ y) = T₀ (velocity ε (lawOf Y) p y) :=
    fun Y p hp y => by rw [lawOf_isoLp]; exact velocity_mapIso T ε (lawOf Y) (hGm hp) y
  obtain ⟨H1, -, -, H2, -, H3, -⟩ := H t L ε h0 h1 h2 hε (PTwo.mapIso T p') (PTwo.mapIso T ps) (hG hp') (hG hps) Ω P (isoLp T P X) (isoLp T P A)
    (by rw [hnorm, hnorm]; exact hXA) (T₀ x) (by rw [LinearIsometryEquiv.norm_map]; exact hx)
  rw [hv X hp', hv A hps, ← map_sub, LinearIsometryEquiv.norm_map, hsub, dist_mapIso] at H1
  have e : velocity ε (lawOf X) p' = fun y => T₀.symm (velocity ε (lawOf (isoLp T P X)) (PTwo.mapIso T p') (T₀ y)) := funext fun y => by
    rw [hv X hp', LinearIsometryEquiv.symm_apply_apply]
  have d1 := (T₀.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt (x := x)
  have d2 := (T₀.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt (x := velocity ε (lawOf (isoLp T P X)) (PTwo.mapIso T p') (T₀ x))
  have hd := d2.comp x (H2.hasFDerivAt.comp x d1)
  obtain ⟨M, hM, hMa⟩ : ∃ M : V →L[ℝ] V, HasFDerivAt (velocity ε (lawOf X) p') M x ∧
      ∀ y, M y = T₀.symm (fderiv ℝ (velocity ε (lawOf (isoLp T P X)) (PTwo.mapIso T p')) (T₀ x) (T₀ y)) :=
    ⟨_, (congrArg (fun F => HasFDerivAt F _ x) e).mpr hd, fun _ => rfl⟩
  refine ⟨H1, hM.differentiableAt, ?_⟩
  rw [hM.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans H3) fun y => ?_
  rw [hMa]
  rw [LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  gcongr

end transfer

theorem tendsto_mul_log_one_div : Tendsto (fun t : ℝ => t * Real.log (1 / t)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).neg
  rw [neg_zero] at h
  refine h.congr fun t => ?_
  rw [one_div, Real.log_inv, Real.rpow_one]; ring

theorem eventually_sqrt_mul_cutL_le (Λ : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), √t * cutL Λ t ≤ 1 := by
  have h1 : Tendsto (fun t : ℝ => Λ * √(t * Real.log (1 / t))) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_mul_log_one_div.sqrt).const_mul Λ
    rwa [Real.sqrt_zero, mul_zero] at this
  filter_upwards [h1.eventually (Iic_mem_nhds one_pos), self_mem_nhdsWithin] with t ht h0
  have h0 : 0 < t := h0
  have e : √t * cutL Λ t = Λ * √(t * Real.log (1 / t)) := by rw [cutL, Real.sqrt_mul h0.le]; ring
  rw [e]; exact ht

/-- **l. 18381–18385**: the last velocity vanishes at the law `N(0,B²)`, and clipping changes the scaled last velocity
by at most `t^20000` on `[-L,L]` -/
theorem clip_velocity_le {B Λ : ℝ} (hB : 0 < B) (hB2 : B ^ 2 < 1.05) (hΛ : 1000 ≤ Λ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ q g : PTwo ℝ, g.meas = lineGaussian B →
      q.meas = (lineGaussian B).map (clip (cutL Λ t)) →
      (∀ x, velocity ε g g x = 0) ∧ ∀ x ∈ Icc (-cutL Λ t) (cutL Λ t), ε.1 * |velocity ε q g x| ≤ t ^ 20000 := by
  have : IsGaussian (lineGaussian B) := isGaussian_gaussianReal 0 _
  obtain ⟨a, ha, hi⟩ := IsGaussian.exists_integrable_exp_sq (lineGaussian B)
  have hid : MemLp (fun x : ℝ => x) 2 (lineGaussian B) := IsGaussian.memLp_two_id
  set A : Lp ℝ 2 (lineGaussian B) := hid.toLp _
  obtain ⟨C, H⟩ := exists_transfer_rows ℝ (2 * ‖A‖) ha (∫ x, Real.exp (a * ‖x‖ ^ 2) ∂lineGaussian B)
  have hmom : GaussianMomentLE a (∫ x, Real.exp (a * ‖x‖ ^ 2) ∂lineGaussian B) (lineGaussian B) := by
    rw [GaussianMomentLE, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  filter_upwards [clip_norm_le hB hB2 hΛ, eventually_const_mul_pow_le |C| (show 20000 < 24998 by norm_num), eventually_sqrt_mul_cutL_le Λ, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds one_pos)] with t h1 h2 h3 h0 ht1 ε hε q g hg hq
  have h0 : 0 < t := h0
  have ht1 : t ≤ 1 := ht1
  have hL : 0 ≤ cutL Λ t := cutL_nonneg (by linarith)
  refine ⟨fun x => sub_self _, fun x hx => ?_⟩
  have hcm : Measurable (clip (cutL Λ t)) := by unfold clip; fun_prop
  have habs : ∀ y, |clip (cutL Λ t) y| ≤ |y| := fun y => by
    rcases le_or_gt |y| (cutL Λ t) with h | h
    · rw [clip_eq_self h]
    · exact (abs_clip_le hL y).trans h.le
  have hcl : MemLp (clip (cutL Λ t)) 2 (lineGaussian B) := hid.mono hcm.aestronglyMeasurable (ae_of_all _ habs)
  set X : Lp ℝ 2 (lineGaussian B) := hcl.toLp _
  have eA : lawOf A = g := PTwo.ext_meas (by rw [lawOf_meas, Measure.map_congr hid.coeFn_toLp, Measure.map_id', hg])
  have eX : lawOf X = q := PTwo.ext_meas (by rw [lawOf_meas, Measure.map_congr hcl.coeFn_toLp, hq])
  have nX : ‖X‖ ≤ ‖A‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hcl.coeFn_toLp, hid.coeFn_toLp] with y e1 e2
    rw [e1, e2]; exact habs y
  have nXA : ‖X - A‖ ≤ t ^ 50000 := by
    rw [norm_sub_rev, Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_of_eq_of_le (eLpNorm_congr_ae ?_) h1)
    filter_upwards [Lp.coeFn_sub A X, hcl.coeFn_toLp, hid.coeFn_toLp] with y e0 e1 e2
    rw [e0, Pi.sub_apply, e1, e2]
  have ht2 : 1 ≤ t ^ (-(1 / 2) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 ht1 (by norm_num)
  obtain ⟨h4, -⟩ := H t (cutL Λ t) ε h0 ht1 h3 hε g g (by rw [hg]; exact hmom) (by rw [hg]; exact hmom) ℝ (lineGaussian B) X A
    (by nlinarith [norm_nonneg A]) x (by rw [Real.norm_eq_abs]; linarith [abs_le.2 hx])
  rw [eA, eX, show velocity ε g g x = 0 from sub_self _, sub_zero, dist_self, add_zero, Real.norm_eq_abs] at h4
  have h5 : √‖X - A‖ ≤ t ^ 25000 := Real.sqrt_le_left (by positivity) |>.2 (nXA.trans_eq (by rw [← pow_mul]))
  have h6 : t ^ (-(1 / 4) : ℝ) ≤ t⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge h0 ht1 (by norm_num)
  calc ε.1 * |velocity ε q g x| ≤ t⁻¹ * (|C| * t⁻¹ * t ^ 25000) := by
        rw [hε]
        refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity)
        gcongr
        exact le_abs_self C
    _ = |C| * t ^ 24998 := by
        rw [show (25000 : ℕ) = 24998 + 1 + 1 from rfl, pow_succ, pow_succ]; field_simp
    _ ≤ _ := h2

end SGF.EndText
