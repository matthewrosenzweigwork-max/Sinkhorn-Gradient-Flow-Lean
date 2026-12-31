module
public import SinkhornGradientFlow.Flow.StartDefs
import SinkhornGradientFlow.Flow.StartDilate
import SinkhornGradientFlow.Flow.StartTests
import SinkhornGradientFlow.Flow.AnisoClose
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Independent.Dilation

/-! # Corollary 7.2 with the ratio of the variances, and Theorem 2.11 and Corollary 7.2 as stated in the manuscript

Manuscript, l. 8802–8833: the initial law of Theorem 2.11 is moved inside the open set to a Gaussian with one larger variance, and the data
are dilated by `a = √(ε/ε')`. The statement of Theorem 2.11 with the covariance (l. 8778–8799) is a hypothesis here. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.StartText

theorem exists_stdGaussian_PTwo (d : ℕ) : ∃ g : PTwo (E d), g.meas = stdGaussian (E d) := by
  have hid : MemLp (fun x : E d => x) 2 (stdGaussian (E d)) := IsGaussian.memLp_two_id
  exact ⟨lawOf (hid.toLp _), by rw [lawOf_meas, Measure.map_congr hid.coeFn_toLp, Measure.map_id']⟩

/-- the Gaussian with one larger variance in a neighbourhood of the standard one, and its dilation -/
theorem exists_aniso {d : ℕ} (hd : 2 ≤ d) {γ : PTwo (E d)} (hγ : γ.meas = stdGaussian (E d)) {𝒱 : Set (PTwo (E d))} (h1 : IsOpen 𝒱) (h2 : γ ∈ 𝒱)
    {a : ℝ} (ha : 0 < a) : ∃ (S : Matrix (Fin d) (Fin d) ℝ) (γ' γ'' : PTwo (E d)), γ' ∈ 𝒱 ∧ S.PosDef ∧ (∀ c : ℝ, S ≠ c • 1) ∧
      γ''.meas = multivariateGaussian 0 S ∧ (γ''.meas = γ'.meas.map fun x => a • x) ∧ ∀ u, covarianceBilin γ''.meas u u ≤ 2 * a ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 h1 γ h2
  set i₀ : Fin d := ⟨0, by omega⟩
  set j₀ : Fin d := ⟨1, by omega⟩
  have hij : j₀ ≠ i₀ := by simp [i₀, j₀]
  set η := min 1 (e / 2)
  have hη : 0 < η := by positivity
  set c : Fin d → ℝ := fun i => if i = i₀ then √(1 + η) else 1 with hc
  have hc2 : ∀ i, c i ^ 2 = if i = i₀ then 1 + η else 1 := fun i => by
    simp only [hc]; split_ifs
    · exact Real.sq_sqrt (by linarith)
    · simp
  have hcpos : ∀ i, 0 < c i := fun i => by simp only [hc]; split_ifs <;> positivity
  have hm : Measurable fun x : E d => (WithLp.toLp 2 fun i => c i * x i : E d) := by fun_prop
  have hid : MemLp (fun x : E d => x) 2 (multivariateGaussian 0 (Matrix.diagonal fun i => c i ^ 2)) := IsGaussian.memLp_two_id
  obtain ⟨γ', hγ'⟩ : ∃ g : PTwo (E d), g.meas = multivariateGaussian 0 (Matrix.diagonal fun i => c i ^ 2) :=
    ⟨lawOf (hid.toLp _), by rw [lawOf_meas, Measure.map_congr hid.coeFn_toLp, Measure.map_id']⟩
  obtain ⟨γ'', hγ''⟩ := Dil.exists_scaled a γ'
  have e1 : γ''.meas = multivariateGaussian 0 (Matrix.diagonal fun i => (a * c i) ^ 2) := by
    rw [hγ'', hγ', ← map_scale_stdGaussian, ← map_scale_stdGaussian, Measure.map_map (by fun_prop) hm]
    congr 1; funext x; ext i
    simp [mul_assoc]
  have hS : (Matrix.diagonal fun i => (a * c i) ^ 2).PosDef := Matrix.PosDef.diagonal fun i => pow_pos (mul_pos ha (hcpos i)) 2
  refine ⟨_, γ', γ'', hb ?_, hS, fun k hk => ?_, e1, hγ'', fun u => ?_⟩
  · have h3 : γ'.meas = multivariateGaussian 0 (Matrix.diagonal fun i => if i = i₀ then 1 + η else 1) := by rw [hγ']; simp only [hc2]
    refine Metric.mem_ball.2 ((aniso_close hη.le i₀ hγ h3).trans_lt ?_)
    have h4 : √(1 + η) ≤ 1 + η := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h5 : η ≤ e / 2 := min_le_right _ _
    linarith
  · have h3 := congrFun (congrFun hk i₀) i₀
    have h4 := congrFun (congrFun hk j₀) j₀
    rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, mul_pow, hc2, ite_eq_left rfl] at h3
    rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, mul_pow, hc2, ite_eq_right hij] at h4
    nlinarith [show 0 < a ^ 2 * η by positivity]
  · rw [e1, covarianceBilin_multivariateGaussian hS.posSemidef, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : c i ^ 2 ≤ 2 := by
      rw [hc2]; split_ifs
      · linarith [min_le_left 1 (e / 2)]
      · norm_num
    calc u i * ((a * c i) ^ 2 * u i) = c i ^ 2 * (a ^ 2 * u i ^ 2) := by ring
      _ ≤ 2 * (a ^ 2 * u i ^ 2) := by gcongr
      _ = _ := by ring

/-- **l. 8802–8807 and 8825–8833** from l. 8778–8799 -/
theorem aniso_ratio_of (H : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ es ε₀ : ℝ, 0 < es ∧ ∀ ε : Coeff, ε₀ ≤ ε.1 →
    ∀ γ : PTwo (E d), γ.meas = stdGaussian (E d) → ∃ p : PTwo (E d), FailsAt ε δ (4 / 5) γ p ∧
      ∀ v : E d, ε.1 / (2 * es) * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
        covarianceBilin p.meas v v ≤ 2 * ε.1 / es * ‖v‖ ^ 2) :
    ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ es ε₀ : ℝ, 0 < es ∧ ∀ ε ε' : Coeff, ε₀ ≤ ε'.1 →
    ∃ (S : Matrix (Fin d) (Fin d) ℝ) (γ p : PTwo (E d)), S.PosDef ∧ (∀ c : ℝ, S ≠ c • 1) ∧
      γ.meas = multivariateGaussian 0 S ∧ FailsAt ε δ (4 / 5 * min 1 √(ε.1 / ε'.1)) γ p ∧
      ∀ u v : E d, covarianceBilin γ.meas u u * ‖v‖ ^ 2 ≤ 4 * es / ε'.1 * covarianceBilin p.meas v v * ‖u‖ ^ 2 := by
  filter_upwards [H, eventually_ge_atTop 2] with d Hd hd δ hδ
  obtain ⟨es, ε₀, hes, H⟩ := Hd δ hδ
  refine ⟨es, ε₀, hes, fun ε ε' hε => ?_⟩
  have h0 := ε.2
  have h0' := ε'.2
  obtain ⟨g, hg⟩ := exists_stdGaussian_PTwo d
  obtain ⟨p, ⟨U, φ, h₀, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, 𝒱, 𝒰, o1, o2, o3, o4, o5⟩, hcov⟩ := H ε' hε g hg
  set a : ℝ := √(ε.1 / ε'.1)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = ε.1 / ε'.1 := Real.sq_sqrt (by positivity)
  obtain ⟨S, γ', γ'', b1, b2, b3, b4, b5, b6⟩ := exists_aniso hd hg o1 o2 ha
  obtain ⟨p', hp'⟩ := Dil.exists_scaled a p
  obtain ⟨t1, t2⟩ := aniso_test a4 ha
  have hN : NearFail ε' (4 / 5) h₀ m ((1 + δ) * m) φ γ' p := ⟨𝒱, 𝒰, o1, b1, o3, o4, o5⟩
  refine ⟨S, γ'', p', b2, b3, b4, failsAt_dilate a2 a8 a9 a1 a3 a7 a5 a6 hN ha ?_ b5 hp' t1 fun q r q' r' hq hr hk => ?_, fun u v => ?_⟩
  · rw [ha2]; field_simp
  · rw [t2 q r q' r' hq hr, mul_comm]
    have : 0 < min 1 a := by positivity
    gcongr
  · have c1 : covarianceBilin p'.meas v v = a ^ 2 * covarianceBilin p.meas v v := by
      have := ((dilated_laws (d := d) (inv_pos.2 ha)).2 p p' (by rw [inv_inv]; exact hp')).2 v v
      rwa [inv_pow, inv_inv] at this
    have c2 := (hcov v).1
    calc _ ≤ 2 * a ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by gcongr; exact b6 u
      _ = 4 * es / ε'.1 * (a ^ 2 * (ε'.1 / (2 * es) * ‖v‖ ^ 2)) * ‖u‖ ^ 2 := by field_simp; ring
      _ ≤ _ := by rw [c1]; gcongr

/-- Theorem 2.11 from l. 8778–8799 -/
theorem gaussian_start_failure_of (H : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ es ε₀ : ℝ, 0 < es ∧ ∀ ε : Coeff, ε₀ ≤ ε.1 →
    ∀ γ : PTwo (E d), γ.meas = stdGaussian (E d) → ∃ p : PTwo (E d), FailsAt ε δ (4 / 5) γ p ∧
      ∀ v : E d, ε.1 / (2 * es) * ‖v‖ ^ 2 ≤ covarianceBilin p.meas v v ∧
        covarianceBilin p.meas v v ≤ 2 * ε.1 / es * ‖v‖ ^ 2) :
    ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ ε₀ : ℝ, ∀ ε : Coeff, ε₀ ≤ ε.1 →
    ∃ (p : PTwo (E d)) (U φ : E d → ℝ) (h₀ m : ℝ), HasPotential p U ∧ AnalyticOnNhd ℝ U univ ∧
      ∫ x, x ∂p.meas = 0 ∧ IsTest φ ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < m ∧ HessianGE m U ∧
      HessianLE ((1 + δ) * m) U ∧ ∀ γ : PTwo (E d), γ.meas = stdGaussian (E d) →
      ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
        ∀ q₀ ∈ 𝒱, ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m ((1 + δ) * m),
          (∀ q, IsFlow (fun _ => ε) p' q → q 0 = q₀ → ∀ t ≥ 0, 4 / 5 ≤ gap φ (q t) p') ∧
          ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (ξ ζ : ℕ → Ω → E d), IsSampling P q₀ p' ξ ζ → ∀ᵐ w ∂P, ∃ n₀ : ℕ,
            ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
            (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, 4 / 5 ≤ gap φ (particleLaw ε h ξ ζ N M k w) p' := by
  filter_upwards [H] with d Hd δ hδ
  obtain ⟨es, ε₀, -, H⟩ := Hd δ hδ
  refine ⟨ε₀, fun ε hε => ?_⟩
  obtain ⟨g, hg⟩ := exists_stdGaussian_PTwo d
  obtain ⟨p, ⟨U, φ, h₀, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, h⟩, -⟩ := H ε hε g hg
  refine ⟨p, U, φ, h₀, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, fun γ hγ => ?_⟩
  rwa [show γ = g from PTwo.ext_meas (hγ.trans hg.symm)]

/-- Corollary 7.2 from l. 8802–8833 -/
theorem anisotropic_start_failure_of (H : ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∃ es ε₀ : ℝ, 0 < es ∧ ∀ ε ε' : Coeff, ε₀ ≤ ε'.1 →
    ∃ (S : Matrix (Fin d) (Fin d) ℝ) (γ p : PTwo (E d)), S.PosDef ∧ (∀ c : ℝ, S ≠ c • 1) ∧
      γ.meas = multivariateGaussian 0 S ∧ FailsAt ε δ (4 / 5 * min 1 √(ε.1 / ε'.1)) γ p ∧
      ∀ u v : E d, covarianceBilin γ.meas u u * ‖v‖ ^ 2 ≤ 4 * es / ε'.1 * covarianceBilin p.meas v v * ‖u‖ ^ 2) :
    ∀ᶠ d : ℕ in atTop, ∀ δ > 0, ∀ ε : Coeff,
    ∃ (S : Matrix (Fin d) (Fin d) ℝ) (γ : PTwo (E d)) (κ : ℝ), S.PosDef ∧ (∀ c : ℝ, S ≠ c • 1) ∧
      γ.meas = multivariateGaussian 0 S ∧ 0 < κ ∧ GaussianStartFailure ε δ κ γ := by
  filter_upwards [H] with d Hd δ hδ ε
  obtain ⟨es, ε₀, -, H⟩ := Hd δ hδ
  have h1 : 0 < max ε₀ 1 := by positivity
  obtain ⟨S, γ, p, b1, b2, b3, ⟨U, φ, h₀, m, h⟩, -⟩ := H ε ⟨max ε₀ 1, h1⟩ (le_max_left _ _)
  have := ε.2
  exact ⟨S, γ, _, b1, b2, b3, by positivity, p, U, φ, h₀, m, h⟩

end SGF.StartText
