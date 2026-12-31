module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Scaling.JetTools
import SinkhornGradientFlow.Scaling.BandLimit
import SinkhornGradientFlow.Scaling.CutoffLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Band-limited factors near the exponential of a compactly supported function

Manuscript, l. 10313–10328: for `w ∈ C_c^∞` there are band-limited factors `v`, bounded below, with `log v` as close to `w` as we want in every
`C_b^j`. The cutoff in frequency is smooth here, so that `v - 1` is a Schwartz function. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace SchwartzMap FourierTransform
noncomputable section
namespace SGF

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the Fourier transform of the real part -/
theorem fourier_ofReal_re {h : V → ℂ} (hi : Integrable h) (ξ : V) : 𝓕 (fun x => ((h x).re : ℂ)) ξ = (𝓕 h ξ + (starRingEnd ℂ) (𝓕 h (-ξ))) / 2 := by
  have hc : Integrable fun x => (starRingEnd ℂ) (h x) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hi
  have e1 : (starRingEnd ℂ) (𝓕 h (-ξ)) = 𝓕 (fun x => (starRingEnd ℂ) (h x)) ξ := by
    rw [fourier_eq_integral, fourier_eq_integral, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
    congr 2; push_cast; ring
  rw [e1, fourier_eq_integral, fourier_eq_integral, fourier_eq_integral, ← integral_add (integrable_exp_mul hi ξ) (integrable_exp_mul hc ξ), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have := Complex.add_conj (h x)
  beta_reduce
  rw [← mul_add, this]; push_cast; ring

/-- the derivatives of a Fourier transform, with a dominating Schwartz function -/
theorem norm_iteratedFDeriv_fourier_le {h : V → ℂ} (hm : AEStronglyMeasurable h) {S : Set V} (hS : MeasurableSet S) (H : 𝓢(V, ℂ)) (hh : ∀ ξ, ‖h ξ‖ ≤ ‖S.indicator H ξ‖)
    (k : ℕ) (x : V) : ‖iteratedFDeriv ℝ k (𝓕 h) x‖ ≤ (2 * Real.pi * ‖innerSL ℝ (E := V)‖) ^ k * ∫ ξ, ‖ξ‖ ^ k * ‖S.indicator H ξ‖ := by
  have hb (n : ℕ) : ∀ ξ, ‖ξ‖ ^ n * ‖h ξ‖ ≤ ‖ξ‖ ^ n * ‖S.indicator H ξ‖ := fun ξ => mul_le_mul_of_nonneg_left (hh ξ) (by positivity)
  have h1 : ∀ n : ℕ, (n : ℕ∞) ≤ (⊤ : ℕ∞) → Integrable fun ξ => ‖ξ‖ ^ n * ‖h ξ‖ := fun n _ =>
    (integrable_pow_mul_indicator H hS n).mono' ((by fun_prop : Continuous fun ξ : V => ‖ξ‖ ^ n).aestronglyMeasurable.mul hm.norm)
      (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (by positivity)]; exact hb n ξ)
  rw [Real.iteratedFDeriv_fourier h1 hm le_top, Real.fourier_eq, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_pow_mul_indicator H hS k).const_mul _) (ae_of_all _ fun ξ => ?_)
  rw [Circle.norm_smul]
  refine (VectorFourier.norm_fourierPowSMulRight_le _ _ _ _).trans ?_
  have := hb k ξ
  calc _ = (2 * Real.pi * ‖innerSL ℝ (E := V)‖) ^ k * (‖ξ‖ ^ k * ‖h ξ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- **a smooth cutoff in frequency** -/
theorem exists_schwartz_band {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ G : ℕ → 𝓢(V, ℂ), (∀ N x, (((G N x).re : ℝ) : ℂ) = G N x) ∧ (∀ N, ∃ R : ℝ, ∀ ξ, R < ‖ξ‖ → 𝓕 (G N : V → ℂ) ξ = 0) ∧ SmallJets atTop fun N x => (G N x).re - g x := by
  have hgC : ContDiff ℝ ∞ fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  have hgc' : HasCompactSupport fun x => (g x : ℂ) := hgc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  set S : 𝓢(V, ℂ) := hgc'.toSchwartzMap hgC
  set H : 𝓢(V, ℂ) := 𝓕⁻ S
  have hH : ∀ x, 𝓕 (H : V → ℂ) x = g x := fun x => by
    rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]; rfl
  let φ : ℕ → ContDiffBump (0 : V) := fun N => ⟨N + 1, N + 2, by positivity, by linarith⟩
  have cφ : ∀ N, ContDiff ℝ ∞ fun ξ => ((φ N ξ : ℝ) : ℂ) := fun N => Complex.ofRealCLM.contDiff.comp (φ N).contDiff
  have hP1 : ∀ N, ContDiff ℝ ∞ fun ξ => ((φ N ξ : ℝ) : ℂ) * H ξ := fun N => (cφ N).mul (H.smooth ⊤)
  have hP2 : ∀ N, HasCompactSupport fun ξ => ((φ N ξ : ℝ) : ℂ) * H ξ := fun N =>
    ((φ N).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).mul_right
  let P : ℕ → 𝓢(V, ℂ) := fun N => (hP2 N).toSchwartzMap (hP1 N)
  have hP : ∀ N ξ, P N ξ = ((φ N ξ : ℝ) : ℂ) * H ξ := fun N ξ => rfl
  let Q : ℕ → 𝓢(V, ℂ) := fun N => 𝓕 (P N)
  have hQ : ∀ N, (Q N : V → ℂ) = 𝓕 (P N : V → ℂ) := fun N => SchwartzMap.fourier_coe (P N)
  have hQQ : ∀ N ξ, 𝓕 (Q N : V → ℂ) ξ = P N (-ξ) := fun N ξ => by
    have h1 : 𝓕⁻ (𝓕 (P N : V → ℂ)) = P N := (P N).continuous.fourierInv_fourier_eq (P N).integrable (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 (P N)).integrable)
    have h2 := congrFun h1 (-ξ)
    rw [Real.fourierInv_eq_fourier_neg, neg_neg] at h2
    rw [hQ]; exact h2
  let G : ℕ → 𝓢(V, ℂ) := fun N => SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.ofRealCLM.comp Complex.reCLM) (Q N)
  have hG : ∀ N x, G N x = ((Q N x).re : ℂ) := fun N x => rfl
  refine ⟨G, fun N x => by rw [hG, Complex.ofReal_re], fun N => ⟨N + 2, fun ξ hξ => ?_⟩, .of_forall fun j δ hδ => ?_⟩
  · have h0 : ∀ ξ : V, N + 2 < ‖ξ‖ → P N ξ = 0 := fun ξ hξ => by
      rw [hP, (φ N).zero_of_le_dist (by rw [dist_zero_right]; exact hξ.le), Complex.ofReal_zero, zero_mul]
    have h1 : (G N : V → ℂ) = fun x => ((Q N x).re : ℂ) := funext (hG N)
    rw [h1, fourier_ofReal_re (Q N).integrable, hQQ, hQQ, h0 _ (by rwa [norm_neg]), neg_neg, h0 _ hξ, map_zero, add_zero, zero_div]
  · have h1 := (tendsto_tail_moment H j).const_mul ((2 * Real.pi * ‖innerSL ℝ (E := V)‖) ^ j)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (Iic_mem_nhds hδ)] with N hN x
    set h : V → ℂ := fun ξ => P N ξ - H ξ with hh
    have hi : Integrable h := (P N).integrable.sub H.integrable
    have hle : ∀ ξ, ‖h ξ‖ ≤ ‖(Metric.closedBall (0 : V) N)ᶜ.indicator H ξ‖ := fun ξ => by
      by_cases hξ : ξ ∈ Metric.closedBall (0 : V) N
      · have h3 : φ N ξ = 1 := (φ N).one_of_mem_closedBall (Metric.closedBall_subset_closedBall (by change (N : ℝ) ≤ N + 1; linarith) hξ)
        rw [hh]; beta_reduce; rw [hP, h3, Complex.ofReal_one, one_mul, sub_self, norm_zero]; exact norm_nonneg _
      · rw [indicator_of_mem (by exact hξ), hh]; beta_reduce
        rw [hP, show ((φ N ξ : ℝ) : ℂ) * H ξ - H ξ = -(((1 - φ N ξ : ℝ) : ℂ) * H ξ) by push_cast; ring, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (φ N).le_one)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(φ N).nonneg (x := ξ)])
    have h2 := norm_iteratedFDeriv_fourier_le hi.1 Metric.isClosed_closedBall.measurableSet.compl H hle j x
    have hd : 𝓕 h = fun x => Q N x - g x := funext fun x => by
      rw [hQ, ← hH, fourier_eq_integral, fourier_eq_integral, fourier_eq_integral, ← integral_sub (integrable_exp_mul (P N).integrable x) (integrable_exp_mul H.integrable x)]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [hh, ← mul_sub]
    have e : (fun x => (G N x).re - g x) = Complex.reCLM ∘ 𝓕 h := funext fun x => by
      rw [hd]; simp [hG]
    have cd : ContDiff ℝ ∞ (𝓕 h) := by rw [hd]; exact ((Q N).smooth ⊤).sub hgC
    rw [e]
    refine (Complex.reCLM.norm_iteratedFDeriv_comp_left (cd.of_le (by exact_mod_cast le_top)).contDiffAt le_rfl).trans ?_
    rw [Complex.reCLM_norm, one_mul]
    exact h2.trans hN

end general

variable {d : ℕ}

/-- **band-limited factors near an exponential**, l. 10313–10328 -/
theorem exists_band_factors {w : E d → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ∃ U : ℕ → E d → ℝ, (∀ n, IsBandLimitedFactor (U n)) ∧ (∀ n, ContDiff ℝ ∞ (U n)) ∧ (∃ c > 0, ∀ n x, c ≤ U n x) ∧
      SmallJets atTop fun n x => Real.log (U n x) - w x := by
  obtain ⟨M, hM⟩ := hwc.exists_bound_of_continuous hw.continuous
  have hg : ContDiff ℝ ∞ fun x => Real.exp (w x) - 1 := (Real.contDiff_exp.comp hw).sub contDiff_const
  have hgc : HasCompactSupport fun x => Real.exp (w x) - 1 := hwc.comp_left (g := fun t : ℝ => Real.exp t - 1) (by simp)
  obtain ⟨G, hG1, hG2, hGs⟩ := exists_schwartz_band hg hgc
  set c := Real.exp (-M) / 2 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hGs 0 c hc0)
  let U : ℕ → E d → ℝ := fun n x => 1 + (G (n + n₀) x).re
  have hU : ∀ n, ContDiff ℝ ∞ (U n) := fun n => contDiff_const.add (Complex.reCLM.contDiff.comp ((G _).smooth ⊤))
  have hel : ∀ x, 2 * c ≤ Real.exp (w x) := fun x => by
    rw [hc, mul_div_cancel₀ _ two_ne_zero]; exact Real.exp_le_exp.2 (abs_le.1 (hM x)).1
  have hd : ∀ n x, |U n x - Real.exp (w x)| ≤ c := fun n x => by
    have := (hn₀ (n + n₀) (Nat.le_add_left _ _) x).abs_le
    have e : U n x - Real.exp (w x) = (G (n + n₀) x).re - (Real.exp (w x) - 1) := by simp only [U]; ring
    rwa [e]
  have hlo : ∀ n x, c ≤ U n x := fun n x => by linarith [(abs_le.1 (hd n x)).1, hel x]
  have hS : SmallJets atTop (fun n x => U n x - Real.exp (w x)) := fun k δ hδ => by
    filter_upwards [(tendsto_add_atTop_nat n₀).eventually (hGs k δ hδ)] with n hn x
    have e : (fun x => U n x - Real.exp (w x)) = fun x => (G (n + n₀) x).re - (Real.exp (w x) - 1) := funext fun x => by simp only [U]; ring
    rw [e]; exact hn x
  refine ⟨U, fun n => ⟨⟨c, hc0, hlo n⟩, G (n + n₀), ?_⟩, hU, ⟨c, hc0, hlo⟩, ?_⟩
  · obtain ⟨R, hR⟩ := hG2 (n + n₀)
    exact ⟨R, fun x => by rw [← hG1 (n + n₀) x]; simp [U], hR⟩
  have hUb : BddJets atTop U := by
    have h1 := hS.bdd.add ((bddJets_of_hasCompactSupport hw hwc).exp (.of_forall fun _ => hw)) (.of_forall fun n => (hU n).sub (Real.contDiff_exp.comp hw))
      (.of_forall fun _ => Real.contDiff_exp.comp hw)
    simpa using h1
  have hF : ∀ n, ContDiff ℝ ∞ fun x => Real.log (U n x) := fun n => contDiff_log_of_pos (hU n) fun x => hc0.trans_le (hlo n x)
  refine SmallJets.of_bdd ((hUb.log (.of_forall hU) hc0 (.of_forall hlo)).sub (bddJets_of_hasCompactSupport hw hwc) (.of_forall hF) (.of_forall fun _ => hw))
    (.of_forall fun n => (hF n).sub hw) fun δ hδ => ?_
  filter_upwards [hS 0 (δ * c) (by positivity)] with n hn x
  have h1 := abs_log_sub_log_le hc0 (hlo n x) (show c ≤ Real.exp (w x) by linarith [hel x])
  rw [Real.log_exp] at h1
  exact h1.trans ((div_le_iff₀ hc0).2 (hn x).abs_le)

end SGF
