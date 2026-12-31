module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Scaling.JetTools
import SinkhornGradientFlow.Flow.ParamIntegral
import SinkhornGradientFlow.Scaling.CutoffLimit

/-! # The Gaussian average tends to the identity in every `C_b^j`

Manuscript, l. 10329–10340: for a fixed band-limited factor `v`, `log (e^{αε Δ/2} v)(α ·) → log v` in every `C_b^j` as `α → 1` and `ε → 0`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace SchwartzMap
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {v : V → ℝ}

theorem integrable_norm_stdGaussian : Integrable (fun z : V => ‖z‖) (stdGaussian V) := (IsGaussian.integrable_id (μ := stdGaussian V)).norm

/-- the derivatives of a Gaussian average of a function with bounded derivatives -/
theorem jets_heat (hv : ContDiff ℝ ∞ v) {C : ℕ → ℝ} (hC : ∀ j x, ‖iteratedFDeriv ℝ j v x‖ ≤ C j) (a s : ℝ) (ha : |a| ≤ 1) :
    ContDiff ℝ ∞ (fun x => heat s v (a • x)) ∧ ∀ j x, ‖iteratedFDeriv ℝ j (fun x => heat s v (a • x)) x‖ ≤ C j := by
  have hD : ∀ (j : ℕ) (z x : V), iteratedFDeriv ℝ j (fun x => v (a • x + √s • z)) x = a ^ j • iteratedFDeriv ℝ j v (a • x + √s • z) := fun j z x => by
    have h1 : ContDiff ℝ j fun x => v (x + √s • z) := (hv.of_le (le_infty j)).comp (contDiff_id.add contDiff_const)
    have h2 := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) a h1) x
    rw [h2, iteratedFDeriv_comp_add_right]
  have hb : ∀ (j : ℕ) (z x : V), ‖iteratedFDeriv ℝ j (fun x => v (a • x + √s • z)) x‖ ≤ C j := fun j z x => by
    rw [hD, norm_smul, norm_pow, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)).trans (hC j _)
  have key := fun l : ℕ => jets_integral (μ := stdGaussian V) (H := fun x z => v (a • x + √s • z)) (l := l)
    (fun z => (hv.of_le (le_infty l)).comp ((contDiff_const_smul a).add contDiff_const))
    (fun i _ x => by
      simp only [hD]
      exact (((hv.continuous_iteratedFDeriv (le_infty i)).comp (by fun_prop : Continuous fun z : V => a • x + √s • z)).const_smul (a ^ i)).aestronglyMeasurable)
    fun i _ x₀ => ⟨fun _ => C i, integrable_const _, ae_of_all _ fun z x _ => hb i z x⟩
  refine ⟨contDiff_infty.2 fun l => (key l).1, fun j x => ?_⟩
  have h1 : iteratedFDeriv ℝ j (fun x => heat s v (a • x)) x = _ := (key j).2 j le_rfl x
  rw [h1]
  exact (norm_integral_le_of_norm_le_const (C := C j) (ae_of_all _ fun z => hb j z x)).trans (by simp)

/-- **the Gaussian average of a function with a decaying gradient** -/
theorem abs_heat_sub_le (hv : ContDiff ℝ ∞ v) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ v x‖ ≤ K) (hK' : ∀ x, ‖x‖ * ‖fderiv ℝ v x‖ ≤ K) {M : ℝ} (hM : ∀ x, |v x| ≤ M) {a s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (x : V) :
    |heat s v (a • x) - v x| ≤ K * √s * ∫ z : V, ‖z‖ ∂stdGaussian V + K * (1 - a) / a := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have dv : Differentiable ℝ v := hv.differentiable (by simp)
  have h1 : |v (a • x) - v x| ≤ K * (1 - a) / a := by
    have h2 : ∀ y ∈ segment ℝ x (a • x), ‖fderiv ℝ v y‖ ≤ K / (a * ‖x‖) ∨ x = 0 := fun y hy => by
      by_cases hx : x = 0
      · exact .inr hx
      refine .inl ?_
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      obtain ⟨θ, hθ, rfl⟩ := (segment_eq_image_lineMap ℝ x (a • x) ▸ hy)
      have h3 : AffineMap.lineMap x (a • x) θ = (1 - θ * (1 - a)) • x := by
        rw [AffineMap.lineMap_apply_module, smul_smul, ← add_smul]; congr 1; ring
      have h4 : a ≤ 1 - θ * (1 - a) := by nlinarith [hθ.1, hθ.2]
      rw [h3]
      have h5 := hK' ((1 - θ * (1 - a)) • x)
      rw [norm_smul, Real.norm_of_nonneg (ha.le.trans h4)] at h5
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (by gcongr : a * ‖x‖ * _ ≤ (1 - θ * (1 - a)) * ‖x‖ * _).trans h5
    by_cases hx : x = 0
    · rw [hx, smul_zero, sub_self, abs_zero]; exact div_nonneg (mul_nonneg hK0 (by linarith)) ha.le
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h6 := (convex_segment x (a • x)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v) (fun y _ => dv y) (fun y hy => (h2 y hy).resolve_right hx) (left_mem_segment ℝ x (a • x))
      (right_mem_segment ℝ x (a • x))
    rw [Real.norm_eq_abs] at h6
    refine h6.trans (le_of_eq ?_)
    have h7 : a • x - x = (-(1 - a)) • x := by rw [neg_sub, sub_smul, one_smul]
    rw [h7, norm_smul, norm_neg, Real.norm_of_nonneg (by linarith)]
    field_simp
  have hi : Integrable (fun z => v (a • x + √s • z)) (stdGaussian V) :=
    Integrable.of_bound (hv.continuous.comp (by fun_prop : Continuous fun z : V => a • x + √s • z)).aestronglyMeasurable M (ae_of_all _ fun z => hM _)
  have h2 : |heat s v (a • x) - v (a • x)| ≤ K * √s * ∫ z : V, ‖z‖ ∂stdGaussian V := by
    have e : heat s v (a • x) - v (a • x) = ∫ z, (v (a • x + √s • z) - v (a • x)) ∂stdGaussian V := by
      rw [integral_sub hi (integrable_const _)]; simp [heat]
    rw [e, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_norm_stdGaussian (V := V)).const_mul (K * √s)) (ae_of_all _ fun z => ?_)
    have h3 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v) (fun y _ => dv y) (fun y _ => hK y) (mem_univ (a • x)) (mem_univ (a • x + √s • z))
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h3
    exact h3.trans (by rw [mul_assoc])
  calc _ = |(heat s v (a • x) - v (a • x)) + (v (a • x) - v x)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 h1)

/-- **the limit of the averages**, l. 10329–10340 -/
theorem smallJets_log_heat {ι : Type*} {l : Filter ι} (hv : ContDiff ℝ ∞ v) {C : ℕ → ℝ} (hC : ∀ j x, ‖iteratedFDeriv ℝ j v x‖ ≤ C j) {K : ℝ}
    (hK : ∀ x, ‖x‖ * ‖fderiv ℝ v x‖ ≤ K) {c : ℝ} (hc : 0 < c) (hcv : ∀ x, c ≤ v x) {a s : ι → ℝ} (ha : Tendsto a l (𝓝 1)) (hs : Tendsto s l (𝓝 0))
    (ha1 : ∀ᶠ i in l, 0 < a i ∧ a i ≤ 1) :
    (∀ᶠ i in l, ContDiff ℝ ∞ (fun x => heat (s i) v (a i • x)) ∧ ∀ x, c ≤ heat (s i) v (a i • x)) ∧
      SmallJets l fun i x => Real.log (heat (s i) v (a i • x)) - Real.log (v x) := by
  have hM : ∀ x, |v x| ≤ C 0 := fun x => by simpa [norm_iteratedFDeriv_zero] using hC 0 x
  have hD : ∀ x, ‖fderiv ℝ v x‖ ≤ C 1 := fun x => by rw [← norm_iteratedFDeriv_one]; exact hC 1 x
  have h1 : ∀ᶠ i in l, |a i| ≤ 1 := ha1.mono fun i h => abs_le.2 ⟨by linarith [h.1], h.2⟩
  have hlow : ∀ (t : ℝ) (y : V), c ≤ heat t v y := fun t y => by
    have hi : Integrable (fun z => v (y + √t • z)) (stdGaussian V) :=
      Integrable.of_bound (hv.continuous.comp (by fun_prop : Continuous fun z : V => y + √t • z)).aestronglyMeasurable (C 0) (ae_of_all _ fun z => hM _)
    have := integral_mono (integrable_const c) hi fun z => hcv _
    simpa [heat] using this
  have h2 : ∀ᶠ i in l, ContDiff ℝ ∞ (fun x => heat (s i) v (a i • x)) := h1.mono fun i h => (jets_heat hv hC _ _ h).1
  refine ⟨h2.mono fun i h => ⟨h, fun x => hlow _ _⟩, ?_⟩
  have b1 : BddJets l fun i x => heat (s i) v (a i • x) := .of_forall fun j => ⟨C j, h1.mono fun i h => (jets_heat hv hC _ _ h).2 j⟩
  have b2 : BddJets l fun _ : ι => v := .const v fun j => ⟨C j, hC j⟩
  have b3 := b1.log h2 hc (.of_forall fun i x => hlow _ _)
  have b4 := b2.log (.of_forall fun _ => hv) hc (.of_forall fun _ => hcv)
  have c1 : ∀ᶠ i in l, ContDiff ℝ ∞ fun x => Real.log (heat (s i) v (a i • x)) := h2.mono fun i h => contDiff_log_of_pos h fun x => hc.trans_le (hlow _ _)
  have c2 : ContDiff ℝ ∞ fun x => Real.log (v x) := contDiff_log_of_pos hv fun x => hc.trans_le (hcv x)
  refine SmallJets.of_bdd (b3.sub b4 c1 (.of_forall fun _ => c2)) (c1.mono fun i h => h.sub c2) fun δ hδ => ?_
  set K' := max (C 1) K with hK'
  have t1 : Tendsto (fun i => K' * √(s i) * ∫ z : V, ‖z‖ ∂stdGaussian V + K' * (1 - a i) / a i) l (𝓝 0) := by
    have h3 : Tendsto (fun i => √(s i)) l (𝓝 0) := by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hs
    have h4 := ((h3.const_mul K').mul_const (∫ z : V, ‖z‖ ∂stdGaussian V)).add (((ha.const_sub 1).const_mul K').div ha one_ne_zero)
    simpa using h4
  filter_upwards [t1.eventually (Iic_mem_nhds (by positivity : 0 < δ * c)), ha1] with i h3 h4 x
  have h5 := abs_heat_sub_le hv (fun x => (hD x).trans (le_max_left _ _)) (fun x => (hK x).trans (le_max_right _ _)) hM (s := s i) h4.1 h4.2 x
  exact (abs_log_sub_log_le hc (hlow _ _) (hcv x)).trans ((div_le_iff₀ hc).2 (h5.trans h3))

/-- one plus the real part of a Schwartz function has bounded derivatives and a decaying gradient -/
theorem bounds_of_schwartz (g : 𝓢(V, ℂ)) (hv : ∀ x, v x = 1 + (g x).re) :
    ContDiff ℝ ∞ v ∧ (∃ C : ℕ → ℝ, ∀ j x, ‖iteratedFDeriv ℝ j v x‖ ≤ C j) ∧ ∃ K, ∀ x, ‖x‖ * ‖fderiv ℝ v x‖ ≤ K := by
  have cg : ContDiff ℝ ∞ (g : V → ℂ) := g.smooth ⊤
  have cr : ContDiff ℝ ∞ fun x => (g x).re := Complex.reCLM.contDiff.comp cg
  have cv : ContDiff ℝ ∞ v := by rw [show v = fun x => 1 + (g x).re from funext hv]; exact contDiff_const.add cr
  have hle : ∀ (j : ℕ) x, ‖iteratedFDeriv ℝ j (fun x => (g x).re) x‖ ≤ ‖iteratedFDeriv ℝ j g x‖ := fun j x => by
    have := Complex.reCLM.norm_iteratedFDeriv_comp_left (f := (g : V → ℂ)) (cg.of_le (le_infty j)).contDiffAt (x := x) le_rfl
    rwa [Complex.reCLM_norm, one_mul] at this
  have hj : ∀ j x, iteratedFDeriv ℝ (j + 1) v x = iteratedFDeriv ℝ (j + 1) (fun x => (g x).re) x := fun j x => by
    rw [show v = (fun _ => (1 : ℝ)) + fun x => (g x).re from funext hv, iteratedFDeriv_add_apply contDiffAt_const (cr.of_le (le_infty _)).contDiffAt,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
    simp
  choose D hD1 hD2 using fun j : ℕ => g.decay 0 j
  simp only [pow_zero, one_mul] at hD2
  refine ⟨cv, ⟨fun j => D j + 1, fun j x => ?_⟩, ?_⟩
  · rcases j with _ | j
    · have h1 := (hle 0 x).trans (hD2 0 x)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 ⊢
      rw [hv]
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    · rw [hj]; linarith [(hle (j + 1) x).trans (hD2 (j + 1) x)]
  · obtain ⟨K, -, hK⟩ := g.decay 1 1
    refine ⟨K, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_one, hj 0]
    have := hK x
    rw [pow_one] at this
    exact (mul_le_mul_of_nonneg_left (hle 1 x) (norm_nonneg _)).trans this

end SGF
