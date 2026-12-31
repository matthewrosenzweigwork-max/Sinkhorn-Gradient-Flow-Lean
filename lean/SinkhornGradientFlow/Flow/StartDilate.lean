module
public import SinkhornGradientFlow.Flow.StartDefs
import SinkhornGradientFlow.Flow.FlowDilation
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Independent.Dilation
import SinkhornGradientFlow.Dense.Approx

/-! # The conclusions of Theorem 2.11 under a dilation

Manuscript, l. 8776–8799 and 8815–8833: a dilation maps the flows, the iterations, the samples and the class of the targets near the
data to those of the dilated data, so a lower bound for the gap near the data is carried over to every coefficient. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.StartText
variable {d : ℕ}

/-- the last part of Theorem 2.11: the gap is at least `κ` along the flows and the iterations for all pairs of laws near `(γ, p)` -/
def NearFail (ε : Coeff) (κ h₀ m L : ℝ) (φ : E d → ℝ) (γ p : PTwo (E d)) : Prop :=
  ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧ ∀ q₀ ∈ 𝒱, ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m L,
    (∀ q, IsFlow (fun _ => ε) p' q → q 0 = q₀ → ∀ t ≥ 0, κ ≤ gap φ (q t) p') ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ ζ : ℕ → Ω → E d), IsSampling P q₀ p' ξ ζ → ∀ᵐ w ∂P, ∃ n₀ : ℕ,
      ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
      (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, κ ≤ gap φ (particleLaw ε h ξ ζ N M k w) p'

theorem empirical_smul (l : ℝ) {N : ℕ} [NeZero N] (x : Fin N → E d) :
    (empirical fun i => l • x i).meas = (empirical x).meas.map fun x => l • x := by
  rw [empirical_meas, empirical_meas, map_empiricalMeasure x (measurable_const_smul l)]

theorem isSampling_smul {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {q p q' p' : PTwo (E d)} {ξ ζ : ℕ → Ω → E d} (h : IsSampling P q p ξ ζ) (l : ℝ)
    (hq : q'.meas = q.meas.map fun x => l • x) (hp : p'.meas = p.meas.map fun x => l • x) :
    IsSampling P q' p' (fun i w => l • ξ i w) fun i w => l • ζ i w := by
  have hm : Measurable fun x : E d => l • x := measurable_const_smul l
  have hs : ∀ {a b : PTwo (E d)} {X : Ω → E d}, HasLaw X a.meas P → (b.meas = a.meas.map fun x => l • x) → HasLaw (fun w => l • X w) b.meas P :=
    fun hX hb => HasLaw.fun_comp (Y := fun x : E d => l • x) ⟨hm.aemeasurable, hb.symm⟩ hX
  have hpi : Measurable fun (x : ℕ → E d) i => l • x i := Measurable.of_eval fun i => hm.comp (measurable_pi_apply i)
  exact ⟨fun i => hs (h.hasLaw_init i) hq, fun i => hs (h.hasLaw_target i) hp, h.iIndep_init.comp (fun _ x => l • x) fun _ => hm,
    h.iIndep_target.comp (fun _ x => l • x) fun _ => hm, h.indep.comp hpi hpi⟩

theorem NearFail.dilate {ε ε' : Coeff} {κ κ' h₀ m L l : ℝ} {φ φ' : E d → ℝ} {γ p γ' p' : PTwo (E d)} (H : NearFail ε κ h₀ m L φ γ p)
    (hl : 0 < l) (hε : ε'.1 = l ^ 2 * ε.1) (hγ : γ'.meas = γ.meas.map fun x => l • x) (hp : p'.meas = p.meas.map fun x => l • x)
    (hφ : ∀ q r q' r' : PTwo (E d), (q'.meas = q.meas.map fun x => l • x) → (r'.meas = r.meas.map fun x => l • x) →
      κ ≤ gap φ q r → κ' ≤ gap φ' q' r') : NearFail ε' κ' h₀ (m / l ^ 2) (L / l ^ 2) φ' γ' p' := by
  obtain ⟨𝒱, 𝒰, h1, h2, h3, h4, H⟩ := H
  have hl' : 0 < l⁻¹ := inv_pos.2 hl
  have hback : ∀ {a b : PTwo (E d)}, (b.meas = a.meas.map fun x => l⁻¹ • x) → a.meas = b.meas.map fun x => l • x := fun h => by
    have := Dil.scaled_back hl'.ne' h
    rwa [inv_inv] at this
  choose S hS using fun q : PTwo (E d) => Dil.exists_scaled l⁻¹ q
  have hc : Continuous S := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨l⁻¹, hl'.le⟩) fun a b => ?_).continuous
    exact (Dil.dist_scaled hl' (hS a) (hS b)).le
  have hSγ : ∀ {a b : PTwo (E d)}, (b.meas = a.meas.map fun x => l • x) → S b = a := fun h =>
    PTwo.ext_meas ((hS _).trans (Dil.scaled_back hl.ne' h).symm)
  have e2 : ε.1 = l⁻¹ ^ 2 * ε'.1 := by rw [hε]; field_simp
  refine ⟨S ⁻¹' 𝒱, S ⁻¹' 𝒰, h1.preimage hc, by rw [mem_preimage, hSγ hγ]; exact h2, h3.preimage hc, by rw [mem_preimage, hSγ hp]; exact h4,
    fun q₀ hq₀ p₁ hp₁ => ?_⟩
  have hcl : S p₁ ∈ targetClass ⊤ m L := by
    have := targetClass_dilate hl' (hS p₁) (k := ⊤) le_top hp₁.2
    rwa [inv_pow, div_inv_eq_mul, div_inv_eq_mul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at this
  obtain ⟨H1, H2⟩ := H (S q₀) hq₀ (S p₁) ⟨hp₁.1, hcl⟩
  refine ⟨fun q hq hq0 t ht => ?_, fun Ω _ P _ ξ ζ hs => ?_⟩
  · have hfl : IsFlow (fun _ => ε) (S p₁) fun t => S (q t) := hq.dilate hl' (hS p₁) (fun _ => e2) fun t _ => hS (q t)
    exact hφ _ _ _ _ (hback (hS (q t))) (hback (hS p₁)) (H1 _ hfl (by rw [hq0]) t ht)
  · filter_upwards [H2 Ω P _ _ (isSampling_smul hs l⁻¹ (hS q₀) (hS p₁))] with w ⟨n₀, hn⟩
    refine ⟨n₀, fun N M _ _ hN hM h hh k => ?_⟩
    refine hφ _ _ _ _ (iterate_dilate hl ?_ hε ?_ h k) (hback (hS p₁)) (hn N M hN hM h hh k)
    · exact hback (empirical_smul l⁻¹ _)
    · exact hback (empirical_smul l⁻¹ _)

theorem hessian_add_const {U : E d → ℝ} (c : ℝ) (x v : E d) :
    iteratedFDeriv ℝ 2 (fun x => U x + c) x ![v, v] = iteratedFDeriv ℝ 2 U x ![v, v] := by
  have h : fderiv ℝ (fun x => U x + c) = fderiv ℝ U := funext fun x => fderiv_add_const c
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, h]

/-- a law of the class with a real analytic density has a real analytic potential with the same bounds -/
theorem exists_analytic_potential {p : PTwo (E d)} {m L : ℝ} (hA : HasAnalyticDensity p.meas) (hp : p ∈ targetClass ⊤ m L) :
    ∃ U : E d → ℝ, AnalyticOnNhd ℝ U univ ∧ HessianGE m U ∧ HessianLE L U ∧ HasPotential p U := by
  obtain ⟨ρ, h1, h2, h3⟩ := hA
  obtain ⟨U, hU, h4, h5, h6⟩ := hp
  have hUc := hU.continuous
  have hρ : Continuous ρ := continuousOn_univ.1 h1.continuousOn
  have hI : Integrable fun x => Real.exp (-U x) := by
    by_contra h
    have h7 : p.meas = 0 := by rw [h6]; exact tilted_of_not_integrable h
    have h8 : p.meas univ = 1 := measure_univ
    rw [h7] at h8; simp at h8
  have hZ : 0 < ∫ x, Real.exp (-U x) := integral_exp_pos hI
  have h7 : p.meas = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U x) / ∫ x, Real.exp (-U x)) := h6
  have h8 : (fun x => ENNReal.ofReal (ρ x)) =ᵐ[volume] fun x => ENNReal.ofReal (Real.exp (-U x) / ∫ x, Real.exp (-U x)) := by
    refine (withDensity_eq_iff (by fun_prop) (by fun_prop) ?_).1 (h3.symm.trans h7)
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h3]
    exact measure_ne_top _ _
  have h9 : ρ = fun x => Real.exp (-U x) / ∫ x, Real.exp (-U x) := by
    refine ((hρ.ae_eq_iff_eq volume (by fun_prop)).1 (h8.mono fun x hx => ?_))
    exact (ENNReal.ofReal_eq_ofReal_iff (h2 x).le (by positivity)).1 hx
  have h10 : (fun x => U x + Real.log (∫ x, Real.exp (-U x))) = fun x => -Real.log (ρ x) := by
    funext x
    rw [h9, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring
  refine ⟨fun x => U x + Real.log (∫ x, Real.exp (-U x)), ?_, fun x v => ?_, fun x v => ?_, SGF.Dense.HasPotential.add_const h6 _⟩
  · rw [h10]
    exact fun x _ => ((analyticAt_log (h2 x)).comp (h1 x (mem_univ x))).fun_neg
  · rw [hessian_add_const]; exact h4 x v
  · rw [hessian_add_const]; exact h5 x v

/-- **l. 8776–8799**: the conclusions of Theorem 2.11 for the dilated data from the lower bound for the gap for the original data -/
theorem failsAt_dilate {ε ε' : Coeff} {κ κ' δ h₀ m l : ℝ} {U φ φ' : E d → ℝ} {γ p γ' p' : PTwo (E d)}
    (hU : AnalyticOnNhd ℝ U univ) (h1 : HessianGE m U) (h2 : HessianLE ((1 + δ) * m) U) (hpU : HasPotential p U) (hp0 : ∫ x, x ∂p.meas = 0)
    (hm : 0 < m) (hh : 0 < h₀) (hh1 : h₀ ≤ 1) (H : NearFail ε κ h₀ m ((1 + δ) * m) φ γ p) (hl : 0 < l) (hε : ε'.1 = l ^ 2 * ε.1)
    (hγ : γ'.meas = γ.meas.map fun x => l • x) (hp : p'.meas = p.meas.map fun x => l • x) (ht : IsTest φ')
    (hφ : ∀ q r q' r' : PTwo (E d), (q'.meas = q.meas.map fun x => l • x) → (r'.meas = r.meas.map fun x => l • x) →
      κ ≤ gap φ q r → κ' ≤ gap φ' q' r') : FailsAt ε' δ κ' γ' p' := by
  have hUc : ContDiff ℝ 2 U := contDiffOn_univ.1 (hU.contDiffOn uniqueDiffOn_univ)
  have hl2 : (0 : ℝ) < l⁻¹ ^ 2 := by positivity
  refine ⟨fun x => U (l⁻¹ • x), φ', h₀, m / l ^ 2, hpU.dilate_smul hUc.continuous.measurable hl hp, ?_, ?_, ht, hh, hh1, by positivity, fun x v => ?_, fun x v => ?_, ?_⟩
  · exact fun x _ => (hU _ (mem_univ _)).comp ((l⁻¹ • ContinuousLinearMap.id ℝ (E d)).analyticAt x)
  · rw [hp, integral_map (by fun_prop) (by fun_prop), integral_smul, hp0, smul_zero]
  · rw [hessian_dilate_smul hUc, inv_pow, div_eq_inv_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 _ v) (by positivity)
  · rw [hessian_dilate_smul hUc, inv_pow, div_eq_inv_mul, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h2 _ v).trans_eq (by ring)) (by positivity)
  · have := H.dilate hl hε hγ hp hφ
    rwa [mul_div_assoc] at this

end SGF.StartText
