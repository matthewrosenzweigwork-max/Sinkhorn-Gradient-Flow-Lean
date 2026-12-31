module
public import SinkhornGradientFlow.Flow.SeparatedApprox
public import SinkhornGradientFlow.Flow.MollifyClass
import SinkhornGradientFlow.Flow.SharpLower
import SinkhornGradientFlow.Flow.FlowDilation

/-! # Approximation of every potential by separated targets, general units

Manuscript, l. 10307–10358: the statement of `SeparatedApprox` for the class with `m ≤ D²U ≤ L` and for potentials of class `C^K`, `2 ≤ K ≤ ∞`.
The constant depends on `d` and `L/m` only, l. 10384–10395. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ} {m L l : ℝ}

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {U U' : V → ℝ}

theorem IsClass.dilate (hU : IsClass m L U) (hl : 0 < l) : IsClass (m / l ^ 2) (L / l ^ 2) fun x => U (l⁻¹ • x) := by
  refine ⟨hU.1.comp (contDiff_const_smul _), fun x v => ?_, fun x v => ?_⟩
  · rw [hessian_dilate_smul hU.contDiff_two, inv_pow, div_eq_inv_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hU.2.1 _ v) (by positivity)
  · rw [hessian_dilate_smul hU.contDiff_two, inv_pow, div_eq_inv_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hU.2.2 _ v) (by positivity)

theorem Near.dilate {R δ : ℝ} {k : ℕ} (hU : ContDiff ℝ ∞ U) (hU' : ContDiff ℝ ∞ U') (hl : 0 < l) (h : Near R δ k U' U) :
    Near (l * R) (max 1 l⁻¹ ^ k * δ) k (fun x => U' (l⁻¹ • x)) fun x => U (l⁻¹ • x) := fun i hi x hx => by
  have hD : ∀ {W : V → ℝ}, ContDiff ℝ ∞ W → iteratedFDeriv ℝ i (fun x => W (l⁻¹ • x)) x = l⁻¹ ^ i • iteratedFDeriv ℝ i W (l⁻¹ • x) := fun hW =>
    congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) l⁻¹ (hW.of_le (le_infty i))) x
  have hl' : 0 < l⁻¹ := inv_pos.2 hl
  have h1 := h i hi (l⁻¹ • x) (by rw [norm_smul, Real.norm_of_nonneg hl'.le, inv_mul_le_iff₀ hl]; exact hx)
  rw [hD hU, hD hU', ← smul_sub, norm_smul, norm_pow, Real.norm_of_nonneg hl'.le]
  have h2 : l⁻¹ ^ i ≤ max 1 l⁻¹ ^ k := (pow_le_pow_left₀ hl'.le (le_max_right _ _) i).trans (pow_le_pow_right₀ (le_max_left _ _) hi)
  exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)

theorem IsClassOf.of_le {K K' : ℕ∞} (h : IsClassOf K m L U) (hK : K' ≤ K) : IsClassOf K' m L U := ⟨h.1.of_le (by exact WithTop.coe_le_coe.2 hK), h.2⟩

theorem IsClass.classOf (h : IsClass m L U) (K : ℕ∞) : IsClassOf K m L U := (isClassOf_top.2 h).of_le le_top

end general

/-- **approximation of an arbitrary potential by separated targets**, l. 10307–10358 -/
theorem separated_approx (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) : ∃ c₀ > 0, ∀ m L : ℝ, 0 < m → L / m = Λ → ∀ (K : ℕ∞) (U : E d → ℝ), IsClassOf K m L U →
    ∀ (R δ : ℝ) (k : ℕ), 0 < δ → 2 ≤ k → (k : ℕ∞) ≤ K → ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = e → ∃ (p : PTwo (E d)) (U' : E d → ℝ),
      IsClass m L U' ∧ HasPotential p U' ∧ Near R δ k U' U ∧ HasAnalyticDensity p.meas ∧ IsSeparated ε m L (c₀ / √k * sharpRate m ε.1) p := by
  obtain ⟨c₀, hc₀, H⟩ := separated_approx_unit hd hΛ
  refine ⟨c₀, hc₀, fun m L hm hL K U hU R δ k hδ hk hkK => ?_⟩
  -- a smooth potential nearby
  obtain ⟨U₁, h1, h2⟩ := (hU.of_le hkK).exists_near hk R (half_pos hδ)
  -- the units `m = 1`
  have hs : 0 < √m := Real.sqrt_pos.2 hm
  have hl : 0 < (√m)⁻¹ := inv_pos.2 hs
  have hl2 : ((√m)⁻¹) ^ 2 = m⁻¹ := by rw [inv_pow, Real.sq_sqrt hm.le]
  have h3 := IsClass.dilate h1 hs
  rw [Real.sq_sqrt hm.le, div_self hm.ne', hL] at h3
  set M := max 1 ((√m)⁻¹)⁻¹ ^ k with hM
  have hM0 : 0 < M := by positivity
  have t : Tendsto (fun e : ℝ => m * e) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun e : ℝ => m * e) (𝓝 0) (𝓝 (m * 0)) := (continuous_const_mul m).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he using mul_pos hm he
  filter_upwards [t.eventually (H _ h3 (√m * R) (δ / 2 / M) k (by positivity) hk)] with e he ε hε
  obtain ⟨p, W, w1, w2, w3, w4, w5⟩ := he ⟨m * ε.1, mul_pos hm ε.2⟩ (congrArg (m * ·) hε)
  have g1 := IsClass.dilate w1 hl
  have g2 := Near.dilate h3.1 w1.1 hl w3
  have g3 := w2.dilate_smul w1.1.continuous.measurable hl (PTwo.meas_scale (√m)⁻¹ p)
  have g4 := w5.scale hl (ε' := ε) (by rw [hl2]; field_simp)
  have e1 : 1 / ((√m)⁻¹) ^ 2 = m := by rw [hl2]; simp
  have e2 : Λ / ((√m)⁻¹) ^ 2 = L := by rw [hl2, ← hL]; field_simp
  rw [e1, e2] at g1 g4
  rw [show (√m)⁻¹ * (√m * R) = R by field_simp, ← hM, show M * (δ / 2 / M) = δ / 2 by field_simp] at g2
  have e3 : (fun x : E d => U₁ ((√m)⁻¹ • ((√m)⁻¹)⁻¹ • x)) = U₁ := funext fun x => by rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  rw [e3] at g2
  refine ⟨_, _, g1, g3, (g2.trans h2).mono le_rfl (by linarith) le_rfl, w4.scale hl, ?_⟩
  rwa [show (√m)⁻¹ * (c₀ / √k * sharpRate 1 (m * ε.1)) = c₀ / √k * ((√m)⁻¹ * sharpRate 1 (m * ε.1)) by ring, sharpRate_scale hm] at g4

end SGF
