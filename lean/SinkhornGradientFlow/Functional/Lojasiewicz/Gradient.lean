module
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SinkhornGradientFlow.Functional.Lojasiewicz.Monomialization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Calculus.Gradient

/-!
# The Lojasiewicz gradient inequality for real analytic functions

The inequality used at l. 8270 of the manuscript for the energy of finitely many particles: near
each point `x₀` of a finite-dimensional space, a function `f` analytic at `x₀` satisfies
`c |f x - f x₀| ^ (1 - θ) ≤ ‖∇ f x‖` with `c > 0` and `0 < θ < 1`. The critical points of `f`
need not be isolated. The version on a neighbourhood of a compact part of a level set, obtained in
the source from a finite cover, is included.

The proof composes `f` with the maps of a monomializing covering family; for a monomial times a
nonvanishing function the inequality is a direct estimate of one partial derivative.
-/

open Filter Topology Set

namespace SGF.Lojasiewicz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The inequality at `0` for a function vanishing there. -/
def Loj (g : E → ℝ) : Prop :=
  ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ c > 0, ∀ᶠ x in 𝓝 0, c * |g x| ^ ρ ≤ ‖fderiv ℝ g x‖

theorem exists_uniform {κ : Type*} {T : Set κ} (hT : T.Finite) {ρ c : κ → ℝ}
    (hρ : ∀ k ∈ T, ρ k < 1) (hc : ∀ k ∈ T, 0 < c k) :
    ∃ ρ' ∈ Ioo (0 : ℝ) 1, ∃ c' > 0, ∀ k ∈ T, ρ k ≤ ρ' ∧ c' ≤ c k := by
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), (r ∈ Ioo (0 : ℝ) 1) ∧ ∀ k ∈ T, ρ k ≤ r :=
    (show ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos).and ((eventually_all_finite hT).2 fun k hk =>
      mem_of_superset (Ioo_mem_nhdsLT (hρ k hk)) fun r hr => hr.1.le)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ k ∈ T, r ≤ c k :=
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and ((eventually_all_finite hT).2 fun k hk =>
      mem_of_superset (Ioo_mem_nhdsGT (hc k hk)) fun r hr => hr.2.le)
  obtain ⟨r, hr, hr'⟩ := h1.exists
  obtain ⟨s, hs, hs'⟩ := h2.exists
  exact ⟨r, hr, s, hs, fun k hk => ⟨hr' k hk, hs' k hk⟩⟩

theorem Loj.of_covers [CompleteSpace E] {S : Set (F → E)} (hS : Covers S) {f : E → ℝ} (hf : AnalyticAt ℝ f 0)
    (hf0 : f 0 = 0) (h : ∀ φ ∈ S, Loj (f ∘ φ)) : Loj f := by
  have key : ∀ φ ∈ S, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ c > 0, ∃ U ∈ 𝓝 (0 : F), ∀ y ∈ U,
      |f (φ y)| ≤ 1 ∧ c * |f (φ y)| ^ ρ ≤ ‖fderiv ℝ f (φ y)‖ := by
    intro φ hφ
    obtain ⟨hφa, hφ0⟩ := hS.1 φ hφ
    obtain ⟨ρ, hρ, c, hc, hev⟩ := h φ hφ
    have ht : Tendsto φ (𝓝 0) (𝓝 0) := by simpa [hφ0] using hφa.continuousAt.tendsto
    set M := ‖fderiv ℝ φ 0‖ + 1 with hM
    have hM0 : 0 < M := by positivity
    have h1 : ∀ᶠ y in 𝓝 0, ‖fderiv ℝ φ y‖ < M :=
      hφa.fderiv.continuousAt.norm.eventually_lt_const (lt_add_one _)
    have h2 : ∀ᶠ x in 𝓝 (0 : E), |f x| < 1 :=
      hf.continuousAt.abs.eventually_lt_const (by simp [hf0])
    refine ⟨ρ, hρ, c / M, by positivity, _, hev.and (h1.and ((ht.eventually h2).and
      (hφa.eventually_analyticAt.and (ht.eventually hf.eventually_analyticAt)))), ?_⟩
    rintro y ⟨h3, h4, h5, h6, h7⟩
    refine ⟨h5.le, ?_⟩
    rw [fderiv_comp y h7.differentiableAt h6.differentiableAt] at h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hM0]
    exact h3.trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left h4.le (norm_nonneg _)))
  choose! ρ hρ c hc U hU hUi using key
  obtain ⟨T, hT, hTS, hn⟩ := hS.2 U hU
  obtain ⟨ρ', hρ', c', hc', hu⟩ := exists_uniform hT (fun φ hφ => (hρ φ (hTS hφ)).2)
    fun φ hφ => hc φ (hTS hφ)
  refine ⟨ρ', hρ', c', hc', ?_⟩
  filter_upwards [hn] with x hx
  simp only [mem_iUnion] at hx
  obtain ⟨φ, hφ, y, hy, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := hUi φ (hTS hφ) y hy
  refine le_trans ?_ h2
  refine mul_le_mul (hu φ hφ).2 ?_ (Real.rpow_nonneg (abs_nonneg _) _) (hc φ (hTS hφ)).le
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg _) h1 (hu φ hφ).1
    fun _ h0 => absurd h0 hρ'.1.ne'

section Mono

variable {ι : Type*} [Fintype ι]

/-- Comparison of a monomial with its quotient by its smallest variable. -/
theorem rpow_le_of_le {P Q y : ℝ} {a : ℕ} (hQ : 0 ≤ Q) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hP : P = y * Q) (h : y ^ a ≤ P) : P ^ ((a : ℝ) / (a + 1)) ≤ Q := by
  have hP0 : 0 ≤ P := hP ▸ mul_nonneg hy hQ
  have h1 : P ^ a ≤ Q ^ (a + 1) := by
    calc P ^ a = y ^ a * Q ^ a := by rw [hP, mul_pow]
      _ ≤ Q * Q ^ a := by
        refine mul_le_mul_of_nonneg_right (h.trans ?_) (pow_nonneg hQ a)
        rw [hP]; exact mul_le_of_le_one_left hQ hy1
      _ = Q ^ (a + 1) := by ring
  have h2 : ((a : ℝ) + 1) ≠ 0 := by positivity
  calc P ^ ((a : ℝ) / (a + 1)) = (P ^ a) ^ ((a : ℝ) + 1)⁻¹ := by
        rw [div_eq_mul_inv, Real.rpow_mul hP0, Real.rpow_natCast]
    _ ≤ (Q ^ (a + 1)) ^ ((a : ℝ) + 1)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg hP0 _) h1 (by positivity)
    _ = Q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ]
        push_cast
        rw [mul_inv_cancel₀ h2, Real.rpow_one]

theorem Mono.loj {g : (ι → ℝ) → ℝ} (hg : Mono g) (hg0 : g 0 = 0) : Loj g := by
  classical
  obtain ⟨α, u, hu, hu0, hgu⟩ := hg
  have hα : α ≠ 0 := by
    rintro rfl
    have := hgu.self_of_nhds
    simp only [hg0, mon_zero, one_mul] at this
    exact hu0 this.symm
  set a := ∑ i, α i with ha
  have ha0 : 0 < a := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hα
    exact (Nat.pos_of_ne_zero hi).trans_le (Finset.single_le_sum (f := α) (by simp) (Finset.mem_univ i))
  have haR : (0 : ℝ) < a := by exact_mod_cast ha0
  set J : Finset ι := Finset.univ.filter fun i => α i ≠ 0 with hJ
  have hJne : J.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hα
    exact ⟨i, by simpa [hJ] using hi⟩
  set m := |u 0| with hm
  have hm0 : 0 < m := abs_pos.2 hu0
  set M := ‖fderiv ℝ u 0‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  set ρ : ℝ := a / (a + 1) with hρ
  have hρ1 : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [hρ, div_lt_one (by positivity)]; linarith⟩
  refine ⟨ρ, hρ1, m / 4 / (2 * m) ^ ρ, by positivity, ?_⟩
  have e1 : ∀ᶠ x in 𝓝 (0 : ι → ℝ), m / 2 < |u x| :=
    hu.continuousAt.abs.eventually_const_lt (by change m / 2 < |u 0|; rw [← hm]; linarith)
  have e2 : ∀ᶠ x in 𝓝 (0 : ι → ℝ), |u x| < 2 * m :=
    hu.continuousAt.abs.eventually_lt_const (by change |u 0| < 2 * m; rw [← hm]; linarith)
  have e3 : ∀ᶠ x in 𝓝 (0 : ι → ℝ), ‖fderiv ℝ u x‖ < M :=
    hu.fderiv.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have e4 : ∀ᶠ x in 𝓝 (0 : ι → ℝ), ‖x‖ < min 1 (m / (4 * M)) :=
    continuous_norm.continuousAt.eventually_lt_const (by simp only [norm_zero]; positivity)
  filter_upwards [e1, e2, e3, e4, hu.eventually_analyticAt, hgu.eventuallyEq_nhds]
    with x h1 h2 h3 h4 h5 h6
  have hx1 : ‖x‖ < 1 := h4.trans_le (min_le_left _ _)
  have hx2 : ‖x‖ * M ≤ m / 4 := by
    have := h4.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨i, hi, hmin⟩ := J.exists_min_image (fun i => |x i|) hJne
  have hαi : α i ≠ 0 := by simpa [hJ] using hi
  have hxi (j : ι) : |x j| ≤ ‖x‖ := norm_le_pi_norm x j
  obtain ⟨α', hα'⟩ := exists_eq_single_add hαi
  have hmon : mon α x = x i * mon α' x := by rw [hα', mon_add, mon_single, pow_one]
  -- comparison of the two monomials
  have hPy : |x i| ^ a ≤ |mon α x| := by
    rw [mon, Finset.abs_prod, ha, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    rw [abs_pow]
    by_cases hj : α j = 0
    · simp [hj]
    · exact pow_le_pow_left₀ (abs_nonneg _) (hmin j (by simpa [hJ] using hj)) _
  have hcmp : |mon α x| ^ ρ ≤ |mon α' x| :=
    rpow_le_of_le (abs_nonneg _) (abs_nonneg (x i)) ((hxi i).trans hx1.le)
      (by rw [hmon, abs_mul]) hPy
  -- the partial derivative
  have hline : HasDerivAt (fun t : ℝ => x + t • (Pi.single i 1 : ι → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : ι → ℝ)).const_add x
  have hx0 : x + (0 : ℝ) • (Pi.single i 1 : ι → ℝ) = x := by simp
  have hdm : HasDerivAt (fun t : ℝ => mon α (x + t • (Pi.single i 1 : ι → ℝ)))
      (α i * mon α' x) 0 := by
    have h7 : (fun t : ℝ => mon α (x + t • (Pi.single i 1 : ι → ℝ))) =
        fun t => (x i + t) ^ α i * ∏ j ∈ Finset.univ.erase i, x j ^ α j := by
      funext t
      rw [mon, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp [Finset.ne_of_mem_erase hj]
    have h8 : mon α' x = x i ^ (α i - 1) * ∏ j ∈ Finset.univ.erase i, x j ^ α j := by
      rw [mon, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · rw [hα']; simp
      · refine Finset.prod_congr rfl fun j hj => ?_
        rw [hα']; simp [Finset.ne_of_mem_erase hj]
    rw [h7, h8]
    have h9 := (((hasDerivAt_id (0 : ℝ)).const_add (x i)).pow (α i)).mul_const
      (∏ j ∈ Finset.univ.erase i, x j ^ α j)
    refine h9.congr_deriv ?_
    simp; ring
  have hdu : HasDerivAt (fun t : ℝ => u (x + t • (Pi.single i 1 : ι → ℝ)))
      (fderiv ℝ u x (Pi.single i 1)) 0 := by
    have : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • (Pi.single i 1 : ι → ℝ)) := by
      rw [hx0]; exact h5.differentiableAt.hasFDerivAt
    exact this.comp_hasDerivAt 0 hline
  have hdg : fderiv ℝ g x (Pi.single i 1) =
      α i * mon α' x * u x + mon α x * fderiv ℝ u x (Pi.single i 1) := by
    have hga : AnalyticAt ℝ g x :=
      ((analyticAt_mon α x).mul h5).congr h6.symm
    have h7 : HasDerivAt (fun t : ℝ => g (x + t • (Pi.single i 1 : ι → ℝ)))
        (fderiv ℝ g x (Pi.single i 1)) 0 := by
      have : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (Pi.single i 1 : ι → ℝ)) := by
        rw [hx0]; exact hga.differentiableAt.hasFDerivAt
      exact this.comp_hasDerivAt 0 hline
    have h8 := hdm.mul hdu
    simp only [hx0] at h8
    refine h7.unique (h8.congr_of_eventuallyEq ?_)
    have h9 : Tendsto (fun t : ℝ => x + t • (Pi.single i 1 : ι → ℝ)) (𝓝 0) (𝓝 x) := by
      have h10 := hline.continuousAt.tendsto
      rwa [hx0] at h10
    exact h9.eventually h6
  have hn1 : ‖(Pi.single i 1 : ι → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
  have hlow : m / 4 * |mon α' x| ≤ ‖fderiv ℝ g x‖ := by
    have h7 : |fderiv ℝ g x (Pi.single i 1)| ≤ ‖fderiv ℝ g x‖ := by
      simpa [hn1] using (fderiv ℝ g x).le_opNorm (Pi.single i 1)
    have h8 : |fderiv ℝ u x (Pi.single i 1)| ≤ M := by
      refine le_trans ?_ h3.le
      simpa [hn1] using (fderiv ℝ u x).le_opNorm (Pi.single i 1)
    refine le_trans ?_ h7
    rw [hdg, hmon]
    have h9 : (1 : ℝ) ≤ α i := by exact_mod_cast Nat.pos_of_ne_zero hαi
    have h10 : |x i * mon α' x * fderiv ℝ u x (Pi.single i 1)| ≤ m / 4 * |mon α' x| := by
      rw [abs_mul, abs_mul]
      calc _ = |x i| * |fderiv ℝ u x (Pi.single i 1)| * |mon α' x| := by ring
        _ ≤ ‖x‖ * M * |mon α' x| := by gcongr; exact hxi i
        _ ≤ _ := by gcongr
    have h11 : m / 2 * |mon α' x| ≤ |(α i : ℝ) * mon α' x * u x| := by
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have := mul_le_mul h9 h1.le (by positivity) (by positivity)
      nlinarith [abs_nonneg (mon α' x)]
    have h12 := abs_sub_abs_le_abs_sub ((α i : ℝ) * mon α' x * u x)
      (-(x i * mon α' x * fderiv ℝ u x (Pi.single i 1)))
    rw [abs_neg, sub_neg_eq_add] at h12
    linarith
  have hgx : g x = mon α x * u x := h6.self_of_nhds
  calc m / 4 / (2 * m) ^ ρ * |g x| ^ ρ
      ≤ m / 4 / (2 * m) ^ ρ * (|mon α x| ^ ρ * (2 * m) ^ ρ) := by
        rw [← Real.mul_rpow (abs_nonneg _) (by positivity), hgx, abs_mul]
        gcongr
    _ = m / 4 * |mon α x| ^ ρ := by field_simp
    _ ≤ m / 4 * |mon α' x| := by gcongr
    _ ≤ _ := hlow

end Mono

theorem loj_of_analyticAt [FiniteDimensional ℝ E] {f : E → ℝ} (hf : AnalyticAt ℝ f 0)
    (hf0 : f 0 = 0) : Loj f := by
  set L : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E := (Module.finBasis ℝ E).equivFunL.symm
  refine Loj.of_covers (covers_equiv L) hf hf0 ?_
  rintro _ rfl
  have hg : AnalyticAt ℝ (f ∘ L) 0 := hf.comp_of_eq (L.analyticAt 0) (map_zero L)
  have hg0 : (f ∘ L) 0 = 0 := by simp [hf0]
  by_cases h : f ∘ L =ᶠ[𝓝 0] 0
  · refine ⟨1 / 2, by norm_num, 1, one_pos, ?_⟩
    filter_upwards [h] with x hx
    rw [hx]
    simp
  · obtain ⟨S, hS, hM⟩ := unifAll_fin _ _ hg h
    exact Loj.of_covers hS hg hg0 fun φ hφ => (hM φ hφ).loj (by simp [(hS.1 φ hφ).2, hf0])

end SGF.Lojasiewicz

public section

namespace SGF

open Lojasiewicz

/-- **Lojasiewicz gradient inequality** for a real analytic function on a finite-dimensional normed
space, with the norm of the derivative. -/
theorem exists_mul_rpow_le_norm_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ c > 0, ∀ᶠ x in 𝓝 x₀, c * |f x - f x₀| ^ (1 - θ) ≤ ‖fderiv ℝ f x‖ := by
  have hg : AnalyticAt ℝ (fun y => f (x₀ + y) - f x₀) 0 :=
    (hf.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)).sub analyticAt_const
  obtain ⟨ρ, hρ, c, hc, h⟩ := loj_of_analyticAt hg (by simp)
  refine ⟨1 - ρ, ⟨by linarith [hρ.2], by linarith [hρ.1]⟩, c, hc, ?_⟩
  have ht : Tendsto (fun x => x - x₀) (𝓝 x₀) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
  filter_upwards [ht.eventually h] with x hx
  have h1 : fderiv ℝ (fun y => f (x₀ + y) - f x₀) (x - x₀) = fderiv ℝ f x := by
    rw [fderiv_sub_const, fderiv_comp_add_left, add_sub_cancel]
  rw [h1] at hx
  simpa using hx

/-- **Lojasiewicz gradient inequality** at a point, in terms of the gradient. -/
theorem exists_mul_rpow_le_norm_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ c > 0, ∀ᶠ x in 𝓝 x₀, c * |f x - f x₀| ^ (1 - θ) ≤ ‖gradient f x‖ := by
  obtain ⟨θ, hθ, c, hc, h⟩ := exists_mul_rpow_le_norm_fderiv hf
  exact ⟨θ, hθ, c, hc, h.mono fun x hx => by rwa [TauCeti.norm_gradient_eq_norm_fderiv]⟩

/-- The inequality with common constants on a neighbourhood of a compact set on which `f` is
constant. -/
theorem exists_mul_rpow_le_norm_gradient_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {K : Set E} {e : ℝ}
    (hK : IsCompact K) (hf : ∀ x ∈ K, AnalyticAt ℝ f x) (he : ∀ x ∈ K, f x = e) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ c > 0, ∀ᶠ x in 𝓝ˢ K, c * |f x - e| ^ (1 - θ) ≤ ‖gradient f x‖ := by
  have key : ∀ x₀ ∈ K, ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ c > 0, ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
      |f x - e| ≤ 1 ∧ c * |f x - e| ^ (1 - θ) ≤ ‖gradient f x‖ := by
    intro x₀ hx₀
    obtain ⟨θ, hθ, c, hc, h⟩ := exists_mul_rpow_le_norm_gradient (hf x₀ hx₀)
    rw [he x₀ hx₀] at h
    have h1 : ∀ᶠ x in 𝓝 x₀, |f x - e| < 1 :=
      ((hf x₀ hx₀).continuousAt.sub continuousAt_const).abs.eventually_lt_const
        (by simp [he x₀ hx₀])
    exact ⟨θ, hθ, c, hc, _, h1.and h, fun x hx => ⟨hx.1.le, hx.2⟩⟩
  choose! θ hθ c hc U hU hUi using key
  obtain ⟨T, hKT⟩ := hK.elim_nhds_subcover' (fun x hx => interior (U x))
    fun x hx => interior_mem_nhds.2 (hU x hx)
  obtain ⟨ρ, hρ, c', hc', hu⟩ := exists_uniform (T := (T : Set K)) T.finite_toSet
    (ρ := fun x => 1 - θ x) (c := fun x => c x) (fun x _ => by linarith [(hθ x x.2).1])
    fun x _ => hc x x.2
  refine ⟨1 - ρ, ⟨by linarith [hρ.2], by linarith [hρ.1]⟩, c', hc', ?_⟩
  have hopen : IsOpen (⋃ x ∈ T, interior (U (x : E))) :=
    isOpen_biUnion fun _ _ => isOpen_interior
  filter_upwards [hopen.mem_nhdsSet.2 hKT] with x hx
  simp only [mem_iUnion] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  obtain ⟨h1, h2⟩ := hUi y y.2 x (interior_subset hxy)
  refine le_trans ?_ h2
  rw [sub_sub_cancel]
  refine mul_le_mul (hu y hy).2 ?_ (Real.rpow_nonneg (abs_nonneg _) _) (hc y y.2).le
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg _) h1 (hu y hy).1
    fun _ h0 => absurd h0 hρ.1.ne'

end SGF
