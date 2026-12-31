module

public import Mathlib

/-!
# Derivatives of the logarithm of a parametric integral of exponentials

Used for the term `∫ log S dν` in the energy coefficients of Lemma C.2 (manuscript lines 15715–15720): the
derivatives in `b` of `log ∫ exp(ψ(b,x)) dμ(x)` are bounded by the derivatives of `ψ`, however large `ψ` is.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Nat

namespace SGF.LogJet

/-- Faà di Bruno for `exp ∘ g` -/
lemma abs_iteratedDeriv_exp_le {g : ℝ → ℝ} {β b D : ℝ} {n : ℕ} (hg : ContDiffOn ℝ ∞ g (Ioo (-β) β))
    (hb : b ∈ Ioo (-β) β) (hD : ∀ i, 1 ≤ i → i ≤ n → |iteratedDeriv i g b| ≤ D ^ i) :
    |iteratedDeriv n (fun b => Real.exp (g b)) b| ≤ n ! * Real.exp (g b) * D ^ n := by
  have I : IsOpen (Ioo (-β) β) := isOpen_Ioo
  have h := norm_iteratedFDerivWithin_comp_le (g := Real.exp) (f := g) (n := n) (N := ∞)
    (s := Ioo (-β) β) (t := univ) (x := b) Real.contDiff_exp.contDiffOn hg
    (WithTop.coe_le_coe.2 le_top) uniqueDiffOn_univ I.uniqueDiffOn (mapsTo_univ _ _) hb
    (C := Real.exp (g b)) (D := D) (fun i _ => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le])
    (fun i h1 h2 => by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedDerivWithin_of_isOpen I hb,
        Real.norm_eq_abs]
      exact hD i h1 h2)
  rwa [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedDerivWithin_of_isOpen I hb,
    Real.norm_eq_abs] at h

/-- the size of the derivatives of `log` at `1` up to order `n` -/
@[expose] noncomputable def logC (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) 1‖

lemma logC_nonneg (n : ℕ) : 0 ≤ logC n := Finset.sum_nonneg fun _ _ => norm_nonneg _

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {β K : ℝ}
  {ψ : ℝ → α → ℝ}

/-- `log ∫ exp(ψ(b,x)) dμ(x)` is smooth in `b`, and its derivatives of order `n ≥ 1` are bounded through a bound
`D` for the derivatives of `ψ`, independently of the size of `ψ` -/
theorem log_integral_exp
    (hψ : ∀ᵐ x ∂μ, ContDiffOn ℝ ∞ (fun b => ψ b x) (Ioo (-β) β))
    (hm : ∀ n, ∀ b ∈ Ioo (-β) β, AEStronglyMeasurable
      (fun x => iteratedDeriv n (fun b => Real.exp (ψ b x)) b) μ)
    (hK : ∀ᵐ x ∂μ, ∀ b ∈ Ioo (-β) β, |ψ b x| ≤ K)
    (hD : ∀ n : ℕ, ∃ D, ∀ᵐ x ∂μ, ∀ b ∈ Ioo (-β) β, ∀ i, 1 ≤ i → i ≤ n →
      |iteratedDeriv i (fun b => ψ b x) b| ≤ D ^ i) :
    ContDiffOn ℝ ∞ (fun b => Real.log (∫ x, Real.exp (ψ b x) ∂μ)) (Ioo (-β) β) ∧
    ∀ n, 1 ≤ n → ∀ D, 0 ≤ D → (∀ᵐ x ∂μ, ∀ b ∈ Ioo (-β) β, ∀ i, 1 ≤ i → i ≤ n →
        |iteratedDeriv i (fun b => ψ b x) b| ≤ D ^ i) → ∀ b ∈ Ioo (-β) β,
      |iteratedDeriv n (fun b => Real.log (∫ x, Real.exp (ψ b x) ∂μ)) b| ≤ n ! * logC n * (n ! * D) ^ n := by
  have I : IsOpen (Ioo (-β) β) := isOpen_Ioo
  set F : ℕ → ℝ → α → ℝ := fun n b x => iteratedDeriv n (fun b => Real.exp (ψ b x)) b with hF
  set S : ℝ → ℝ := fun b => ∫ x, Real.exp (ψ b x) ∂μ with hS
  -- the bound for the derivatives of the exponential
  have Fb : ∀ n D, (∀ᵐ x ∂μ, ∀ b ∈ Ioo (-β) β, ∀ i, 1 ≤ i → i ≤ n →
      |iteratedDeriv i (fun b => ψ b x) b| ≤ D ^ i) →
      ∀ᵐ x ∂μ, ∀ b ∈ Ioo (-β) β, |F n b x| ≤ n ! * Real.exp (ψ b x) * D ^ n := by
    intro n D h
    filter_upwards [hψ, h] with x h1 h2 b hb
    exact abs_iteratedDeriv_exp_le h1 hb (h2 b hb)
  have Fu : ∀ n, ∃ B, ∀ᵐ x ∂μ, ∀ b ∈ Ioo (-β) β, ‖F n b x‖ ≤ B := by
    intro n
    obtain ⟨D, h⟩ := hD n
    refine ⟨n ! * Real.exp K * |D| ^ n, ?_⟩
    have h' : ∀ᵐ x ∂μ, ∀ b ∈ Ioo (-β) β, ∀ i, 1 ≤ i → i ≤ n →
        |iteratedDeriv i (fun b => ψ b x) b| ≤ |D| ^ i := by
      filter_upwards [h] with x hx b hb i h1 h2
      exact (hx b hb i h1 h2).trans ((le_abs_self _).trans (abs_pow D i).le)
    filter_upwards [Fb n |D| h', hK] with x hx hk b hb
    rw [Real.norm_eq_abs]
    refine (hx b hb).trans ?_
    gcongr
    exact (le_abs_self _).trans (hk b hb)
  have Fi : ∀ n, ∀ b ∈ Ioo (-β) β, Integrable (F n b) μ := by
    intro n b hb
    obtain ⟨B, h⟩ := Fu n
    exact (integrable_const B).mono' (hm n b hb) (h.mono fun x hx => hx b hb)
  -- differentiation under the integral
  have step : ∀ n, ∀ b ∈ Ioo (-β) β,
      HasDerivAt (fun b => ∫ x, F n b x ∂μ) (∫ x, F (n + 1) b x ∂μ) b := by
    intro n b hb
    obtain ⟨B, h⟩ := Fu (n + 1)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => B) (F := F n)
      (F' := F (n + 1)) (x₀ := b) (I.mem_nhds hb) ?_ (Fi n b hb) (hm (n + 1) b hb) h (integrable_const _) ?_).2
    · filter_upwards [I.mem_nhds hb] with c hc
      exact hm n c hc
    · filter_upwards [hψ] with x hx c hc
      have e : ContDiffOn ℝ ∞ (fun b => Real.exp (ψ b x)) (Ioo (-β) β) := hx.exp
      have d := (e.differentiableOn_iteratedDerivWithin (m := n)
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top n)) I.uniqueDiffOn).differentiableAt (I.mem_nhds hc)
      have ev : iteratedDerivWithin n (fun b => Real.exp (ψ b x)) (Ioo (-β) β)
          =ᶠ[𝓝 c] iteratedDeriv n (fun b => Real.exp (ψ b x)) :=
        (iteratedDerivWithin_of_isOpen I).eventuallyEq_of_mem (I.mem_nhds hc)
      have d' := (d.congr_of_eventuallyEq ev.symm).hasDerivAt
      change HasDerivAt (iteratedDeriv n fun b => Real.exp (ψ b x))
        (iteratedDeriv (n + 1) (fun b => Real.exp (ψ b x)) c) c
      rw [iteratedDeriv_succ]
      exact d'
  have dS : ∀ n, EqOn (iteratedDeriv n S) (fun b => ∫ x, F n b x ∂μ) (Ioo (-β) β) := by
    intro n
    induction n with
    | zero =>
      intro b _
      simp only [iteratedDeriv_zero, hF, hS]
    | succ n ih =>
      intro b hb
      rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (I.mem_nhds hb)).deriv_eq]
      exact (step n b hb).deriv
  have Ss : ContDiffOn ℝ ∞ S (Ioo (-β) β) := by
    refine contDiffOn_of_differentiableOn_deriv fun m _ => ?_
    have h : DifferentiableOn ℝ (iteratedDeriv m S) (Ioo (-β) β) := fun b hb =>
      ((step m b hb).differentiableAt.congr_of_eventuallyEq
        ((dS m).eventuallyEq_of_mem (I.mem_nhds hb))).differentiableWithinAt
    exact h.congr (iteratedDerivWithin_of_isOpen I)
  have Si : ∀ b ∈ Ioo (-β) β, Integrable (fun x => Real.exp (ψ b x)) μ := fun b hb => by
    have h := Fi 0 b hb
    simpa only [hF, iteratedDeriv_zero] using h
  have S0 : ∀ b ∈ Ioo (-β) β, 0 < S b := fun b hb => integral_exp_pos (Si b hb)
  have hs : ContDiffOn ℝ ∞ (fun b => Real.log (S b)) (Ioo (-β) β) :=
    Ss.log fun b hb => (S0 b hb).ne'
  refine ⟨hs, fun n hn D D0 h b hb => ?_⟩
  set g : ℝ → ℝ := fun c => S c / S b with hg
  have gs : ContDiffOn ℝ ∞ g (Ioo (-β) β) := Ss.div_const _
  have gpos : MapsTo g (Ioo (-β) β) (Ioi 0) := fun c hc => div_pos (S0 c hc) (S0 b hb)
  have gb : g b = 1 := div_self (S0 b hb).ne'
  have gD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i g (Ioo (-β) β) b‖ ≤ (n ! * D) ^ i := by
    intro i h1 h2
    have h' : ∀ᵐ x ∂μ, ∀ c ∈ Ioo (-β) β, ∀ j, 1 ≤ j → j ≤ i →
        |iteratedDeriv j (fun b => ψ b x) c| ≤ D ^ j := by
      filter_upwards [h] with x hx c hc j j1 j2
      exact hx c hc j j1 (j2.trans h2)
    have bd : |∫ x, F i b x ∂μ| ≤ i ! * D ^ i * S b := by
      have hb' := (Fb i D h').mono fun x hx => hx b hb
      have e : (i ! : ℝ) * D ^ i * S b = ∫ x, (i ! : ℝ) * D ^ i * Real.exp (ψ b x) ∂μ :=
        (integral_const_mul _ _).symm
      rw [← Real.norm_eq_abs, e]
      refine norm_integral_le_of_norm_le ((Si b hb).const_mul _) (hb'.mono fun x hx => ?_)
      rw [Real.norm_eq_abs]
      exact hx.trans (le_of_eq (by ring))
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedDerivWithin_of_isOpen I hb,
      Real.norm_eq_abs]
    have e : iteratedDeriv i g b = (∫ x, F i b x ∂μ) / S b := by
      have : g = fun c => (S b)⁻¹ * S c := by
        funext c; rw [hg]; exact div_eq_inv_mul _ _
      rw [this, iteratedDeriv_const_mul_field, dS i hb, div_eq_inv_mul]
    rw [e, abs_div, abs_of_pos (S0 b hb), div_le_iff₀ (S0 b hb), mul_pow]
    refine bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg D0 _)) (S0 b hb).le)
    exact_mod_cast (Nat.factorial_le h2).trans (Nat.le_self_pow (by omega) _)
  have comp := norm_iteratedFDerivWithin_comp_le (g := Real.log) (f := g) (n := n) (N := ∞)
    (s := Ioo (-β) β) (t := Ioi 0) (x := b)
    (Real.contDiffOn_log.mono fun x (hx : 0 < x) => by simpa using hx.ne') gs
    (WithTop.coe_le_coe.2 le_top) isOpen_Ioi.uniqueDiffOn I.uniqueDiffOn gpos hb
    (C := logC n) (D := n ! * D) (fun i hi => by
      rw [gb]
      exact Finset.single_le_sum (f := fun i => ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) 1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))) gD
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedDerivWithin_of_isOpen I hb,
    Real.norm_eq_abs] at comp
  have e : (fun c => Real.log (S c)) =ᶠ[𝓝 b] fun c => Real.log (S b) + (Real.log ∘ g) c := by
    filter_upwards [I.mem_nhds hb] with c hc
    rw [Function.comp_apply, hg]
    dsimp only
    rw [Real.log_div (S0 c hc).ne' (S0 b hb).ne']
    ring
  change |iteratedDeriv n (fun c => Real.log (S c)) b| ≤ _
  rw [e.iteratedDeriv_eq, iteratedDeriv_const_add (by omega : 0 < n)]
  exact comp

end SGF.LogJet
