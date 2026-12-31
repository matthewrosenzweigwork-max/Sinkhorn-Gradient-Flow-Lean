module

public import SinkhornGradientFlow.Independent.TargetPrelim

/-! # Lemma `ng:lem:code-target` (line 16596): the functions `f_{a,t}`

For a block law `μ` with density at least `c₀` times the standard Gaussian, the Gram matrix of the monomials
of degree at most `24` with weight `e^{-|x|²}` has an inverse bounded in terms of `c₀` alone. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace SGF.Target

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- the facts used about a block law -/
structure BlockOK (μ : Measure (EuclideanSpace ℝ σ)) (c₀ : ℝ) : Prop where
  lower : ENNReal.ofReal c₀ • stdGaussian (EuclideanSpace ℝ σ) ≤ μ
  int : ∀ m : σ → ℕ, Integrable (mon m) μ
  even : μ.map (fun x => -x) = μ

variable {μ : Measure (EuclideanSpace ℝ σ)} {c₀ : ℝ}

/-- odd monomials integrate to zero -/
lemma BlockOK.odd (H : BlockOK μ c₀) (f : EuclideanSpace ℝ σ → ℝ) (odd : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂μ = 0 := by
  have h1 := integral_map_equiv (MeasurableEquiv.neg (EuclideanSpace ℝ σ)) (μ := μ) f
  have h2 : μ.map (MeasurableEquiv.neg (EuclideanSpace ℝ σ)) = μ := H.even
  rw [h2] at h1
  have h3 : (fun x => f (MeasurableEquiv.neg (EuclideanSpace ℝ σ) x)) = fun x => -f x :=
    funext fun x => odd x
  rw [h3, integral_neg] at h1
  linarith

lemma gram_odd (H : BlockOK μ c₀) (α β : Ex σ) (h : Odd (∑ s, ex α s + ∑ s, ex β s)) : gram μ α β = 0 := by
  refine H.odd _ fun x => ?_
  have w : wt (-x) = wt x := by simp [wt]
  have h' : (-1 : ℝ) ^ (∑ s, ex α s) * (-1) ^ (∑ s, ex β s) = -1 := by
    rw [← pow_add, h.neg_one_pow]
  rw [mon_neg, mon_neg, w]
  linear_combination (mon (ex α) x * mon (ex β) x * wt x) * h'

/-- **the functions `f_{a,t}`**: coefficients bounded by `(c₀ λ)⁻¹`, vanishing in odd degree -/
lemma exists_dual (H : BlockOK μ c₀) (c0 : 0 < c₀) {lam : ℝ} (lam0 : 0 < lam)
    (pd : ∀ v : Ex σ → ℝ, lam * ∑ α, v α ^ 2 ≤ ∫ x, pol v x ^ 2 * wt x ∂stdGaussian (EuclideanSpace ℝ σ))
    (α₀ : Ex σ) (ev : Even (∑ s, ex α₀ s)) :
    ∃ g : Ex σ → ℝ, (∀ α, |g α| ≤ (c₀ * lam)⁻¹) ∧ (∀ α, Odd (∑ s, ex α s) → g α = 0) ∧
      ∀ β, ∫ x, mon (ex β) x * (pol g x * wt x) ∂μ = if β = α₀ then 1 else 0 := by
  classical
  set G : Matrix (Ex σ) (Ex σ) ℝ := Matrix.of fun α β => gram μ α β with hG
  -- the form is bounded below
  have low : ∀ v : Ex σ → ℝ, c₀ * lam * ∑ α, v α ^ 2 ≤ ∑ α, v α * (G.mulVec v) α := by
    intro v
    have f := gram_form H.int v
    have e : ∑ α, v α * (G.mulVec v) α = ∫ x, pol v x ^ 2 * wt x ∂μ := by
      rw [← f.2]
      exact sum_congr rfl fun α _ => by simp [hG, Matrix.mulVec, dotProduct]
    have mono : c₀ * ∫ x, pol v x ^ 2 * wt x ∂stdGaussian (EuclideanSpace ℝ σ)
        ≤ ∫ x, pol v x ^ 2 * wt x ∂μ := by
      have le := integral_mono_measure H.lower
        (.of_forall fun x => mul_nonneg (sq_nonneg (pol v x)) (wt_pos x).le) f.1
      rwa [integral_smul_measure, ENNReal.toReal_ofReal c0.le, smul_eq_mul] at le
    rw [e, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pd v) c0.le).trans mono
  have zero : ∀ v : Ex σ → ℝ, G.mulVec v = 0 → v = 0 := by
    intro v hv
    have h := low v
    rw [hv] at h
    simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h
    have s0 : ∑ α, v α ^ 2 = 0 := by
      refine le_antisymm (nonpos_of_mul_nonpos_right h (mul_pos c0 lam0)) (sum_nonneg fun _ _ => sq_nonneg _)
    funext α
    have := (sum_eq_zero_iff_of_nonneg fun β _ => sq_nonneg (v β)).1 s0 α (Finset.mem_univ α)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have inj : Function.Injective (Matrix.toLin' G) := fun a b h => by
    have : G.mulVec (a - b) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      simpa only [Matrix.toLin'_apply] using h
    exact sub_eq_zero.1 (zero _ this)
  set δ : Ex σ → ℝ := fun β => if β = α₀ then 1 else 0 with hδ
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective.1 inj) δ
  rw [Matrix.toLin'_apply] at hg
  have bound : ∀ α, |g α| ≤ (c₀ * lam)⁻¹ := by
    have k0 : 0 < c₀ * lam := mul_pos c0 lam0
    have h := low g
    rw [hg] at h
    have r : ∑ α, g α * δ α = g α₀ := by
      simp only [hδ, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq' univ α₀, if_pos (Finset.mem_univ _)]
    rw [r] at h
    intro α
    have one : ∀ β, g β ^ 2 ≤ ∑ α, g α ^ 2 := fun β =>
      single_le_sum (fun α _ => sq_nonneg (g α)) (Finset.mem_univ β)
    set s := ∑ α, g α ^ 2 with hs
    have s0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
    set t := √s with ht
    have t2 : t ^ 2 = s := Real.sq_sqrt s0
    have at_ : ∀ β, |g β| ≤ t := fun β => Real.abs_le_sqrt (one β)
    have tt : c₀ * lam * t ^ 2 ≤ t := by
      rw [t2]
      exact h.trans ((le_abs_self _).trans (at_ α₀))
    refine (at_ α).trans ?_
    rcases (Real.sqrt_nonneg s).lt_or_eq with p | z
    · rw [← ht] at p
      rw [← one_div, le_div_iff₀ k0]
      nlinarith
    · rw [ht, ← z]; exact (inv_pos.2 k0).le
  have oddv : ∀ α, Odd (∑ s, ex α s) → g α = 0 := by
    set g' : Ex σ → ℝ := fun α => (-1) ^ (∑ s, ex α s) * g α with hg'
    have : G.mulVec (g - g') = 0 := by
      have e : G.mulVec g' = δ := by
        funext β
        have row : (G.mulVec g') β = (-1) ^ (∑ s, ex β s) * (G.mulVec g) β := by
          simp only [Matrix.mulVec, dotProduct, mul_sum]
          refine sum_congr rfl fun α _ => ?_
          rcases Nat.even_or_odd (∑ s, ex β s + ∑ s, ex α s) with ev' | od
          · have same : (-1 : ℝ) ^ (∑ s, ex α s) = (-1) ^ (∑ s, ex β s) := by
              rcases Nat.even_or_odd (∑ s, ex β s) with b | b
              · rw [b.neg_one_pow, ((Nat.even_add.1 ev').1 b).neg_one_pow]
              · have : Odd (∑ s, ex α s) := by
                  rw [← Nat.not_even_iff_odd] at b ⊢
                  exact fun a => b ((Nat.even_add.1 ev').2 a)
                rw [b.neg_one_pow, this.neg_one_pow]
            rw [hg']; simp only [same]; ring
          · have : G β α = 0 := gram_odd H β α od
            rw [this]; ring
        rw [row, hg]
        by_cases h : β = α₀
        · rw [h, ev.neg_one_pow, one_mul]
        · simp [hδ, h]
      rw [Matrix.mulVec_sub, hg, e, sub_self]
    have eq := congrFun (zero _ this)
    intro α od
    have := eq α
    simp only [Pi.sub_apply, hg', Pi.zero_apply, od.neg_one_pow] at this
    linarith
  refine ⟨g, bound, oddv, fun β => ?_⟩
  have e : ∀ x, mon (ex β) x * (pol g x * wt x) = ∑ α, (mon (ex β) x * mon (ex α) x * wt x) * g α :=
    fun x => by
      rw [pol, sum_mul, mul_sum]
      exact sum_congr rfl fun α _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun α _ => (integrable_term H.int β α).mul_const _]
  have := congrFun hg β
  rw [Matrix.mulVec, dotProduct] at this
  change _ = δ β
  rw [← this]
  exact sum_congr rfl fun α _ => by rw [integral_mul_const]; rfl

/-- bounded: a monomial times the weight -/
lemma bdd_mon_wt (m : σ → ℕ) : ∃ C, ∀ x : EuclideanSpace ℝ σ, |mon m x * wt x| ≤ C := by
  obtain ⟨C, hC⟩ := pow_exp_le (∑ s, m s)
  refine ⟨C, fun x => ?_⟩
  rw [abs_mul, abs_of_pos (wt_pos x)]
  exact (mul_le_mul_of_nonneg_right (abs_mon_le m x) (wt_pos x).le).trans (hC _ (norm_nonneg _))

lemma bdd_pol_wt (g : Ex σ → ℝ) : ∃ C, ∀ x : EuclideanSpace ℝ σ, |pol g x * wt x| ≤ C := by
  choose C hC using fun α : Ex σ => bdd_mon_wt (ex α)
  refine ⟨∑ α, |g α| * C α, fun x => ?_⟩
  rw [pol, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_)
  rw [mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC α x) (abs_nonneg _)

lemma continuous_pol_wt (g : Ex σ → ℝ) : Continuous fun x : EuclideanSpace ℝ σ => pol g x * wt x := by
  unfold pol
  exact (continuous_finsetSum _ fun α _ => continuous_const.mul (continuous_mon _)).mul continuous_wt

/-- an even function when the odd coefficients vanish -/
lemma pol_neg {g : Ex σ → ℝ} (odd : ∀ α, Odd (∑ s, ex α s) → g α = 0) (x : EuclideanSpace ℝ σ) :
    pol g (-x) = pol g x := by
  refine sum_congr rfl fun α _ => ?_
  rcases Nat.even_or_odd (∑ s, ex α s) with e | o
  · rw [mon_neg, e.neg_one_pow, one_mul]
  · rw [odd α o, zero_mul, zero_mul]

end SGF.Target
