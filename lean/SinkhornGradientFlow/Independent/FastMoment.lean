module

public import SinkhornGradientFlow.Independent.MomentExpansionThm

/-! # Lemma `ng:lem:fast` (lines 16787-16795): `J₁` and `J₂` at centred laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set Finset SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.Fast

variable {ι : Type} [Fintype ι]

lemma degree_of_mem {α : ι →₀ ℕ} {n : ℕ} (h : α ∈ ofOrder ι n) : α.degree = n := by
  classical
  unfold ofOrder at h
  rw [mem_finsuppAntidiag] at h
  rw [Finsupp.degree_eq_sum]
  exact h.1

/-- the moments of odd order of a symmetric measure vanish -/
lemma rawMoment_odd {μ : Measure (EuclideanSpace ℝ ι)} (even : μ.map Neg.neg = μ) {β : ι →₀ ℕ}
    (odd : Odd β.degree) : rawMoment μ β = 0 := by
  have h : ∫ y, monomialAt β (-y) ∂μ = rawMoment μ β := by
    have m : AEStronglyMeasurable (monomialAt β) (μ.map Neg.neg) := by
      refine Measurable.aestronglyMeasurable ?_
      unfold monomialAt; fun_prop
    rw [rawMoment]
    conv_rhs => rw [← even, integral_map measurable_neg.aemeasurable m]
  have s : ∀ y : EuclideanSpace ℝ ι, monomialAt β (-y) = -monomialAt β y := by
    intro y
    unfold monomialAt
    have e : ∀ i, (-y) i ^ β i = (-1) ^ β i * y i ^ β i := fun i => by
      rw [PiLp.neg_apply, neg_pow]
    rw [prod_congr rfl fun i _ => e i, prod_mul_distrib, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum,
      odd.neg_one_pow, neg_one_mul]
  simp only [s, integral_neg] at h
  rw [show (∫ y, monomialAt β y ∂μ) = rawMoment μ β from rfl] at h
  linarith

/-- **`J_n` for `n ≤ 2` when the first moments vanish**: only the top term remains -/
lemma momentJ_low (q p : PTwo (EuclideanSpace ℝ ι)) (hq : HasAllMoments q.meas) (hp : HasAllMoments p.meas)
    {n : ℕ} (n1 : 1 ≤ n) (n2 : n ≤ 2) (q1 : ∀ β : ι →₀ ℕ, β.degree = 1 → rawMoment q.meas β = 0)
    (p1 : ∀ β : ι →₀ ℕ, β.degree = 1 → rawMoment p.meas β = 0) (x : EuclideanSpace ℝ ι) :
    momentJ (Mom.EnU ι n) n q.meas p.meas x = ∑ α ∈ ofOrder ι n, (rawMoment q.meas α - rawMoment p.meas α) *
      (genCoeff q.meas α x - genCoeff q.meas α 0) := by
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  have : IsProbabilityMeasure p.meas := (p : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  have mem : n ∈ Finset.Icc 1 49 := Finset.mem_Icc.2 ⟨n1, by omega⟩
  obtain ⟨-, vars, eq, -⟩ := Mom.clause_one ι n mem
  classical
  have self : momentJ (Mom.EnU ι n) n q.meas q.meas x = 0 := by
    unfold Mom.EnU
    rw [Mom.momentJ_En]
    rw [Mom.Jpoly, sub_self, map_zero]
  have h0 := eq q q hq hq x
  rw [self] at h0
  simp only [sub_self, zero_mul, sum_const_zero, zero_add] at h0
  have c : MvPolynomial.eval (Sum.elim (momentPoint q.meas p.meas) x) (Mom.RlU ι n)
      = MvPolynomial.eval (Sum.elim (momentPoint q.meas q.meas) x) (Mom.RlU ι n) := by
    refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
    rcases v with v | i
    · have o := vars v hv
      rcases v with β | β
      · rfl
      · change rawMoment p.meas β = rawMoment q.meas β
        change β.degree < n at o
        rcases Nat.lt_or_ge β.degree 1 with d | d
        · have : β = 0 := (Finsupp.degree_eq_zero_iff β).1 (by omega)
          rw [this, Mom.rawMoment_zero, Mom.rawMoment_zero]
        · have d1 : β.degree = 1 := by omega
          rw [p1 β d1, q1 β d1]
    · rfl
  rw [eq q p hq hp x, c, ← h0, add_zero]

/-- for centred `q` and `|α| = 2`, `A^q_α(x) - A^q_α(0) = x^α / α!` -/
lemma genCoeff_two (q : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure q]
    (q1 : ∀ β : ι →₀ ℕ, β.degree = 1 → rawMoment q β = 0) {α : ι →₀ ℕ} (hα : α.degree = 2)
    (x : EuclideanSpace ℝ ι) :
    genCoeff q α x - genCoeff q α 0 = monomialAt α x / α.prod fun _ k => (k ! : ℝ) := by
  classical
  set F : EuclideanSpace ℝ ι → MvPowerSeries ι ℝ := fun x => fun β => monomialAt β x / β.prod fun _ k => (k ! : ℝ)
    with hF
  set M : MvPowerSeries ι ℝ := fun β => rawMoment q β / β.prod fun _ k => (k ! : ℝ) with hM
  have Fc : ∀ x β, MvPowerSeries.coeff β (F x) = monomialAt β x / β.prod fun _ k => (k ! : ℝ) := fun x β => rfl
  have Mc : ∀ β, MvPowerSeries.coeff β M = rawMoment q β / β.prod fun _ k => (k ! : ℝ) := fun β => rfl
  have M0 : MvPowerSeries.constantCoeff M = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Mc, Mom.rawMoment_zero]
    simp
  have inv1 : ∀ γ : ι →₀ ℕ, γ.degree = 1 → MvPowerSeries.coeff γ M⁻¹ = 0 := by
    intro γ hγ
    have γ0 : γ ≠ 0 := fun c => by rw [c, map_zero] at hγ; exact zero_ne_one hγ
    rw [MvPowerSeries.coeff_inv, if_neg γ0, sum_eq_zero, mul_zero]
    rintro ⟨a, b⟩ hab
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    split
    · rename_i lt
      have a0 : a ≠ 0 := fun c => by
        rw [c, zero_add] at hab
        exact lt.ne hab
      have da : a.degree = 1 := by
        have h1 : a.degree ≠ 0 := fun c => a0 ((Finsupp.degree_eq_zero_iff a).1 c)
        have h2 : a.degree + b.degree = 1 := by rw [← map_add, hab, hγ]
        omega
      change MvPowerSeries.coeff a M * _ = 0
      rw [Mc, q1 a da, zero_div, zero_mul]
    · rfl
  have α0 : α ≠ 0 := fun c => by rw [c, map_zero] at hα; omega
  change MvPowerSeries.coeff α (F x * M⁻¹) - MvPowerSeries.coeff α (F 0 * M⁻¹) = _
  rw [← map_sub, ← sub_mul, MvPowerSeries.coeff_mul]
  have zero0 : monomialAt α (0 : EuclideanSpace ℝ ι) = 0 := by
    have : ∃ i, α i ≠ 0 := by
      by_contra c
      exact α0 (Finsupp.ext fun i => not_not.1 fun h => c ⟨i, h⟩)
    obtain ⟨i, hi⟩ := this
    exact prod_eq_zero (Finset.mem_univ i) (by rw [PiLp.zero_apply, zero_pow hi])
  rw [sum_eq_single (α, 0)]
  · rw [map_sub, Fc, Fc, zero0, zero_div, sub_zero]
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_inv, M0, inv_one, mul_one]
  · rintro ⟨a, b⟩ hab ne
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    have d : a.degree + b.degree = 2 := by rw [← map_add, hab, hα]
    by_cases a0 : a = 0
    · rw [map_sub, Fc, Fc, a0]
      simp [monomialAt]
    · have h1 : a.degree ≠ 0 := fun c => a0 ((Finsupp.degree_eq_zero_iff a).1 c)
      have b0 : b ≠ 0 := fun c => by
        have : a = α := by rw [c] at hab; simpa using hab
        exact ne (by rw [this, c])
      have h2 : b.degree ≠ 0 := fun c => b0 ((Finsupp.degree_eq_zero_iff b).1 c)
      rw [inv1 b (by omega), mul_zero]
  · intro h
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (add_zero α)) h

/-- `Σ_{|α|=2} x^α y^α / α! = (x · y)² / 2` -/
lemma sum_two (x y : EuclideanSpace ℝ ι) :
    ∑ α ∈ ofOrder ι 2, monomialAt α y * (monomialAt α x / α.prod fun _ k => (k ! : ℝ)) = ⟪x, y⟫ ^ 2 / 2 := by
  classical
  have e : ⟪x, y⟫ = ∑ i, x i * y i := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by
      change y i * x i = _
      ring
  rw [e, Finset.sum_pow_eq_sum_piAntidiag, sum_div]
  refine sum_nbij' (fun α => ⇑α) (fun k => Finsupp.equivFunOnFinite.symm k) (fun α hα => ?_) (fun k hk => ?_)
    (fun α _ => by simp) (fun k _ => by simp) fun α hα => ?_
  · rw [ofOrder, mem_finsuppAntidiag] at hα
    rw [Finset.mem_piAntidiag]
    exact ⟨hα.1, fun i _ => Finset.mem_univ i⟩
  · rw [Finset.mem_piAntidiag] at hk
    rw [ofOrder, mem_finsuppAntidiag]
    exact ⟨by simpa using hk.1, Finset.subset_univ _⟩
  · rw [ofOrder, mem_finsuppAntidiag] at hα
    have spec := Nat.multinomial_spec Finset.univ (⇑α)
    rw [hα.1] at spec
    have fac : (α.prod fun _ k => (k ! : ℝ)) = ∏ i, ((α i)! : ℝ) :=
      Finsupp.prod_fintype _ _ fun _ => by simp
    have pos : (0 : ℝ) < ∏ i, ((α i)! : ℝ) := prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
    have m : (Nat.multinomial Finset.univ (⇑α) : ℝ) = 2 / ∏ i, ((α i)! : ℝ) := by
      rw [eq_div_iff pos.ne', mul_comm]
      exact_mod_cast spec
    rw [fac, m]
    simp only [monomialAt, mul_pow, prod_mul_distrib]
    ring

/-- **`J₂(x) = (∫ (x·y)² dq - ∫ (x·y)² dp) / 2`** for centred laws -/
lemma momentJ_two (q p : PTwo (EuclideanSpace ℝ ι)) (hq : HasAllMoments q.meas) (hp : HasAllMoments p.meas)
    (q1 : ∀ β : ι →₀ ℕ, β.degree = 1 → rawMoment q.meas β = 0)
    (p1 : ∀ β : ι →₀ ℕ, β.degree = 1 → rawMoment p.meas β = 0)
    (iq : ∀ α : ι →₀ ℕ, Integrable (monomialAt α) q.meas) (ip : ∀ α : ι →₀ ℕ, Integrable (monomialAt α) p.meas)
    (x : EuclideanSpace ℝ ι) :
    momentJ (Mom.EnU ι 2) 2 q.meas p.meas x = (∫ y, ⟪x, y⟫ ^ 2 ∂q.meas) / 2 - (∫ y, ⟪x, y⟫ ^ 2 ∂p.meas) / 2 := by
  classical
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  have key : ∀ μ : Measure (EuclideanSpace ℝ ι), (∀ α : ι →₀ ℕ, Integrable (monomialAt α) μ) →
      ∑ α ∈ ofOrder ι 2, rawMoment μ α * (monomialAt α x / α.prod fun _ k => (k ! : ℝ))
        = (∫ y, ⟪x, y⟫ ^ 2 ∂μ) / 2 := by
    intro μ iμ
    rw [← integral_div]
    simp only [← sum_two x, rawMoment, ← integral_mul_const]
    exact (integral_finsetSum _ fun α _ => (iμ α).mul_const _).symm
  rw [momentJ_low q p hq hp (by norm_num) le_rfl q1 p1, ← key q.meas iq, ← key p.meas ip, ← sum_sub_distrib]
  refine sum_congr rfl fun α hα => ?_
  have deg : α.degree = 2 := by
    rw [ofOrder, mem_finsuppAntidiag] at hα
    rw [Finsupp.degree_eq_sum]
    exact hα.1
  rw [genCoeff_two q.meas q1 deg, sub_mul]

end SGF.Fast
