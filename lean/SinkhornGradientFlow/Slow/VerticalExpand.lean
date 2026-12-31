module

public import SinkhornGradientFlow.Slow.Defs
import SinkhornGradientFlow.Slow.VerticalTools
import SinkhornGradientFlow.Slow.GradFlow
import SinkhornGradientFlow.Slow.LambdaR
import SinkhornGradientFlow.Slow.Sharp
import SinkhornGradientFlow.Slow.Rough
import SinkhornGradientFlow.Slow.PolyLog

/-! # Proposition C.11: the last coordinate of the velocity through the coefficients `β` (l. 18024–18046) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

theorem sum_orders_49 {M : Type*} [AddCommMonoid M] (f : Ix J e e' → M) :
    ∑ α ∈ orders J e e' 1 49, f α = ∑ α ∈ orders J e e' 1 48, f α + ∑ α ∈ orders J e e' 49 49, f α := by
  classical
  rw [← Finset.sum_union (Finset.disjoint_left.2 fun α h1 h2 => absurd ((mem_orders.1 h2).1.trans (mem_orders.1 h1).2) (by norm_num))]
  refine Finset.sum_congr (Finset.ext fun α => ?_) fun _ _ => rfl
  simp only [Finset.mem_union, mem_orders]
  omega

/-- the two parts of the index set -/
theorem sum_RA (s : D.Selection) {M : Type*} [AddCommMonoid M] (f : Ix J e e' → M) :
    ∑ γ ∈ orders J e e' 1 48, f γ = ∑ γ ∈ s.idxR, f γ + ∑ γ ∈ s.idxA, f γ := by
  classical
  refine (Finset.sum_filter_add_sum_filter_not (orders J e e' 1 48) (fun α => zPart α ∈ s.sel ∧ 1 ≤ hPart α) f).symm.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, s.mem_idxR]
  · refine Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, s.mem_idxA]

section state
variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space}

/-- the coefficients `β` on all entries of order 1 to 48 -/
def State.bet (Z : State s cs Ccut t Λ) (γ : Ix J e e') : ℝ :=
  -(t ^ 48)⁻¹ * Z.lam γ - ∑ α ∈ orders J e e' 1 48, s.chg α γ * D.bregD t 49 α (Λ.dRaw Z.X)

theorem State.beta_eq (Z : State s cs Ccut t Λ) (γ : s.idxR) : Z.beta γ = Z.bet γ := rfl

theorem State.sum_bet (Z : State s cs Ccut t Λ) (x : Jt J e e') : ∑ γ ∈ orders J e e' 1 48, Z.bet γ * lastCoord (gradient (s.bas γ) x) =
    -(t ^ 48)⁻¹ * ∑ γ ∈ orders J e e' 1 48, Z.lam γ * lastCoord (gradient (s.bas γ) x) - ∑ α ∈ orders J e e' 1 48, D.bregD t 49 α (Λ.dRaw Z.X) * dLast α x := by
  have h1 : ∀ α ∈ orders J e e' 1 48, D.bregD t 49 α (Λ.dRaw Z.X) * dLast α x = ∑ γ ∈ orders J e e' 1 48, s.chg α γ * D.bregD t 49 α (Λ.dRaw Z.X) * lastCoord (gradient (s.bas γ) x) := fun α hα => by
    rw [← lastCoord_gradient_monomialAt, gradient_basis s hα, lastCoord_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by rw [lastCoord_smul]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [State.bet, ← Finset.sum_mul]; ring

end state

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- the last coordinate of the velocity -/
theorem lastV_expansion (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), ∀ᵐ w ∂Λ.P,
    |lastCoord (Z.V w) - (∑ γ ∈ s.idxR, Z.bet γ * dLast γ (Z.X w) + ∑ γ ∈ s.idxA, Z.bet γ * lastCoord (gradient (s.bas γ) (Z.X w)) -
      ∑ α ∈ orders J e e' 49 49, D.bregD t 49 α (Λ.dRaw Z.X) * dLast α (Z.X w))| ≤ cP Ccut t C * t := by
  obtain ⟨C, t₀, t0, h⟩ := gradient_flow s hcs Ccut
  refine ⟨C, t₀, t0, fun t ht ht₁ Λ Z => ?_⟩
  filter_upwards [h t ht ht₁ Λ Z] with w hw
  have hR : ∑ γ ∈ s.idxR, Z.bet γ * dLast γ (Z.X w) = ∑ γ ∈ s.idxR, Z.bet γ * lastCoord (gradient (s.bas γ) (Z.X w)) :=
    Finset.sum_congr rfl fun γ hγ => by rw [lastCoord_gradient_bas_R s hγ]
  have p : (t ^ 48)⁻¹ * t ^ 48 = 1 := inv_mul_cancel₀ (pow_pos ht.1 48).ne'
  have eg : lastCoord (Λ.gradE Z.ε t Z.X w) = ∑ γ ∈ orders J e e' 1 48, Z.lam γ * lastCoord (gradient (s.bas γ) (Z.X w)) +
      t ^ 48 * ∑ α ∈ orders J e e' 1 49, D.bregD t 49 α (Λ.dRaw Z.X) * dLast α (Z.X w) := by
    rw [Space.gradE, Z.sum_lam, lastCoord_add, lastCoord_add, D.lastCoord_gradient_J0 ⟨ht.1, ht₁⟩, zero_add, lastCoord_smul, lastCoord_sum, lastCoord_sum]
    simp only [lastCoord_smul, lastCoord_gradient_monomialAt]
  have h1 := (abs_lastCoord_le _).trans hw
  rw [lastCoord_add, lastCoord_smul, eg] at h1
  rw [hR, ← sum_RA s fun γ => Z.bet γ * lastCoord (gradient (s.bas γ) (Z.X w)), Z.sum_bet]
  rw [sum_orders_49] at h1
  refine (le_of_eq (congrArg _ ?_)).trans h1
  generalize ∑ γ ∈ orders J e e' 1 48, Z.lam γ * lastCoord (gradient (s.bas γ) (Z.X w)) = a
  generalize ∑ α ∈ orders J e e' 1 48, D.bregD t 49 α (Λ.dRaw Z.X) * dLast α (Z.X w) = b
  generalize ∑ α ∈ orders J e e' 49 49, D.bregD t 49 α (Λ.dRaw Z.X) * dLast α (Z.X w) = c
  linear_combination (-(b + c)) * p

/-- the bounds for the coefficients -/
theorem bet_bounds (Ccut K₀ : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), Z.en ≤ K₀ →
    (∀ γ ∈ s.idxR, |Z.bet γ| ≤ cP Ccut t C * (1 + Z.v)) ∧ (∀ γ ∈ s.idxA, |Z.bet γ| * t ^ 4 ≤ cP Ccut t C * (1 + Z.v)) ∧
      ∀ α ∈ orders J e e' 1 49, |D.bregD t 49 α (Λ.dRaw Z.X)| ≤ cP Ccut t C := by
  obtain ⟨C₁, t₁, t10, h1⟩ := sharp s hcs Ccut K₀
  obtain ⟨t₂, t20, t21, h2⟩ := state_ball (s := s) hcs.1 Ccut
  obtain ⟨M, t₃, t30, h3⟩ := state_moments s hcs Ccut
  obtain ⟨M', hM'⟩ := top_bounded (D := D) M
  obtain ⟨A, A0, hA⟩ := chg_bounded s
  set n : ℝ := ((orders J e e' 1 48).card : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨C, C1, hC⟩ : Pl Ccut fun t => |cP Ccut t C₁| + (n * (A * |M'|) + |M'|) := Pl.add ((Pl.self C₁).mono fun t _ => (abs_abs _).le) (Pl.const _)
  refine ⟨C, min (min t₁ t₂) t₃, lt_min (lt_min t10 t20) t30, fun t ht ht₁ Λ Z hen => ?_⟩
  have g1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have g2 := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have g3 := ht.2.trans_le (min_le_right _ _)
  have hL : 0 ≤ EndText.cutL Ccut t := by linarith [(h2 t ⟨ht.1, g2⟩ Λ Z).1]
  have hc := (le_abs_self _).trans (hC t hL)
  have b := (hM' t ⟨ht.1, ht₁⟩ _ (h3 t ⟨ht.1, g3⟩ ht₁ Λ Z).1).2
  have hs := h1 t ⟨ht.1, g1⟩ ht₁ Λ Z hen
  have t1 : t ≤ 1 := (g2.trans_le t21).le
  have v0 := Z.v_nonneg
  have k0 : 0 ≤ n * (A * |M'|) := mul_nonneg n0 (mul_nonneg A0 (abs_nonneg _))
  have m0 := abs_nonneg M'
  have hsum : ∀ γ ∈ orders J e e' 1 48, |∑ α ∈ orders J e e' 1 48, s.chg α γ * D.bregD t 49 α (Λ.dRaw Z.X)| ≤ n * (A * |M'|) := fun γ hγ => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hn, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun α hα => ?_
    rw [abs_mul]
    have hα' : α ∈ orders J e e' 1 49 := mem_orders.2 ⟨(mem_orders.1 hα).1, (mem_orders.1 hα).2.trans (by norm_num)⟩
    exact mul_le_mul (hA α hα γ hγ) ((b α hα').1.trans (le_abs_self _)) (abs_nonneg _) A0
  have p48 := pow_pos ht.1 48
  have tne : t ≠ 0 := ht.1.ne'
  have lamle : ∀ (I : Finset (Ix J e e')), ∀ γ ∈ I, |Z.lam γ| ≤ Z.ln I := fun I γ hγ =>
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun γ => Z.lam γ ^ 2) (fun _ _ => sq_nonneg _) hγ)
  have main : ∀ γ ∈ orders J e e' 1 48, ∀ y : ℝ, |Z.lam γ| ≤ y → |Z.bet γ| ≤ (t ^ 48)⁻¹ * y + n * (A * |M'|) := fun γ hγ y hy => by
    rw [State.bet]
    refine (abs_sub _ _).trans (add_le_add ?_ (hsum γ hγ))
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 p48)]
    exact mul_le_mul_of_nonneg_left hy (inv_pos.2 p48).le
  have cc : |cP Ccut t C₁| * (1 + Z.v) + n * (A * |M'|) ≤ cP Ccut t C * (1 + Z.v) := by
    have h5 : n * (A * |M'|) ≤ n * (A * |M'|) * (1 + Z.v) := le_mul_of_one_le_right k0 (by linarith)
    have h6 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 + Z.v by linarith)
    nlinarith [mul_nonneg m0 (show 0 ≤ 1 + Z.v by linarith)]
  refine ⟨fun γ hγ => ?_, fun γ hγ => ?_, fun α hα => ((b α hα).1.trans (le_abs_self _)).trans (by linarith [abs_nonneg (cP Ccut t C₁)])⟩
  · refine ((main γ (s.mem_idxR.1 hγ).1 _ ((lamle _ γ hγ).trans hs.2.2.1)).trans ?_).trans cc
    refine add_le_add ?_ le_rfl
    rw [show (t ^ 48)⁻¹ * (cP Ccut t C₁ * t ^ 48 * (1 + Z.v)) = cP Ccut t C₁ * (1 + Z.v) by field_simp]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  · have t4 : 0 ≤ t ^ 4 := (pow_pos ht.1 4).le
    refine ((mul_le_mul_of_nonneg_right (main γ (s.mem_idxA.1 hγ).1 _ ((lamle _ γ hγ).trans hs.2.2.2)) t4).trans ?_).trans cc
    rw [add_mul, show (t ^ 48)⁻¹ * (cP Ccut t C₁ * t ^ 44 * (1 + Z.v)) * t ^ 4 = cP Ccut t C₁ * (1 + Z.v) * ((t ^ 48)⁻¹ * t ^ 48) by ring, inv_mul_cancel₀ p48.ne', mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) (mul_le_of_le_one_right k0 (pow_le_one₀ ht.1.le t1))

end SGF.SlowText.Data
