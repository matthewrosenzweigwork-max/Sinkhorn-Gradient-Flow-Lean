module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.PolyLog
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Slow.LambdaR
import SinkhornGradientFlow.Slow.Sharp
import SinkhornGradientFlow.Slow.PolyBounds

/-! # Proposition C.11: tools for the equation of the last coordinate (l. 18026–18047) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the derivative of `∂𝓑_n/∂m_α` along a curve of moments -/
theorem hasDerivAt_bregD_curve (D : Data J e e') (t : ℝ) (n : ℕ) (α : Ix J e e') {m : ℝ → Ix J e e' → ℝ} {m' : Ix J e e' → ℝ} {r : ℝ}
    (h : ∀ β ∈ orders J e e' 1 n, HasDerivAt (fun r => m r β) (m' β) r) :
    HasDerivAt (fun r => D.bregD t n α (m r)) (∑ β ∈ orders J e e' 1 n, D.bregH t n β α (m r) * m' β) r := by
  have h1 := hasDerivAt_eval_curve (I := (orders J e e' 1 n).disjSum (orders J e e' 1 n)) (P := MvPolynomial.pderiv (Sum.inl α) (Mom.EnU _ n)) (fun v hv => by
    have := EnU_vars n v (mem_vars_pderiv hv)
    rcases v with α | α
    · exact Finset.inl_mem_disjSum.2 (mem_orders.2 this)
    · exact Finset.inr_mem_disjSum.2 (mem_orders.2 this)) (x := fun r => D.point t (m r)) (u := Sum.elim m' 0) (r := r) (fun v hv => by
    rcases v with α | α
    · exact (h α (Finset.inl_mem_disjSum.1 hv)).const_add _
    · exact hasDerivAt_const _ _)
  refine (h1.sub_const _).congr_deriv ?_
  rw [Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun β _ => by rw [bregH]

/-- `Q_{d_α}` differs from its value at `δ = 0` by a multiple of the lower moments -/
theorem bregD_lower (D : Data J e e') (R : ℝ) : ∃ C ≥ 0, ∀ t ∈ Ioo 0 D.t₁, ∀ m : Ix J e e' → ℝ, (∀ α ∈ orders J e e' 1 49, |m α| ≤ R) →
    ∀ α ∈ orders J e e' 49 49, |D.bregD t 49 α m - (m α - 2 * D.dF α) / fact α| ≤ C * ∑ β ∈ orders J e e' 1 48, |m β| := by
  classical
  obtain ⟨C₀, hC₀⟩ := top_bounded (D := D) R
  refine ⟨|C₀|, abs_nonneg _, fun t ht m hm α hα => ?_⟩
  have sub48 : ∀ {β : Ix J e e'}, β ∈ orders J e e' 1 48 → β ∈ orders J e e' 1 49 := fun h => mem_orders.2 ⟨(mem_orders.1 h).1, (mem_orders.1 h).2.trans (by norm_num)⟩
  have hα1 : α ∈ orders J e e' 1 49 := mem_orders.2 ⟨le_trans (by norm_num) (mem_orders.1 hα).1, (mem_orders.1 hα).2⟩
  have nα : α ∉ orders J e e' 1 48 := fun h => absurd ((mem_orders.1 hα).1.trans (mem_orders.1 h).2) (by norm_num)
  set mr : ℝ → Ix J e e' → ℝ := fun r β => if β ∈ orders J e e' 1 48 then r * m β else m β with hmr
  set m' : Ix J e e' → ℝ := fun β => if β ∈ orders J e e' 1 48 then m β else 0 with hm'
  have d0 : ∀ β r, HasDerivAt (fun r => mr r β) (m' β) r := fun β r => by
    by_cases h : β ∈ orders J e e' 1 48
    · simp only [hmr, hm', h, ite_true]
      exact ((hasDerivAt_id r).mul_const (m β)).congr_deriv (one_mul _)
    · simp only [hmr, hm', h, ite_false]
      exact hasDerivAt_const r (m β)
  have d1 : ∀ r, HasDerivAt (fun r => D.bregD t 49 α (mr r)) (∑ β ∈ orders J e e' 1 49, D.bregH t 49 β α (mr r) * m' β) r := fun r =>
    D.hasDerivAt_bregD_curve t 49 α fun β _ => d0 β r
  have bd : ∀ r ∈ Ico (0 : ℝ) 1, ‖∑ β ∈ orders J e e' 1 49, D.bregH t 49 β α (mr r) * m' β‖ ≤ |C₀| * ∑ β ∈ orders J e e' 1 48, |m β| := fun r hr => by
    have hb : ∀ β ∈ orders J e e' 1 49, |mr r β| ≤ R := fun β hβ => by
      by_cases h : β ∈ orders J e e' 1 48
      · simp only [hmr, h, ite_true, abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans (hm β hβ)
      · simp only [hmr, h, ite_false]; exact hm β hβ
    have hH := (hC₀ t ht _ hb).2
    rw [Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun β => |C₀| * |m' β|) fun β hβ => ?_).trans ?_
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (((hH β hβ).2 α hα1).trans (le_abs_self _)) (abs_nonneg _)
    · refine (Finset.sum_subset (s₁ := orders J e e' 1 48) (fun β h => sub48 h) fun β _ h => ?_).symm.le.trans (Finset.sum_le_sum fun β hβ => ?_)
      · simp only [hm', h, ite_false, abs_zero, mul_zero]
      · simp only [hm', hβ, ite_true]; exact le_rfl
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun r _ => (d1 r).hasDerivWithinAt) bd
  have e1 : mr 1 = m := funext fun β => by simp only [hmr, one_mul, ite_self]
  have e0 : D.bregD t 49 α (mr 0) = (m α - 2 * D.dF α) / fact α := by
    rw [((q_top ht (m := mr 0) fun β hβ => by simp only [hmr, hβ, ite_true, zero_mul]) α hα).1]
    simp only [hmr, nα, ite_false]
  rwa [e1, e0, Real.norm_eq_abs] at key

section state
variable {s : D.Selection} {cs : ℝ} (hcs : 0 < cs)

/-- the monomials of `(z_*, H)` are integrable -/
theorem Space.integrable_monomial_pos (Λ : D.Space) {H : Λ.Ω → ℝ} (hH : MemLp H 400 Λ.P) {α : Ix J e e'} (hα : Finsupp.degree α ≤ 49) :
    Integrable (fun w => monomialAt α (Λ.pos H w)) Λ.P := by
  simp only [Λ.monomialAt_pos]
  exact Λ.integrable_site_pow hH (fun ij => D.siteVal (zPart α) ij) ((hPart_le α).trans (hα.trans (by norm_num)))

include hcs in
/-- replacing the block position by the site changes the moments and the columns by `𝒫 ‖ζ‖_∞` -/
theorem vertical_shift (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ) (q : ℝ), (∀ᵐ w ∂Λ.P, ‖Z.zeta w‖ ≤ q) →
    (∀ α ∈ orders J e e' 1 49, |Λ.dRaw Z.X α - Λ.dAt Z.H α| ≤ cP Ccut t C * q) ∧
    ∀ᵐ w ∂Λ.P, (∀ α ∈ orders J e e' 1 49, |dLast α (Z.X w) - Λ.col Z.H α w| ≤ cP Ccut t C * q ∧ |dLast α (Z.X w)| ≤ cP Ccut t C ∧ |Λ.col Z.H α w| ≤ cP Ccut t C) ∧
      ∀ γ ∈ s.idxA, |lastCoord (gradient (s.bas γ) (Z.X w))| ≤ cP Ccut t C * q := by
  obtain ⟨t₂, t20, t21, h2⟩ := state_near (s := s) hcs Ccut
  obtain ⟨C₁, C₁1, N₁, hN₁⟩ := monomial_bounds (orders J e e' 1 49)
  obtain ⟨C₂, C₂1, N₂, hN₂⟩ := bas_bounds s (orders J e e' 1 48)
  obtain ⟨C, C1, hC⟩ : Pl Ccut fun t => C₁ * (4 * EndText.cutL Ccut t) ^ N₁ + C₂ * (4 * EndText.cutL Ccut t) ^ N₂ := by pl
  refine ⟨C, t₂, t20, fun t ht Λ Z q hq => ?_⟩
  obtain ⟨L1, ball⟩ := h2 t ht Λ Z
  have hL : 0 ≤ EndText.cutL Ccut t := by linarith
  have hc := (le_abs_self _).trans (hC t hL)
  have Q1 : 0 ≤ C₁ * (4 * EndText.cutL Ccut t) ^ N₁ := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have Q2 : 0 ≤ C₂ * (4 * EndText.cutL Ccut t) ^ N₂ := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have c1 : C₁ * (4 * EndText.cutL Ccut t) ^ N₁ ≤ cP Ccut t C := (le_add_of_nonneg_right Q2).trans hc
  have c2 : C₂ * (4 * EndText.cutL Ccut t) ^ N₂ ≤ cP Ccut t C := (le_add_of_nonneg_left Q1).trans hc
  have hP : 0 ≤ cP Ccut t C := Q1.trans c1
  have hH : MemLp Z.H 400 Λ.P := Z.last.memLp
  refine ⟨fun α hα => ?_, ?_⟩
  · have e1 : Λ.dRaw Z.X α - Λ.dAt Z.H α = ∫ w, (monomialAt α (Z.X w) - monomialAt α (Λ.pos Z.H w)) ∂Λ.P := by
      rw [integral_sub (Z.integrable_comp (continuous_monomialAt α)) (Λ.integrable_monomial_pos hH (mem_orders.1 hα).2), Space.dRaw, Space.dAt, sub_sub_sub_cancel_right]
    rw [e1, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := cP Ccut t C * q) ?_).trans (by simp)
    filter_upwards [ball, hq] with w hb hw
    rw [Real.norm_eq_abs]
    refine ((hN₁ α hα).lip _ (by linarith) _ _ hb.1 hb.2.1).trans ?_
    rw [hb.2.2.1]
    exact mul_le_mul c1 hw (norm_nonneg _) hP
  · filter_upwards [ball, hq] with w hb hw
    refine ⟨fun α hα => ⟨?_, ?_, ?_⟩, fun γ hγ => ?_⟩
    · rw [Space.col, ← lastCoord_gradient_monomialAt, ← lastCoord_gradient_monomialAt, ← lastCoord_sub]
      refine ((abs_lastCoord_le _).trans ((hN₁ α hα).gradLip _ (by linarith) _ _ hb.1 hb.2.1)).trans ?_
      rw [hb.2.2.1]
      exact mul_le_mul c1 hw (norm_nonneg _) hP
    · rw [← lastCoord_gradient_monomialAt]
      exact ((abs_lastCoord_le _).trans ((hN₁ α hα).grad _ (by linarith) _ hb.1)).trans c1
    · rw [Space.col, ← lastCoord_gradient_monomialAt]
      exact ((abs_lastCoord_le _).trans ((hN₁ α hα).grad _ (by linarith) _ hb.2.1)).trans c1
    · have h0 : lastCoord (gradient (s.bas γ) (Λ.pos Z.H w)) = 0 := lastCoord_gradient_bas_A s hγ _ _
      rw [← sub_zero (lastCoord _), ← h0, ← lastCoord_sub]
      refine ((abs_lastCoord_le _).trans ((hN₂ γ (s.mem_idxA.1 hγ).1).gradLip _ (by linarith) _ _ hb.1 hb.2.1)).trans ?_
      rw [hb.2.2.1]
      exact mul_le_mul c2 hw (norm_nonneg _) hP

end state

end SGF.SlowText.Data
