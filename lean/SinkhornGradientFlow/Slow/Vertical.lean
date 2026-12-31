module

public import SinkhornGradientFlow.Slow.Defs
import SinkhornGradientFlow.Slow.VerticalTools
public import SinkhornGradientFlow.Slow.VerticalExpand
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Slow.LambdaR
import SinkhornGradientFlow.Slow.Rough
import SinkhornGradientFlow.Slow.PolyLog

/-! # Proposition C.11: the equation for the last coordinate, (ng:eq:vertical) (l. 18026–18058) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

/-- a sum of products, each at most `K` -/
theorem abs_sum_le_card {A : Type*} (I : Finset A) {f : A → ℝ} {K : ℝ} (h : ∀ γ ∈ I, |f γ| ≤ K) : |∑ γ ∈ I, f γ| ≤ I.card * K := by
  rw [← nsmul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)

/-- the algebra at one label: `β`, columns at the position (`x`) and at the site (`y`), coefficients of order 49 (`Q`) and their
approximation (`c`); `p` is a factor `𝒫`, `T = t^{1/2}` -/
theorem vertical_algebra {A : Type*} (R B E : Finset A) (b x y z Q c : A → ℝ) {V p T v t t4 : ℝ} (p1 : 1 ≤ p) (T0 : 0 ≤ T) (T1 : T ≤ 1) (v0 : 0 ≤ v) (t00 : 0 ≤ t) (tT : t ≤ T) (t0 : 0 ≤ t4) (t41 : t4 ≤ 1)
    (hV : |V - (∑ γ ∈ R, b γ * x γ + ∑ γ ∈ B, b γ * z γ - ∑ α ∈ E, Q α * x α)| ≤ p * t)
    (hbR : ∀ γ ∈ R, |b γ| ≤ p * (1 + v)) (hbB : ∀ γ ∈ B, |b γ| * t4 ≤ p * (1 + v)) (hQ : ∀ α ∈ E, |Q α| ≤ p)
    (hR : ∀ γ ∈ R, |x γ - y γ| ≤ p * (p * (t4 * T)) ∧ |x γ| ≤ p) (hB : ∀ γ ∈ B, |z γ| ≤ p * (p * (t4 * T)))
    (hE : ∀ α ∈ E, |x α - y α| ≤ p * (p * (t4 * T)) ∧ |x α| ≤ p ∧ |y α| ≤ p) (hc : ∀ α ∈ E, |Q α + c α| ≤ 2 * p ^ 2 * T) :
    |V - ∑ α ∈ E, c α * y α - ∑ γ ∈ R, b γ * y γ| ≤ (1 + R.card + B.card + 3 * E.card) * p ^ 3 * T * (1 + v) ∧
    |V| ≤ (1 + R.card + B.card + 3 * E.card) * p ^ 3 * (1 + v) := by
  have p0 : 0 ≤ p := zero_le_one.trans p1
  have p2 : 1 ≤ p ^ 2 := one_le_pow₀ p1
  have p3 : p ≤ p ^ 3 := le_self_pow₀ p1 (by norm_num)
  have p23 : p ^ 2 ≤ p ^ 3 := pow_le_pow_right₀ p1 (by norm_num)
  have v1 : 1 ≤ 1 + v := by linarith
  have T4 : t4 * T ≤ T := mul_le_of_le_one_left T0 t41
  have g0 : 0 ≤ p ^ 3 * T := mul_nonneg (pow_nonneg p0 _) T0
  have s1 : |∑ γ ∈ R, b γ * (x γ - y γ)| ≤ R.card * (p ^ 3 * T * (1 + v)) := abs_sum_le_card R fun γ hγ => by
    rw [abs_mul]
    calc |b γ| * |x γ - y γ| ≤ p * (1 + v) * (p * (p * T)) :=
          mul_le_mul (hbR γ hγ) ((hR γ hγ).1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left T4 p0) p0)) (abs_nonneg _) (mul_nonneg p0 (by linarith))
      _ = _ := by ring
  have s2 : |∑ γ ∈ B, b γ * z γ| ≤ B.card * (p ^ 3 * T * (1 + v)) := abs_sum_le_card B fun γ hγ => by
    rw [abs_mul]
    calc |b γ| * |z γ| ≤ |b γ| * (p * (p * (t4 * T))) := mul_le_mul_of_nonneg_left (hB γ hγ) (abs_nonneg _)
      _ = |b γ| * t4 * (p * (p * T)) := by ring
      _ ≤ p * (1 + v) * (p * (p * T)) := mul_le_mul_of_nonneg_right (hbB γ hγ) (mul_nonneg p0 (mul_nonneg p0 T0))
      _ = _ := by ring
  have s3 : |∑ α ∈ E, (Q α * x α + c α * y α)| ≤ E.card * (3 * (p ^ 3 * T)) := abs_sum_le_card E fun α hα => by
    rw [show Q α * x α + c α * y α = Q α * (x α - y α) + (Q α + c α) * y α by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ p * (p * (p * T)) + 2 * p ^ 2 * T * p :=
          add_le_add (mul_le_mul (hQ α hα) ((hE α hα).1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left T4 p0) p0)) (abs_nonneg _) p0)
            (mul_le_mul (hc α hα) (hE α hα).2.2 (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg p)) T0))
      _ = _ := by ring
  have hR0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  have h0 : p * t ≤ p ^ 3 * T * (1 + v) := (mul_le_mul p3 tT t00 (pow_nonneg p0 _)).trans (le_mul_of_one_le_right g0 v1)
  have gv : p ^ 3 * T ≤ p ^ 3 * T * (1 + v) := le_mul_of_one_le_right g0 v1
  refine ⟨?_, ?_⟩
  · have e : V - ∑ α ∈ E, c α * y α - ∑ γ ∈ R, b γ * y γ = (V - (∑ γ ∈ R, b γ * x γ + ∑ γ ∈ B, b γ * z γ - ∑ α ∈ E, Q α * x α)) +
        ∑ γ ∈ R, b γ * (x γ - y γ) + ∑ γ ∈ B, b γ * z γ - ∑ α ∈ E, (Q α * x α + c α * y α) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have a1 := abs_add_le (V - (∑ γ ∈ R, b γ * x γ + ∑ γ ∈ B, b γ * z γ - ∑ α ∈ E, Q α * x α) + ∑ γ ∈ R, b γ * (x γ - y γ)) (∑ γ ∈ B, b γ * z γ)
    have a2 := abs_add_le (V - (∑ γ ∈ R, b γ * x γ + ∑ γ ∈ B, b γ * z γ - ∑ α ∈ E, Q α * x α)) (∑ γ ∈ R, b γ * (x γ - y γ))
    have a3 : (E.card : ℝ) * (3 * (p ^ 3 * T)) ≤ E.card * (3 * (p ^ 3 * T * (1 + v))) := mul_le_mul_of_nonneg_left (by linarith) hE0
    linarith
  · have q0 : 0 ≤ p ^ 3 := pow_nonneg p0 _
    have r1 : |∑ γ ∈ R, b γ * x γ| ≤ R.card * (p ^ 3 * (1 + v)) := abs_sum_le_card R fun γ hγ => by
      rw [abs_mul]
      calc |b γ| * |x γ| ≤ p * (1 + v) * p := mul_le_mul (hbR γ hγ) (hR γ hγ).2 (abs_nonneg _) (mul_nonneg p0 (by linarith))
        _ = p ^ 2 * (1 + v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right p23 (by linarith)
    have w0 : 0 ≤ p ^ 3 * (1 + v) := mul_nonneg q0 (by linarith)
    have wT : p ^ 3 * T * (1 + v) ≤ p ^ 3 * (1 + v) := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right q0 T1) (by linarith)
    have r2 := s2.trans (mul_le_mul_of_nonneg_left wT hB0)
    have r3 : |∑ α ∈ E, Q α * x α| ≤ E.card * (p ^ 3 * (1 + v)) := abs_sum_le_card E fun α hα => by
      rw [abs_mul]
      calc |Q α| * |x α| ≤ p * p := mul_le_mul (hQ α hα) (hE α hα).2.1 (abs_nonneg _) p0
        _ = p ^ 2 := by ring
        _ ≤ p ^ 3 := p23
        _ ≤ _ := le_mul_of_one_le_right q0 v1
    have e : V = (V - (∑ γ ∈ R, b γ * x γ + ∑ γ ∈ B, b γ * z γ - ∑ α ∈ E, Q α * x α)) + ∑ γ ∈ R, b γ * x γ + ∑ γ ∈ B, b γ * z γ - ∑ α ∈ E, Q α * x α := by ring
    have a0 := abs_sub (V - (∑ γ ∈ R, b γ * x γ + ∑ γ ∈ B, b γ * z γ - ∑ α ∈ E, Q α * x α) + ∑ γ ∈ R, b γ * x γ + ∑ γ ∈ B, b γ * z γ) (∑ α ∈ E, Q α * x α)
    have a1 := abs_add_le (V - (∑ γ ∈ R, b γ * x γ + ∑ γ ∈ B, b γ * z γ - ∑ α ∈ E, Q α * x α) + ∑ γ ∈ R, b γ * x γ) (∑ γ ∈ B, b γ * z γ)
    have a2 := abs_add_le (V - (∑ γ ∈ R, b γ * x γ + ∑ γ ∈ B, b γ * z γ - ∑ α ∈ E, Q α * x α)) (∑ γ ∈ R, b γ * x γ)
    rw [← e] at a0
    have a3 : (E.card : ℝ) * (p ^ 3 * (1 + v)) ≤ 3 * E.card * (p ^ 3 * (1 + v)) := by nlinarith [mul_nonneg hE0 w0]
    have a4 := h0.trans wT
    linarith

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

omit [NeZero J] in
theorem one_le_fact (α : Ix J e e') : 1 ≤ fact α := by
  rw [fact, Finsupp.prod]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (α i).factorial_ne_zero)

include hcs

/-- the raw lower moments are of size `t^{1/2}` -/
theorem dRaw_small (Ccut K₀ : ℝ) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ), Z.en ≤ K₀ →
    ∀ α ∈ orders J e e' 1 48, |Λ.dRaw Z.X α| ≤ C * t ^ (1 / 2 : ℝ) := by
  obtain ⟨_, C₁, t₁, _, t10, h1⟩ := rough s hcs Ccut K₀
  obtain ⟨A, A0, hA⟩ := chg_bounded s
  refine ⟨(orders J e e' 1 48).card * (A * |C₁|), t₁, mul_nonneg (Nat.cast_nonneg _) (mul_nonneg A0 (abs_nonneg _)), t10, fun t ht ht₁ Λ Z hen α hα => ?_⟩
  rw [Z.dRaw_eq α hα, mul_assoc]
  refine abs_sum_le_card _ fun γ hγ => ?_
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (hA α hα γ hγ) ((((h1 t ht ht₁ Λ Z).2.2 hen).2.2 γ hγ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht.1.le _))) (abs_nonneg _) A0

omit [NeZero J] hcs in
theorem mem_48_49 {α : Ix J e e'} (h : α ∈ orders J e e' 1 48) : α ∈ orders J e e' 1 49 := mem_orders.2 ⟨(mem_orders.1 h).1, (mem_orders.1 h).2.trans (by norm_num)⟩

omit [NeZero J] hcs in
theorem mem_top_49 {α : Ix J e e'} (h : α ∈ orders J e e' 49 49) : α ∈ orders J e e' 1 49 := mem_orders.2 ⟨le_trans (by norm_num) (mem_orders.1 h).1, (mem_orders.1 h).2⟩

omit [NeZero J] hcs in
/-- one factor `𝒫` for finitely many -/
theorem common_factor (l : List ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ Ccut t : ℝ, 0 ≤ EndText.cutL Ccut t → 1 ≤ cP Ccut t C ∧ ∀ x ∈ l, cP Ccut t x ≤ cP Ccut t C ∧ x ≤ cP Ccut t C := by
  have key : ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ l, x ≤ C := by
    induction l with
    | nil => exact ⟨1, le_rfl, fun x hx => absurd hx List.not_mem_nil⟩
    | cons y l ih =>
      obtain ⟨C, C1, hC⟩ := ih
      refine ⟨max y C, C1.trans (le_max_right _ _), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | h
      · exact le_max_left _ _
      · exact (hC x h).trans (le_max_right _ _)
  obtain ⟨C, C1, hC⟩ := key
  have C0 : 0 ≤ C := zero_le_one.trans C1
  exact ⟨C, C1, fun Ccut t hL => ⟨C1.trans (le_cP hL C0), fun x hx => ⟨cP_mono hL (hC x hx) C0, (hC x hx).trans (le_cP hL C0)⟩⟩⟩

omit hcs in
/-- the coefficients of order 49 and the lower moments at `(z_*, H)` -/
theorem top_coefficients {Ccut t : ℝ} {Λ : D.Space} (Z : State s cs Ccut t Λ) {p T q C₅ C₈ : ℝ} (p1 : 1 ≤ p) (T0 : 0 ≤ T) (qT : q ≤ p * T) (C80 : 0 ≤ C₈) (l5 : C₅ ≤ p)
    (l8 : C₈ * ((orders J e e' 1 48).card * C₅) ≤ p)
    (m1 : ∀ α ∈ orders J e e' 1 49, |Λ.dRaw Z.X α - Λ.dAt Z.H α| ≤ p * q) (d5 : ∀ α ∈ orders J e e' 1 48, |Λ.dRaw Z.X α| ≤ C₅ * T)
    (d8 : ∀ α ∈ orders J e e' 49 49, |D.bregD t 49 α (Λ.dRaw Z.X) - (Λ.dRaw Z.X α - 2 * D.dF α) / fact α| ≤ C₈ * ∑ β ∈ orders J e e' 1 48, |Λ.dRaw Z.X β|) :
    (∀ α ∈ orders J e e' 49 49, |D.bregD t 49 α (Λ.dRaw Z.X) + (2 * D.dF α - Λ.dAt Z.H α) / fact α| ≤ 2 * p ^ 2 * T) ∧
    ∀ γ ∈ orders J e e' 1 48, |Λ.dAt Z.H γ| ≤ 2 * p ^ 2 * T := by
  have p0 : 0 ≤ p := zero_le_one.trans p1
  have pT : 0 ≤ p * T := mul_nonneg p0 T0
  have fin : p * T + p * (p * T) ≤ 2 * p ^ 2 * T := by
    have : p * T ≤ p * (p * T) := le_mul_of_one_le_left pT p1
    calc _ ≤ p * (p * T) + p * (p * T) := add_le_add this le_rfl
      _ = _ := by ring
  refine ⟨fun α hα => ?_, fun γ hγ => ?_⟩
  · have x1 : |D.bregD t 49 α (Λ.dRaw Z.X) - (Λ.dRaw Z.X α - 2 * D.dF α) / fact α| ≤ p * T := by
      refine (d8 α hα).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ d5) C80).trans ?_)
      rw [nsmul_eq_mul]
      calc _ = C₈ * ((orders J e e' 1 48).card * C₅) * T := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right l8 T0
    have x2 : |(Λ.dRaw Z.X α - Λ.dAt Z.H α) / fact α| ≤ p * (p * T) := by
      have f := one_le_fact α
      rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos f)]
      exact (div_le_self (abs_nonneg _) f).trans ((m1 α (mem_top_49 hα)).trans (mul_le_mul_of_nonneg_left qT p0))
    calc _ = |(D.bregD t 49 α (Λ.dRaw Z.X) - (Λ.dRaw Z.X α - 2 * D.dF α) / fact α) + (Λ.dRaw Z.X α - Λ.dAt Z.H α) / fact α| := by congr 1; ring
      _ ≤ p * T + p * (p * T) := (abs_add_le _ _).trans (add_le_add x1 x2)
      _ ≤ _ := fin
  · calc |Λ.dAt Z.H γ| = |Λ.dRaw Z.X γ - (Λ.dRaw Z.X γ - Λ.dAt Z.H γ)| := by rw [sub_sub_cancel]
      _ ≤ p * T + p * (p * T) := (abs_sub _ _).trans (add_le_add ((d5 γ hγ).trans (mul_le_mul_of_nonneg_right l5 T0)) ((m1 γ (mem_48_49 hγ)).trans (mul_le_mul_of_nonneg_left qT p0)))
      _ ≤ _ := fin

omit [NeZero J] hcs in
/-- the powers of `t` in the estimates -/
theorem half_power {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) : 0 ≤ t ^ (1 / 2 : ℝ) ∧ t ^ (1 / 2 : ℝ) ≤ 1 ∧ t ≤ t ^ (1 / 2 : ℝ) ∧ t ^ (9 / 2 : ℝ) = t ^ 4 * t ^ (1 / 2 : ℝ) := by
  refine ⟨Real.rpow_nonneg t0.le _, Real.rpow_le_one t0.le t1 (by norm_num), ?_, ?_⟩
  · calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge t0 t1 (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_add t0]; norm_num

/-- all bounds with one factor `𝒫` -/
theorem vertical_data (Ccut K₀ C₁ : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    Z.en ≤ K₀ → (∀ᵐ w ∂Λ.P, ‖Z.zeta w‖ ≤ cP Ccut t C₁ * t ^ (9 / 2 : ℝ)) → 0 ≤ EndText.cutL Ccut t ∧ 1 ≤ cP Ccut t C ∧
      ((∀ γ ∈ s.idxR, |Z.bet γ| ≤ cP Ccut t C * (1 + Z.v)) ∧ (∀ γ ∈ s.idxA, |Z.bet γ| * t ^ 4 ≤ cP Ccut t C * (1 + Z.v)) ∧ ∀ α ∈ orders J e e' 1 49, |D.bregD t 49 α (Λ.dRaw Z.X)| ≤ cP Ccut t C) ∧
      ((∀ α ∈ orders J e e' 49 49, |D.bregD t 49 α (Λ.dRaw Z.X) + (2 * D.dF α - Λ.dAt Z.H α) / fact α| ≤ 2 * cP Ccut t C ^ 2 * t ^ (1 / 2 : ℝ)) ∧
        ∀ γ ∈ orders J e e' 1 48, |Λ.dAt Z.H γ| ≤ 2 * cP Ccut t C ^ 2 * t ^ (1 / 2 : ℝ)) ∧
      ∀ᵐ w ∂Λ.P, ((∀ α ∈ orders J e e' 1 49, |dLast α (Z.X w) - Λ.col Z.H α w| ≤ cP Ccut t C * (cP Ccut t C * (t ^ 4 * t ^ (1 / 2 : ℝ))) ∧ |dLast α (Z.X w)| ≤ cP Ccut t C ∧ |Λ.col Z.H α w| ≤ cP Ccut t C) ∧
        ∀ γ ∈ s.idxA, |lastCoord (gradient (s.bas γ) (Z.X w))| ≤ cP Ccut t C * (cP Ccut t C * (t ^ 4 * t ^ (1 / 2 : ℝ)))) ∧
        |lastCoord (Z.V w) - (∑ γ ∈ s.idxR, Z.bet γ * dLast γ (Z.X w) + ∑ γ ∈ s.idxA, Z.bet γ * lastCoord (gradient (s.bas γ) (Z.X w)) -
          ∑ α ∈ orders J e e' 49 49, D.bregD t 49 α (Λ.dRaw Z.X) * dLast α (Z.X w))| ≤ cP Ccut t C * t := by
  obtain ⟨C₂, t₂, t20, h2⟩ := vertical_shift (s := s) hcs.1 Ccut
  obtain ⟨C₃, t₃, t30, h3⟩ := lastV_expansion s hcs Ccut
  obtain ⟨C₄, t₄, t40, h4⟩ := bet_bounds s hcs Ccut K₀
  obtain ⟨C₅, t₅, C50, t50, h5⟩ := dRaw_small s hcs Ccut K₀
  obtain ⟨M, t₆, t60, h6⟩ := state_moments s hcs Ccut
  obtain ⟨t₇, t70, t71, h7⟩ := state_ball (s := s) hcs.1 Ccut
  obtain ⟨C₈, C80, h8⟩ := D.bregD_lower M
  obtain ⟨C, C1, hC⟩ := common_factor [C₁, C₂, C₃, C₄, C₅, C₈ * ((orders J e e' 1 48).card * C₅)]
  refine ⟨C, min (min (min t₂ t₃) (min t₄ t₅)) (min t₆ t₇), lt_min (lt_min (lt_min t20 t30) (lt_min t40 t50)) (lt_min t60 t70), (min_le_right _ _).trans ((min_le_right _ _).trans t71), fun t ht ht₁ Λ Z hen hz => ?_⟩
  have g2 := ht.2.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have g3 := ht.2.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have g4 := ht.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g5 := ht.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have g6 := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have g7 := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hL : 0 ≤ EndText.cutL Ccut t := by linarith [(h7 t ⟨ht.1, g7⟩ Λ Z).1]
  have t1 : t ≤ 1 := (g7.trans_le t71).le
  obtain ⟨p1, hp⟩ := hC Ccut t hL
  have l1 := (hp C₁ (by simp)).1
  have l2 := (hp C₂ (by simp)).1
  have l3 := (hp C₃ (by simp)).1
  have l4 := (hp C₄ (by simp)).1
  have l5 := (hp C₅ (by simp)).2
  have l8 := (hp (C₈ * ((orders J e e' 1 48).card * C₅)) (by simp)).2
  obtain ⟨T0, T1, tT, t4⟩ := half_power ht.1 t1
  have f0 : 0 ≤ t ^ 4 := pow_nonneg ht.1.le _
  have f1 : t ^ 4 ≤ 1 := pow_le_one₀ ht.1.le t1
  have v1 : 0 ≤ 1 + Z.v := by linarith [Z.v_nonneg]
  have b := h4 t ⟨ht.1, g4⟩ ht₁ Λ Z hen
  have d5 := h5 t ⟨ht.1, g5⟩ ht₁ Λ Z hen
  have d8 := h8 t ⟨ht.1, ht₁⟩ _ (h6 t ⟨ht.1, g6⟩ ht₁ Λ Z).1
  have e3 := h3 t ⟨ht.1, g3⟩ ht₁ Λ Z
  rw [t4] at hz
  generalize cP Ccut t C = p at p1 l1 l2 l3 l4 l5 l8 ⊢
  generalize t ^ (1 / 2 : ℝ) = T at T0 T1 tT hz d5 ⊢
  have p0 : 0 ≤ p := zero_le_one.trans p1
  have q0 : 0 ≤ p * (t ^ 4 * T) := mul_nonneg p0 (mul_nonneg f0 T0)
  have hz' : ∀ᵐ w ∂Λ.P, ‖Z.zeta w‖ ≤ p * (t ^ 4 * T) := hz.mono fun w hw => hw.trans (mul_le_mul_of_nonneg_right l1 (mul_nonneg f0 T0))
  obtain ⟨m1, s1⟩ := h2 t ⟨ht.1, g2⟩ Λ Z _ hz'
  have hi := mul_le_mul_of_nonneg_right l2 q0
  refine ⟨hL, p1, ⟨fun γ hγ => (b.1 γ hγ).trans (mul_le_mul_of_nonneg_right l4 v1), fun γ hγ => (b.2.1 γ hγ).trans (mul_le_mul_of_nonneg_right l4 v1), fun α hα => (b.2.2 α hα).trans l4⟩,
    top_coefficients s Z p1 T0 (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left T0 f1) p0) C80 l5 l8 (fun α hα => (m1 α hα).trans hi) d5 d8, ?_⟩
  filter_upwards [s1, e3] with w hw hx
  exact ⟨⟨fun α hα => ⟨(hw.1 α hα).1.trans hi, (hw.1 α hα).2.1.trans l2, (hw.1 α hα).2.2.trans l2⟩, fun γ hγ => (hw.2 γ hγ).trans hi⟩, hx.trans (mul_le_mul_of_nonneg_right l3 ht.1.le)⟩

/-- **l. 18026–18052 and 18056–18058, (ng:eq:vertical)**, with the bounds of l. 18056 -/
theorem vertical (Ccut K₀ C₁ : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    Z.en ≤ K₀ → (∀ᵐ w ∂Λ.P, ‖Z.zeta w‖ ≤ cP Ccut t C₁ * t ^ (9 / 2 : ℝ)) →
      (∀ᵐ w ∂Λ.P, |Z.err w| ≤ cP Ccut t C * t ^ (1 / 2 : ℝ) * (1 + Z.v)) ∧ (∀ γ, |Z.beta γ| ≤ cP Ccut t C * (1 + Z.v)) ∧
      (∀ᵐ w ∂Λ.P, |lastCoord (Z.V w)| ≤ cP Ccut t C * (1 + Z.v)) ∧ ∀ γ, |Λ.m s Z.H γ| ≤ cP Ccut t C * t ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, t₀, t00, t01, h⟩ := vertical_data s hcs Ccut K₀ C₁
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 1 + s.idxR.card + s.idxA.card + 3 * (orders J e e' 49 49).card := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by
    have : (0 : ℝ) ≤ s.idxR.card := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ s.idxA.card := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (orders J e e' 49 49).card := Nat.cast_nonneg _
    linarith
  obtain ⟨C, C1, hC⟩ : Pl Ccut fun t => 2 * k * cP Ccut t C₀ ^ 3 := by pl
  refine ⟨C, t₀, t00, fun t ht ht₁ Λ Z hen hz => ?_⟩
  obtain ⟨hL, p1, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, hw⟩ := h t ht ht₁ Λ Z hen hz
  have hc : 2 * k * cP Ccut t C₀ ^ 3 ≤ cP Ccut t C := (le_abs_self _).trans (hC t hL)
  have t1 : t ≤ 1 := (ht.2.trans_le t01).le
  obtain ⟨T0, T1, tT, -⟩ := half_power ht.1 t1
  have f0 : 0 ≤ t ^ 4 := pow_nonneg ht.1.le _
  have f1 : t ^ 4 ≤ 1 := pow_le_one₀ ht.1.le t1
  have v0 := Z.v_nonneg
  have v1 : 0 ≤ 1 + Z.v := by linarith
  generalize cP Ccut t C₀ = p at p1 b1 b2 b3 c1 c2 hw hc
  generalize cP Ccut t C = p' at hc ⊢
  generalize t ^ (1 / 2 : ℝ) = T at T0 T1 tT c1 c2 hw ⊢
  have p0 : 0 ≤ p := zero_le_one.trans p1
  have p3 : 0 ≤ p ^ 3 := pow_nonneg p0 _
  have k3 : p ^ 3 ≤ k * p ^ 3 := le_mul_of_one_le_left p3 k1
  have kp : k * p ^ 3 ≤ p' := by linarith
  have pp : p ≤ p ^ 3 := le_self_pow₀ p1 (by norm_num)
  have p23 : p ^ 2 ≤ p ^ 3 := pow_le_pow_right₀ p1 (by norm_num)
  have main : ∀ᵐ w ∂Λ.P, |Z.err w| ≤ k * p ^ 3 * T * (1 + Z.v) ∧ |lastCoord (Z.V w)| ≤ k * p ^ 3 * (1 + Z.v) := by
    filter_upwards [hw] with w hw
    have eR : Z.err w = lastCoord (Z.V w) - ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - Λ.dAt Z.H α) / fact α * Λ.col Z.H α w - ∑ γ ∈ s.idxR, Z.bet γ * Λ.col Z.H γ w := by
      rw [State.err, Space.U, Space.colMap, ← Finset.sum_coe_sort s.idxR fun γ => Z.bet γ * Λ.col Z.H γ w]
      simp only [Z.beta_eq]
    rw [eR, hk]
    exact vertical_algebra s.idxR s.idxA (orders J e e' 49 49) Z.bet (fun α => dLast α (Z.X w)) (fun α => Λ.col Z.H α w) (fun γ => lastCoord (gradient (s.bas γ) (Z.X w)))
      (fun α => D.bregD t 49 α (Λ.dRaw Z.X)) (fun α => (2 * D.dF α - Λ.dAt Z.H α) / fact α) p1 T0 T1 v0 ht.1.le tT f0 f1 hw.2 b1 b2 (fun α hα => b3 α (mem_top_49 hα))
      (fun γ hγ => have h := hw.1.1 γ (mem_48_49 (s.mem_idxR.1 hγ).1); ⟨h.1, h.2.1⟩) hw.1.2 (fun α hα => hw.1.1 α (mem_top_49 hα)) c1
  refine ⟨main.mono fun w hw => hw.1.trans ?_, fun γ => (b1 γ γ.2).trans (mul_le_mul_of_nonneg_right (by linarith) v1), main.mono fun w hw => hw.2.trans (mul_le_mul_of_nonneg_right kp v1), fun γ => ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kp T0) v1
  · exact (c2 γ (s.mem_idxR.1 γ.2).1).trans (mul_le_mul_of_nonneg_right (by linarith) T0)

end SGF.SlowText.Data
