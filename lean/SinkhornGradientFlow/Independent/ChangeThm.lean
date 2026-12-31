module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Independent.ChangeSmall

/-! # Lemma C.3, `fast-target-change` (line 15774) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
namespace SGF.Change

open SGF.Pot SGF.Ident Metric
open Finset (range)

/-- the Gaussian moment bound as an integral bound -/
lemma gauss_moment {ι : Type} [Fintype ι] {a C₁ : ℝ} (p : PTwo (EuclideanSpace ℝ ι))
    (ha : 0 < a) (hp : GaussianMomentLE a C₁ p.meas) :
    Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas ∧
      ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas ≤ C₁ := by
  have : IsProbabilityMeasure p.meas := (p : ProbabilityMeasure (EuclideanSpace ℝ ι)).2
  have m : AEStronglyMeasurable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas := by fun_prop
  have pos : 0 ≤ᵐ[p.meas] fun y => Real.exp (a * ‖y‖ ^ 2) :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  have i : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas :=
    (lintegral_ofReal_ne_top_iff_integrable m pos).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp)
  refine ⟨i, ?_⟩
  have h1 : (1 : ℝ) ≤ ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas := by
    have h := integral_mono (μ := p.meas) (integrable_const (1 : ℝ)) i
      fun y => Real.one_le_exp (mul_nonneg ha.le (sq_nonneg _))
    simpa using h
  unfold GaussianMomentLE at hp
  rw [← ofReal_integral_eq_lintegral_ofReal i pos] at hp
  have C0 : 0 ≤ C₁ := by
    by_contra c
    rw [ENNReal.ofReal_of_nonpos (not_le.1 c).le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hp
    linarith
  exact (ENNReal.ofReal_le_ofReal_iff C0).1 hp

lemma norm_bk_blocks {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (z : Joint ι₁ ι₂) {δ : ℝ}
    (hδ : 0 ≤ δ) (h1 : ‖blockOne z‖ ≤ δ) (h2 : ‖blockTwo z‖ ≤ δ) :
    ‖bk (κ := ι₁ ⊕ ι₂) z‖ ≤ 3 / 2 * δ := by
  have e : ‖bk (κ := ι₁ ⊕ ι₂) z‖ ^ 2 = ‖blockOne z‖ ^ 2 + ‖blockTwo z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    rfl
  have a := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have b := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [norm_nonneg (bk (κ := ι₁ ⊕ ι₂) z), sq_nonneg δ]

/-- powers of `3 (L + 3)` -/
lemma M_pow_le {L : ℝ} (hL : 1 ≤ L) {m E : ℕ} (h : m ≤ E) :
    (3 * (L + 3)) ^ m ≤ 6 ^ E * (1 + L) ^ E := by
  have h1 : (1 : ℝ) ≤ 3 * (L + 3) := by linarith
  have h2 : 3 * (L + 3) ≤ 6 * (1 + L) := by linarith
  refine (pow_le_pow_right₀ h1 h).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) h2 _

end SGF.Change

namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem target_change (ι₁ ι₂ : Type) [Fintype ι₁] [Fintype ι₂] (C₀ a C₁ : ℝ) (ha : 0 < a) :
    let Ok (t L : ℝ) (ε : Coeff) (q p p' : PTwo (Joint ι₁ ι₂)) (x : Joint ι₁ ι₂) : Prop :=
      L = C₀ * √(Real.log (1 / t)) ∧ 1 ≤ L ∧ ε.1 = t⁻¹ ∧
      GaussianMomentLE a C₁ p.meas ∧ GaussianMomentLE a C₁ p'.meas ∧
      (∀ α, Finsupp.degree α ≤ 48 → rawMoment p.meas α = rawMoment p'.meas α) ∧
      (∀ α : (ι₁ ⊕ ι₂) →₀ ℕ, Finsupp.degree α ≤ 47 → ∀ f : ℝ → ℝ, Measurable f → (∃ K, ∀ h, |f h| ≤ K) →
        ∫ z, monomialAt α (blocks z) * f (lastCoord z) ∂p.meas =
          ∫ z, monomialAt α (blocks z) * f (lastCoord z) ∂p'.meas) ∧
      (∀ z ∈ q.meas.support, ‖z‖ ≤ L) ∧ ‖x‖ ≤ L
    ∃ t₀ > 0,
      (∃ C : ℝ, ∀ (t L δ : ℝ) (ε : Coeff) (q p p' : PTwo (Joint ι₁ ι₂)) (x : Joint ι₁ ι₂), 0 < t → t < t₀ →
        Ok t L ε q p p' x → 0 < δ → δ ≤ 1 →
        (∀ z ∈ insert x q.meas.support, ‖blockOne z‖ ≤ δ ∧ ‖blockTwo z‖ ≤ δ) →
        ‖condMean ε q p x - condMean ε q p' x‖ ≤ C * t ^ 48 * (1 + L) ^ C * δ ^ 47) ∧
      ∀ K : ℝ, ∃ C : ℝ, ∀ (t L : ℝ) (ε : Coeff) (q p p' : PTwo (Joint ι₁ ι₂)) (x : Joint ι₁ ι₂),
        0 < t → t < t₀ → Ok t L ε q p p' x →
        (∀ z ∈ insert x q.meas.support, ‖blockOne z‖ ≤ K ∧ ‖blockTwo z‖ ≤ K) →
        ‖condMean ε q p x - condMean ε q p' x‖ ≤ C * t ^ 48 * (1 + L) ^ C := by
  classical
  intro Ok
  set E := ∑ k ∈ Finset.range 50, Change.Ec a C₁ k with hE
  have le_E : ∀ k < 50, Change.Ec a C₁ k ≤ E := fun k hk =>
    Finset.single_le_sum (f := fun k => Change.Ec a C₁ k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hk)
  have power : ∀ L : ℝ, 1 ≤ L → ∀ C : ℝ, (E : ℝ) ≤ C → (1 + L) ^ E ≤ (1 + L) ^ C := by
    intro L hL C hC
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hC
  have one : ∀ (t L : ℝ), 1 ≤ L → 0 < t → Ident.Small a C₁ L t → t ≤ 1 := by
    intro t L hL ht hs
    have h : (1 : ℝ) ≤ (3 * (L + 3)) ^ Ident.N0 a C₁ := one_le_pow₀ (by linarith)
    exact ((le_mul_of_one_le_right ht.le h).trans_lt hs).le
  obtain ⟨t₀, t0, ht₀⟩ := Ident.exists_t0 C₀ (Ident.N0 a C₁)
  refine ⟨t₀, t0, ?_, fun _ => ?_⟩
  · set A : ℝ := 2 * ((1 + 2 ^ 48) * 2 ^ 48) * 196 * 6 ^ E with hA
    have A0 : 0 ≤ A := by positivity
    refine ⟨A + E, fun t L δ ε q p p' x ht htt hOk hδ hδ1 hblocks => ?_⟩
    obtain ⟨hL, hL1, hε, hp, hp', hm, hag, hq, hx⟩ := hOk
    have hs : Ident.Small a C₁ L t := ht₀ t ht htt L hL hL1
    have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure (Joint ι₁ ι₂)).2
    set T : Ident.Target ((ι₁ ⊕ ι₂) ⊕ Unit) a C₁ :=
      ⟨p, ha, (Change.gauss_moment p ha hp).1, (Change.gauss_moment p ha hp).2⟩ with hT
    set T' : Ident.Target ((ι₁ ⊕ ι₂) ⊕ Unit) a C₁ :=
      ⟨p', ha, (Change.gauss_moment p' ha hp').1, (Change.gauss_moment p' ha hp').2⟩ with hT'
    obtain ⟨X, hX, hXL⟩ := Change.exists_var (κ := ι₁ ⊕ ι₂) q (by linarith : (0 : ℝ) ≤ L) hq
    have hsm : ∀ᵐ z ∂q.meas, ‖Change.bk (κ := ι₁ ⊕ ι₂) z‖ ≤ 3 / 2 * δ := by
      filter_upwards [Measure.support_mem_ae (μ := q.meas)] with z hz
      have h := hblocks z (mem_insert_of_mem _ hz)
      exact Change.norm_bk_blocks z hδ.le h.1 h.2
    have hx' := hblocks x (mem_insert _ _)
    have h := Change.small_blocks (κ := ι₁ ⊕ ι₂) (q := q) T T' hL1 ht hs (one t L hL1 ht hs) hδ
      hδ1 hm hag hX hXL hsm hx (Change.norm_bk_blocks x hδ.le hx'.1 hx'.2) ε hε
    refine h.trans ?_
    have sum : ∑ k ∈ Finset.range 49, 4 * t ^ 49 * (3 * (L + 3)) ^ Change.Ec a C₁ (k + 1)
        ≤ 196 * t ^ 49 * (6 ^ E * (1 + L) ^ E) := by
      have each : ∀ k ∈ Finset.range 49, 4 * t ^ 49 * (3 * (L + 3)) ^ Change.Ec a C₁ (k + 1)
          ≤ 4 * t ^ 49 * (6 ^ E * (1 + L) ^ E) := fun k hk =>
        mul_le_mul_of_nonneg_left (Change.M_pow_le hL1 (le_E _ (by
          have := Finset.mem_range.1 hk; omega))) (mul_nonneg (by norm_num) (pow_nonneg ht.le _))
      refine (Finset.sum_le_sum each).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    have L0 : (0 : ℝ) ≤ 1 + L := by linarith
    calc t⁻¹ * (2 * ((1 + 2 ^ 48) * 2 ^ 48
          * (∑ k ∈ Finset.range 49, 4 * t ^ 49 * (3 * (L + 3)) ^ Change.Ec a C₁ (k + 1))
          * δ ^ 47))
        ≤ t⁻¹ * (2 * ((1 + 2 ^ 48) * 2 ^ 48 * (196 * t ^ 49 * (6 ^ E * (1 + L) ^ E))
          * δ ^ 47)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sum (by positivity))
              (pow_nonneg hδ.le _)) zero_le_two) (inv_nonneg.2 ht.le)
      _ = A * t ^ 48 * (1 + L) ^ E * δ ^ 47 := by
          have e : t⁻¹ * t ^ 49 = t ^ 48 := by
            rw [show t ^ 49 = t * t ^ 48 by ring, inv_mul_cancel_left₀ ht.ne']
          rw [hA, ← e]
          ring
      _ ≤ (A + E) * t ^ 48 * (1 + L) ^ (A + E : ℝ) * δ ^ 47 := by
          have h1 := power L hL1 (A + E) (le_add_of_nonneg_left A0)
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδ.le _)
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (Nat.cast_nonneg _)) (pow_nonneg ht.le _)) h1
            (pow_nonneg L0 _) (mul_nonneg (add_nonneg A0 (Nat.cast_nonneg _))
              (pow_nonneg ht.le _))
  · set A : ℝ := 4 * 6 ^ E with hA
    have A0 : 0 ≤ A := by positivity
    refine ⟨A + E, fun t L ε q p p' x ht htt hOk _ => ?_⟩
    obtain ⟨hL, hL1, hε, hp, hp', hm, hag, hq, hx⟩ := hOk
    have hs : Ident.Small a C₁ L t := ht₀ t ht htt L hL hL1
    have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure (Joint ι₁ ι₂)).2
    set T : Ident.Target ((ι₁ ⊕ ι₂) ⊕ Unit) a C₁ :=
      ⟨p, ha, (Change.gauss_moment p ha hp).1, (Change.gauss_moment p ha hp).2⟩ with hT
    set T' : Ident.Target ((ι₁ ⊕ ι₂) ⊕ Unit) a C₁ :=
      ⟨p', ha, (Change.gauss_moment p' ha hp').1, (Change.gauss_moment p' ha hp').2⟩ with hT'
    obtain ⟨X, hX, hXL⟩ := Change.exists_var (κ := ι₁ ⊕ ι₂) q (by linarith : (0 : ℝ) ≤ L) hq
    set d : Pot.Data q.meas (Joint ι₁ ι₂) := ⟨L, hL1, X, hXL⟩ with hd
    have hb : t < (Ident.Qc T d).beta1 := Ident.small_c (d := d) (T := T) hs
    have hb' : t < (Ident.Qc T' d).beta1 := Ident.small_c (d := d) (T := T') hs
    have Xmem : X ∈ Metric.ball d.X 1 := Metric.mem_ball_self one_pos
    have xL : ‖x‖ < d.L + 1 := hx.trans_lt (lt_add_one L)
    have hmap := Change.map_var (κ := ι₁ ⊕ ι₂) q (X := X) (hX.mono fun z h => h.1)
    have z : (X, x) ∈ Ident.dom2 d := ⟨Xmem, mem_ball_zero_iff.2 xL⟩
    have D1 := Change.Dlt_bound (d := d) (T := T) (T' := T') ht (one t L hL1 ht hs) hb hb' hm 1 z
    have B0 : 0 ≤ 4 * t ^ 49 * (3 * (L + 3)) ^ Change.Ec a C₁ 1 :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.le _)) (pow_nonneg (by linarith) _)
    have h : ‖condMean ε q p x - condMean ε q p' x‖
        ≤ t⁻¹ * (4 * t ^ 49 * (3 * (L + 3)) ^ Change.Ec a C₁ 1) := by
      refine Change.norm_le_of_inner_le (mul_nonneg (inv_nonneg.2 ht.le) B0) fun u hu => ?_
      rw [show condMean ε q p x - condMean ε q p' x
          = condMean ε q T.p x - condMean ε q T'.p x from rfl,
        Change.cond_diff d T T' ht hb hb' ε hε Xmem hmap xL u]
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (inv_nonneg.2 ht.le)
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_iteratedFDeriv_one] at D1
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans D1
      simpa [Prod.norm_def] using hu
    refine h.trans ?_
    have L0 : (0 : ℝ) ≤ 1 + L := by linarith
    calc t⁻¹ * (4 * t ^ 49 * (3 * (L + 3)) ^ Change.Ec a C₁ 1)
        ≤ t⁻¹ * (4 * t ^ 49 * (6 ^ E * (1 + L) ^ E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Change.M_pow_le hL1 (le_E 1 (by norm_num)))
            (mul_nonneg (by norm_num) (pow_nonneg ht.le _))) (inv_nonneg.2 ht.le)
      _ = A * t ^ 48 * (1 + L) ^ E := by
          have e : t⁻¹ * t ^ 49 = t ^ 48 := by
            rw [show t ^ 49 = t * t ^ 48 by ring, inv_mul_cancel_left₀ ht.ne']
          rw [hA, ← e]
          ring
      _ ≤ (A + E) * t ^ 48 * (1 + L) ^ (A + E : ℝ) := by
          have h1 := power L hL1 (A + E) (le_add_of_nonneg_left A0)
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (Nat.cast_nonneg _)) (pow_nonneg ht.le _)) h1
            (pow_nonneg L0 _) (mul_nonneg (add_nonneg A0 (Nat.cast_nonneg _))
              (pow_nonneg ht.le _))

end SGF
