module

public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.Basis
public import SinkhornGradientFlow.Independent.PairMoments
import SinkhornGradientFlow.Slow.Gram
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Independent.CodeMoments

/-! # Proposition C.11: moments along the curve `Y_ρ` (l. 18103–18108)

The identity `C(Y_ρ)^*(F - ρY_ρ) = (1-ρ²) d/dρ E[R(z_*,Y_ρ)]` is proved for `ρ < 1` by differentiating the finite expansion of the
Gaussian moments; at `ρ = 1` the left side vanishes since `Y_1 = F`. -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

/-- the derivative of `E (a(t) + b(t) G)^k` -/
theorem hasDerivAt_linear_moment {μ : Measure ℝ} (hμ : ∀ n : ℕ, Integrable (fun g => g ^ n) μ) {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (k : ℕ) :
    HasDerivAt (fun t => ∫ g, (a t + b t * g) ^ k ∂μ) (∫ g, k * (a t + b t * g) ^ (k - 1) * (a' + b' * g) ∂μ) t := by
  choose c hc using fun i : ℕ => ((ha.fun_pow i).fun_mul (hb.fun_pow (k - i))).differentiableAt
  have e1 : ∀ t, ∫ g, (a t + b t * g) ^ k ∂μ = ∑ i ∈ Finset.range (k + 1), a t ^ i * b t ^ (k - i) * (k.choose i * ∫ g, g ^ (k - i) ∂μ) := fun t => by
    have e : ∀ g : ℝ, (a t + b t * g) ^ k = ∑ i ∈ Finset.range (k + 1), a t ^ i * b t ^ (k - i) * k.choose i * g ^ (k - i) := fun g => by
      rw [add_pow]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    simp only [e]
    rw [integral_finsetSum _ fun i _ => (hμ _).const_mul _]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring
  have d : ∀ i : ℕ, HasDerivAt (fun t => a t ^ i * b t ^ (k - i)) (deriv (fun t => a t ^ i * b t ^ (k - i)) t) t := fun i =>
    ((ha.fun_pow i).fun_mul (hb.fun_pow (k - i))).differentiableAt.hasDerivAt
  have e2 : ∀ g : ℝ, k * (a t + b t * g) ^ (k - 1) * (a' + b' * g) = ∑ i ∈ Finset.range (k + 1), deriv (fun t => a t ^ i * b t ^ (k - i)) t * k.choose i * g ^ (k - i) := fun g => by
    have h1 : HasDerivAt (fun t => (a t + b t * g) ^ k) (k * (a t + b t * g) ^ (k - 1) * (a' + b' * g)) t := (ha.fun_add (hb.mul_const g)).fun_pow k
    have h2 : HasDerivAt (fun t => ∑ i ∈ Finset.range (k + 1), a t ^ i * b t ^ (k - i) * (k.choose i * g ^ (k - i))) (∑ i ∈ Finset.range (k + 1), deriv (fun t => a t ^ i * b t ^ (k - i)) t * (k.choose i * g ^ (k - i))) t :=
      HasDerivAt.fun_sum fun i _ => (d i).mul_const _
    have e : (fun t => (a t + b t * g) ^ k) = fun t => ∑ i ∈ Finset.range (k + 1), a t ^ i * b t ^ (k - i) * (k.choose i * g ^ (k - i)) := funext fun t => by
      rw [add_pow]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    rw [e] at h1
    rw [h1.unique h2]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [show (fun t => ∫ g, (a t + b t * g) ^ k ∂μ) = _ from funext e1]
  refine (HasDerivAt.fun_sum fun i _ => (d i).mul_const _).congr_deriv ?_
  simp only [e2]
  rw [integral_finsetSum _ fun i _ => (hμ _).const_mul _]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring

namespace Data
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- `(1-ρ²) d/dρ φ_k = k E[Y^{k-1}(F - ρY)]` for `ρ < 1` -/
theorem hasDerivAt_phi (B F : ℝ) (k : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasDerivAt (fun ρ => CodePair.phi B ρ F k) ((1 - ρ ^ 2)⁻¹ * ∫ g, k * (ρ * F + √(1 - ρ ^ 2) * g) ^ (k - 1) * (F - ρ * (ρ * F + √(1 - ρ ^ 2) * g)) ∂lineGaussian B) ρ := by
  have p : 0 < 1 - ρ ^ 2 := by nlinarith
  have q : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 p
  have d1 : HasDerivAt (fun ρ : ℝ => ρ * F) F ρ := by simpa using (hasDerivAt_id ρ).mul_const F
  have d2 : HasDerivAt (fun ρ : ℝ => √(1 - ρ ^ 2)) (-(ρ / √(1 - ρ ^ 2))) ρ := by
    refine (((hasDerivAt_id ρ).fun_pow 2).const_sub 1).sqrt p.ne' |>.congr_deriv ?_
    simp only [id]
    field_simp
    norm_num
  refine (hasDerivAt_linear_moment (CodePair.integrable_pow_line B) d1 d2 k).congr_deriv ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have q2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt p.le
  change _ = (1 - ρ ^ 2)⁻¹ * (k * (ρ * F + √(1 - ρ ^ 2) * g) ^ (k - 1) * (F - ρ * (ρ * F + √(1 - ρ ^ 2) * g)))
  have e : F + -(ρ / √(1 - ρ ^ 2)) * g = (1 - ρ ^ 2)⁻¹ * (F - ρ * (ρ * F + √(1 - ρ ^ 2) * g)) := by
    have alg : ∀ x : ℝ, 0 < x → ρ ^ 2 = 1 - x ^ 2 → F + -(ρ / x) * g = (x ^ 2)⁻¹ * (F - ρ * (ρ * F + x * g)) := fun x hx r2 => by
      field_simp
      linear_combination F * r2
    have h := alg _ q (by rw [q2]; ring)
    rwa [q2] at h
  change k * (ρ * F + √(1 - ρ ^ 2) * g) ^ (k - 1) * (F + -(ρ / √(1 - ρ ^ 2)) * g) = _
  rw [e]; ring

variable (Λ : D.Space)

theorem Space.integral_lab (Λ : D.Space) {f : D.Lb → ℝ} (hf : Measurable f) : ∫ w, f (Λ.lab w) ∂Λ.P = ∫ w, f w ∂labelMeasure D.B D.S D.S' :=
  Λ.law.integral_comp hf.aestronglyMeasurable

theorem measurable_Y (D : Data J e e') (ρ : ℝ) : Measurable (D.Y ρ) := by
  refine measurable_from_prod_countable_right fun p => ?_
  unfold Y mixY
  fun_prop

/-- the moments of the positions along the curve -/
theorem Space.integral_curve_pow (ρ : ℝ) (c : Fin D.S.n × Fin D.S'.n → ℝ) (k : ℕ) :
    ∫ w, c (Λ.lab w).1 * D.Y ρ (Λ.lab w) ^ k ∂Λ.P = ∑ ij, D.wt ij * (c ij * CodePair.phi D.B ρ (nodeF D.h D.S D.S' ij) k) := by
  rw [← (D.integral_label_pow ρ c k).2]
  exact Λ.integral_lab (f := fun w => c w.1 * D.Y ρ w ^ k) (((measurable_of_countable c).comp measurable_fst).mul ((D.measurable_Y ρ).pow_const k))

theorem rawMoment_mix (D : Data J e e') (Λ : D.Space) (ρ : ℝ) (α : Ix J e e') : rawMoment (mixLaw D.B D.h D.S D.S' ρ) α = ∫ w, monomialAt α (Λ.pos (fun w => D.Y ρ (Λ.lab w)) w) ∂Λ.P := by
  have m : Measurable fun w : D.Lb => D.at' w.1 (D.Y ρ w) := by
    refine measurable_from_prod_countable_right fun p => ?_
    have h1 : Continuous fun H : ℝ => D.at' p H := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      rcases i with (i | i) | i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id
    exact h1.measurable.comp ((D.measurable_Y ρ).comp measurable_prodMk_left)
  rw [rawMoment, mixLaw]
  refine (integral_map m.aemeasurable (continuous_monomialAt α).aestronglyMeasurable).trans ?_
  exact (Λ.integral_lab (f := fun w => monomialAt α (D.at' w.1 (D.Y ρ w))) ((continuous_monomialAt α).measurable.comp m)).symm

/-- `d_α(Y_ρ) = ρ d_α^F` -/
theorem Space.dAt_curve {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {α : Ix J e e'} (hα : Finsupp.degree α ≤ 49) : Λ.dAt (fun w => D.Y ρ (Λ.lab w)) α = ρ * D.dF α := by
  have h1 := (code_moments D.pair).2.1 ρ hρ
  have h2 := (code_moments D.pair).2.1 1 ⟨zero_le_one, le_rfl⟩
  rw [Space.dAt, ← D.rawMoment_mix Λ, dF, star]
  by_cases h : ∃ a b, α = specialIndex e e' a b
  · obtain ⟨a, b, rfl⟩ := h
    rw [h1.1 a b, h2.1 a b, one_mul]
  · push Not at h
    rw [h1.2 α hα h, h2.2 α hα h, mul_zero]

/-- `F - ρ Y_ρ` has mean zero against every column of the list `R` -/
theorem Space.colAdj_curve (s : D.Selection) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (γ : s.idxR) :
    Λ.colAdj s (fun w => D.Y ρ (Λ.lab w)) (fun w => D.F (Λ.lab w) - ρ * D.Y ρ (Λ.lab w)) γ = 0 := by
  have hγ := s.mem_idxR.1 γ.2
  have deg := (mem_orders.1 hγ.1).2
  rcases hρ.2.eq_or_lt with h1 | h1
  · subst h1
    refine (integral_congr_ae (ae_of_all _ fun w => ?_)).trans (integral_zero _ _)
    have : D.F (Λ.lab w) - 1 * D.Y 1 (Λ.lab w) = 0 := by
      change nodeF D.h D.S D.S' (Λ.lab w).1 - 1 * (1 * nodeF D.h D.S D.S' (Λ.lab w).1 + √(1 - 1 ^ 2) * (Λ.lab w).2) = 0
      norm_num
    change Λ.col _ γ w * (D.F (Λ.lab w) - 1 * D.Y 1 (Λ.lab w)) = 0
    rw [this, mul_zero]
  · set c : Fin D.S.n × Fin D.S'.n → ℝ := D.siteVal (zPart (γ : Ix J e e')) with hc
    set k := hPart (γ : Ix J e e') with hk
    -- the moment is constant along the curve
    have const : ∀ r ∈ Icc (0 : ℝ) 1, ∑ ij, D.wt ij * (c ij * CodePair.phi D.B r (nodeF D.h D.S D.S' ij) k) = rawMoment D.star γ := fun r hr => by
      have h2 := Λ.dAt_curve hr (α := γ) (deg.trans (by norm_num))
      have h3 : D.dF (γ : Ix J e e') = 0 := by
        refine ((code_moments D.pair).2.1 1 ⟨zero_le_one, le_rfl⟩).2 γ (deg.trans (by norm_num)) fun a b h => ?_
        have : Finsupp.degree (γ : Ix J e e') = 49 := by
          rw [h, specialIndex, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, Finsupp.degree_single]
        omega
      rw [h3, mul_zero, Space.dAt, sub_eq_zero] at h2
      rw [← h2, ← Λ.integral_curve_pow r c k]
      exact integral_congr_ae (ae_of_all _ fun w => (Λ.monomialAt_pos (fun w => D.Y r (Λ.lab w)) (γ : Ix J e e') w).symm)
    have p : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1]
    have d1 : HasDerivAt (fun r => ∑ ij, D.wt ij * (c ij * CodePair.phi D.B r (nodeF D.h D.S D.S' ij) k)) _ ρ :=
      HasDerivAt.fun_sum fun ij _ => ((hasDerivAt_phi D.B (nodeF D.h D.S D.S' ij) k hρ.1 h1).const_mul (c ij)).const_mul (D.wt ij)
    have d2 : HasDerivWithinAt (fun r => ∑ ij, D.wt ij * (c ij * CodePair.phi D.B r (nodeF D.h D.S D.S' ij) k)) 0 (Icc 0 1) ρ :=
      (hasDerivWithinAt_const ρ (Icc 0 1) (rawMoment D.star γ)).congr const (const ρ hρ)
    have eq0 := (uniqueDiffOn_Icc zero_lt_one ρ hρ).eq_deriv _ d1.hasDerivWithinAt d2
    have m : Measurable fun w : D.Lb => dLast (γ : Ix J e e') (D.at' w.1 (D.Y ρ w)) * (D.F w - ρ * D.Y ρ w) := by
      simp only [D.dLast_at']
      exact ((((measurable_of_countable c).comp measurable_fst).const_mul _).mul ((D.measurable_Y ρ).pow_const _)).mul ((((measurable_of_countable (nodeF D.h D.S D.S')).comp measurable_fst)).sub ((D.measurable_Y ρ).const_mul ρ))
    have i : ∀ F : ℝ, Integrable (fun g => k * (ρ * F + √(1 - ρ ^ 2) * g) ^ (k - 1) * (F - ρ * (ρ * F + √(1 - ρ ^ 2) * g))) (lineGaussian D.B) := fun F => by
      have h1 := ((CodePair.integrable_phi D.B (ρ * F) √(1 - ρ ^ 2) (k - 1)).const_mul (k * F)).sub ((CodePair.integrable_phi D.B (ρ * F) √(1 - ρ ^ 2) (k - 1 + 1)).const_mul (k * ρ))
      refine h1.congr (ae_of_all _ fun g => ?_)
      simp only [Pi.sub_apply, pow_succ]; ring
    have h5 := CodePair.integral_label D.pair m fun ij => ((i (nodeF D.h D.S D.S' ij)).const_mul (c ij)).congr (ae_of_all _ fun g => by
      change c ij * (k * (ρ * nodeF D.h D.S D.S' ij + √(1 - ρ ^ 2) * g) ^ (k - 1) * (nodeF D.h D.S D.S' ij - ρ * (ρ * nodeF D.h D.S D.S' ij + √(1 - ρ ^ 2) * g))) =
        (k * c ij * (ρ * nodeF D.h D.S D.S' ij + √(1 - ρ ^ 2) * g) ^ (k - 1)) * (nodeF D.h D.S D.S' ij - ρ * (ρ * nodeF D.h D.S D.S' ij + √(1 - ρ ^ 2) * g))
      ring)
    refine ((Λ.integral_lab m).trans h5.2).trans ?_
    have e6 : ∀ ij, ∫ g, dLast (γ : Ix J e e') (D.at' ij (D.Y ρ (ij, g))) * (D.F (ij, g) - ρ * D.Y ρ (ij, g)) ∂lineGaussian D.B =
        c ij * ∫ g, k * (ρ * nodeF D.h D.S D.S' ij + √(1 - ρ ^ 2) * g) ^ (k - 1) * (nodeF D.h D.S D.S' ij - ρ * (ρ * nodeF D.h D.S D.S' ij + √(1 - ρ ^ 2) * g)) ∂lineGaussian D.B := fun ij => by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      change (k * c ij * (ρ * nodeF D.h D.S D.S' ij + √(1 - ρ ^ 2) * g) ^ (k - 1)) * (nodeF D.h D.S D.S' ij - ρ * (ρ * nodeF D.h D.S D.S' ij + √(1 - ρ ^ 2) * g)) = _
      ring
    have e7 : ∑ ij, D.wt ij * (c ij * ∫ g, k * (ρ * nodeF D.h D.S D.S' ij + √(1 - ρ ^ 2) * g) ^ (k - 1) * (nodeF D.h D.S D.S' ij - ρ * (ρ * nodeF D.h D.S D.S' ij + √(1 - ρ ^ 2) * g)) ∂lineGaussian D.B) = 0 := by
      have h8 := congrArg ((1 - ρ ^ 2) * ·) eq0
      simp only [mul_zero, Finset.mul_sum] at h8
      refine (Finset.sum_congr rfl fun ij _ => ?_).trans h8
      field_simp
    rw [← e7, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e6 (i, j)]; rfl

/-! ### Integrability along the curve -/

theorem memLp_F (D : Data J e e') (Λ : D.Space) (p : ℝ≥0∞) : MemLp (fun w => D.F (Λ.lab w)) p Λ.P :=
  MemLp.of_bound (Λ.aestronglyMeasurable_site (nodeF D.h D.S D.S')) (∑ ij, |nodeF D.h D.S D.S' ij|) (ae_of_all _ fun w =>
    Finset.single_le_sum (f := fun ij => |nodeF D.h D.S D.S' ij|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (Λ.lab w).1))

theorem memLp_snd (D : Data J e e') : MemLp (fun w : D.Lb => w.2) 400 (labelMeasure D.B D.S D.S') := by
  have h := (D.integral_label_pow 0 (fun _ => 1) 400).1
  have e : ∀ w : D.Lb, D.Y 0 w = w.2 := fun w => by
    change 0 * _ + √(1 - 0 ^ 2) * w.2 = w.2
    norm_num
  simp only [e, one_mul] at h
  refine (integrable_norm_rpow_iff measurable_snd.aestronglyMeasurable (by norm_num) (by norm_num)).1 ?_
  refine h.congr (ae_of_all _ fun w => ?_)
  change w.2 ^ 400 = ‖w.2‖ ^ (ENNReal.toReal 400)
  rw [show (ENNReal.toReal 400) = ((400 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, Even.pow_abs (by decide)]

theorem Space.eLpNorm_noise : eLpNorm (fun w => (Λ.lab w).2) 400 Λ.P = eLpNorm (fun w : D.Lb => w.2) 400 (labelMeasure D.B D.S D.S') := by
  rw [← Λ.law.map_eq]
  exact (eLpNorm_map_measure measurable_snd.aestronglyMeasurable Λ.law.aemeasurable).symm

theorem Space.memLp_noise : MemLp (fun w => (Λ.lab w).2) 400 Λ.P := by
  rw [memLp_iff_eLpNorm_of_isFiniteMeasure, Λ.eLpNorm_noise]
  exact (D.memLp_snd).eLpNorm_lt_top

theorem Space.memLp_curve (ρ : ℝ) : MemLp (fun w => D.Y ρ (Λ.lab w)) 400 Λ.P :=
  ((D.memLp_F Λ 400).const_mul ρ).add (Λ.memLp_noise.const_mul √(1 - ρ ^ 2))

theorem Space.memLp_curve_diff (ρ : ℝ) : MemLp (fun w => D.F (Λ.lab w) - ρ * D.Y ρ (Λ.lab w)) 2 Λ.P :=
  (D.memLp_F Λ 2).sub (((Λ.memLp_curve ρ).mono_exponent (by norm_num)).const_mul ρ)

/-- a bound for `‖Y_ρ‖_400` that does not depend on `ρ` or on the label space -/
theorem exists_curve_bound (D : Data J e e') : ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ Λ : D.Space, eLpNorm (fun w => D.Y ρ (Λ.lab w)) 400 Λ.P ≤ ENNReal.ofReal K := by
  set A := ∑ ij, |nodeF D.h D.S D.S' ij| with hA
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set N := (eLpNorm (fun w : D.Lb => w.2) 400 (labelMeasure D.B D.S D.S')).toReal with hN
  refine ⟨A + N, add_nonneg A0 ENNReal.toReal_nonneg, fun ρ hρ Λ => ?_⟩
  have h1 : eLpNorm (fun w => ρ * D.F (Λ.lab w)) 400 Λ.P ≤ ENNReal.ofReal A := by
    refine (eLpNorm_le_of_ae_bound ((Λ.aestronglyMeasurable_site (nodeF D.h D.S D.S')).const_mul ρ) (C := A) (ae_of_all _ fun w => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hρ.2).trans (Finset.single_le_sum (f := fun ij => |nodeF D.h D.S D.S' ij|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (Λ.lab w).1))
    · rw [measure_univ, ENNReal.one_rpow, one_mul]
  have h2 : eLpNorm (fun w => √(1 - ρ ^ 2) * (Λ.lab w).2) 400 Λ.P ≤ ENNReal.ofReal N := by
    rw [hN, ENNReal.ofReal_toReal D.memLp_snd.eLpNorm_ne_top, ← Λ.eLpNorm_noise]
    refine eLpNorm_mono (Λ.memLp_noise.aestronglyMeasurable.const_mul _) fun w => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.2 (by nlinarith [sq_nonneg ρ]))
  rw [ENNReal.ofReal_add A0 ENNReal.toReal_nonneg]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add h1 h2)

/-- the lower bound of the Gram matrix along the curve -/
theorem gram_curve_two (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (Λ : D.Space) (b : s.idxR → ℝ) :
    2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s (fun w => D.Y ρ (Λ.lab w)) b w ^ 2 ∂Λ.P := by
  classical
  have h := hcs.2 ρ hρ fun γ => if h : γ ∈ s.idxR then b ⟨γ, h⟩ else 0
  have e1 : ∀ f : Ix J e e' → ℝ → ℝ, ∑ γ ∈ s.idxR, f γ (if h : γ ∈ s.idxR then b ⟨γ, h⟩ else 0) = ∑ γ : s.idxR, f γ (b γ) := fun f => by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun γ _ => by rw [dite_eq_left γ.2]
  rw [e1 fun _ x => x ^ 2] at h
  refine h.trans_eq ?_
  have e2 : ∀ w : D.Lb, ∑ γ ∈ s.idxR, (if h : γ ∈ s.idxR then b ⟨γ, h⟩ else 0) * dLast γ (D.at' w.1 (D.Y ρ w)) = ∑ γ : s.idxR, b γ * dLast (γ : Ix J e e') (D.at' w.1 (D.Y ρ w)) := fun w =>
    e1 fun γ x => x * dLast γ (D.at' w.1 (D.Y ρ w))
  simp only [e2]
  refine (Λ.integral_lab (f := fun w => (∑ γ : s.idxR, b γ * dLast (γ : Ix J e e') (D.at' w.1 (D.Y ρ w))) ^ 2) ?_).symm
  refine (Finset.measurable_fun_sum _ fun γ _ => ?_).pow_const 2
  simp only [D.dLast_at']
  exact (((measurable_of_countable fun ij => hPart (γ : Ix J e e') * D.siteVal (zPart (γ : Ix J e e')) ij).comp measurable_fst).mul ((D.measurable_Y ρ).pow_const _)).const_mul _

theorem gram_curve (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (Λ : D.Space) (b : s.idxR → ℝ) :
    cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s (fun w => D.Y ρ (Λ.lab w)) b w ^ 2 ∂Λ.P := by
  refine le_trans ?_ (gram_curve_two s hcs hρ Λ b)
  have := mul_nonneg hcs.1.le (Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => sq_nonneg (b γ))
  linarith

end Data

end SGF.SlowText
