module
public import SinkhornGradientFlow.Background.CutSmooth
public import SinkhornGradientFlow.Background.CutInverse
public import SinkhornGradientFlow.Background.CutOmit

/-! # The low frequencies

Support for the first Fourier estimate (manuscript, l. 6367-6411 and l. 10064-10069): `T_a μ_X` is close to one, with all
derivatives. At rest only finitely many frequencies of the periods remain, and the cubature cancels all but the zero one up
to the displacement `t` of the nodes. The motions of size `r` change each kernel by `r` times one more derivative. -/

public section
open MeasureTheory ProbabilityTheory Topology Set SGF SGF.Arr
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {d N : ℕ} {φ : E d → ℝ} {s s' : ℝ}

theorem exp_neg_sub_le (l z z' : E d) : ‖Complex.exp (-(Complex.I * (⟪l, z'⟫ : ℝ))) - Complex.exp (-(Complex.I * (⟪l, z⟫ : ℝ)))‖ ≤ ‖l‖ * ‖z' - z‖ := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ⟪l, z - z'⟫)
  have e : Complex.exp (-(Complex.I * (⟪l, z'⟫ : ℝ))) - Complex.exp (-(Complex.I * (⟪l, z⟫ : ℝ))) =
      Complex.exp (-(Complex.I * (⟪l, z⟫ : ℝ))) * (Complex.exp (Complex.I * (⟪l, z - z'⟫ : ℝ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_right]; congr 2; push_cast; ring
  rw [e, norm_mul, norm_plane_neg, one_mul, norm_sub_rev z' z]
  exact h.trans (norm_inner_le_norm _ _)

/-- the change of the kernel under a motion of size at most `a` -/
theorem ker_sub_le (hφ : IsSymbol φ s s') (k n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ a, 0 < a → ∀ i ≤ k, ∀ x X : E d, ‖X‖ ≤ a →
    ‖iteratedFDeriv ℝ i (ker φ a) (x - X) - iteratedFDeriv ℝ i (ker φ a) x‖ ≤ C * a⁻¹ ^ (d + i + 1) * (1 + ‖x‖ / a)⁻¹ ^ n * ‖X‖ := by
  choose C hC h using fun i => ker_decay hφ n (i + 1)
  refine ⟨2 ^ n * ∑ i ∈ Finset.range (k + 1), C i, mul_pos (by positivity) (Finset.sum_pos (fun i _ => hC i) (by simp)), fun a ha i hi x X hX => ?_⟩
  have hCi : C i ≤ ∑ i ∈ Finset.range (k + 1), C i := Finset.single_le_sum (fun i _ => (hC i).le) (by simp; omega)
  have hd : Differentiable ℝ (iteratedFDeriv ℝ i (ker φ a)) := (contDiff_ker hφ ha).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
  have hle : ∀ v ∈ segment ℝ x (x - X), ‖fderiv ℝ (iteratedFDeriv ℝ i (ker φ a)) v‖ ≤ 2 ^ n * C i * a⁻¹ ^ (d + i + 1) * (1 + ‖x‖ / a)⁻¹ ^ n := fun v hv => by
    rw [norm_fderiv_iteratedFDeriv]
    refine (h i a ha v).trans ?_
    have h1 : ‖v - x‖ ≤ a := by
      obtain ⟨b, hb, rfl⟩ := segment_eq_image' ℝ x (x - X) ▸ hv
      rw [add_sub_cancel_left, norm_smul, sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg hb.1]
      nlinarith [hb.2, norm_nonneg X]
    have h2 : (1 + ‖v‖ / a)⁻¹ ≤ 2 * (1 + ‖x‖ / a)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      have h3 : ‖x‖ ≤ ‖v‖ + a := by have := norm_sub_le v (v - x); rw [sub_sub_cancel] at this; linarith
      have h4 : ‖x‖ / a ≤ ‖v‖ / a + 1 := by rw [div_add_one ha.ne']; gcongr
      have : 0 ≤ ‖v‖ / a := by positivity
      linarith
    have := hC i
    calc _ ≤ C i * a⁻¹ ^ (d + (i + 1)) * (2 * (1 + ‖x‖ / a)⁻¹) ^ n := by gcongr
      _ = _ := by rw [mul_pow, ← add_assoc]; ring
  have h1 := (convex_segment x (x - X)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun v _ => hd v) hle (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_sub_cancel_left, norm_neg] at h1
  refine h1.trans ?_
  gcongr

variable {𝓛 : Submodule ℤ (E d)} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {om : Fin N → ℝ} {w : Fin N → E d} {Mg : ℝ}

/-- the array at rest: only the frequency zero remains, up to the displacement of the nodes -/
theorem hasBand_rest (hc : IsCubature 𝓛 Mg w om) (hφ : IsSymbol φ s s') (hs : 0 < s) (hs' : s' < √Mg) : ∃ C : ℝ, 0 < C ∧ ∀ a t : ℝ, 0 < a → a ≤ 1 → 0 ≤ t →
    ∀ w' : Fin N → E d, (∀ k, ‖w' k - w k‖ ≤ t) → HasBand (s' / a) (C * t) (fun y => smooth φ om w' a (fun _ : Fin N × 𝓛 => 0) y - 1) := by
  classical
  have hs0 := hφ.pos_outer hs
  obtain ⟨U, hU1, hU⟩ := hφ.exists_bound
  have hfin := finite_dual_ball 𝓛 s'
  set L := hfin.toFinset with hL
  have hmem : ∀ n : ZLattice.dual 𝓛, n ∈ L ↔ ‖(2 * Real.pi) • (n : E d)‖ ≤ s' := fun n => by rw [hL, Set.Finite.mem_toFinset, mem_ofPred_eq]
  refine ⟨(L.card + 1) * (U * s'), by positivity, fun a t ha ha1 ht w' hw' => ?_⟩
  have hom : ∀ k, 0 ≤ om k := fun k => (hc.pos k).le
  obtain ⟨B, hB, hS⟩ := exists_spread (𝓛 := 𝓛) hom hc.sum_one (∑ k, ‖w' k‖)
  have hS := hS w' a (fun _ => 0) (fun k => Finset.single_le_sum (f := fun k => ‖w' k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)) ha ha1 (fun _ => by simp [ha.le])
  let γ : (Fin N → E d) → ZLattice.dual 𝓛 → ℂ := fun w n => ∑ k, (om k : ℂ) * Complex.exp (-(Complex.I * (⟪(2 * Real.pi) • (n : E d), w k⟫ : ℝ)))
  let c : ZLattice.dual 𝓛 → ℂ := fun n => φ ((2 * Real.pi) • (n : E d)) * (γ w' n - γ w n)
  have hac : ∀ n : ZLattice.dual 𝓛, a • ((2 * Real.pi / a) • (n : E d)) = (2 * Real.pi) • (n : E d) := fun n => by
    rw [smul_smul]; congr 1; field_simp
  -- the coefficients of the cubature
  have hγ0 : ∀ w : Fin N → E d, γ w 0 = 1 := fun w => by simp [γ, ← Complex.ofReal_sum, hc.sum_one]
  have hγ : ∀ n ∈ L, n ≠ 0 → φ ((2 * Real.pi) • (n : E d)) * γ w n = 0 := fun n hn hn0 => by
    rcases eq_or_lt_of_le ((hmem n).1 hn) with h | h
    · rw [hφ.zero _ h.ge, Complex.ofReal_zero, zero_mul]
    · have h1 := hc.cancel _ (mem_frequencies_of_dual (-n)) (by simpa [Real.pi_ne_zero] using hn0) (by
        rw [NegMemClass.coe_neg, smul_neg, norm_neg]
        exact (Real.lt_sqrt (norm_nonneg _)).1 (h.trans hs'))
      have h2 : γ w n = 0 := by
        rw [← h1]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [NegMemClass.coe_neg, smul_neg, inner_neg_left]; push_cast; ring_nf
      rw [h2, mul_zero]
  have hγt : ∀ n, ‖γ w' n - γ w n‖ ≤ ‖(2 * Real.pi) • (n : E d)‖ * t := fun n => by
    simp only [γ]; rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ k ∈ Finset.univ, ‖(om k : ℂ) * Complex.exp (-(Complex.I * (⟪(2 * Real.pi) • (n : E d), w' k⟫ : ℝ))) -
        om k * Complex.exp (-(Complex.I * (⟪(2 * Real.pi) • (n : E d), w k⟫ : ℝ)))‖ ≤ om k * (‖(2 * Real.pi) • (n : E d)‖ * t) := fun k _ => by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hom k)]
      exact mul_le_mul_of_nonneg_left ((exp_neg_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left (hw' k) (norm_nonneg _))) (hom k)
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [← Finset.sum_mul, hc.sum_one, one_mul]
  have hcn : ∀ n ∈ L, ‖c n‖ ≤ U * s' * t := fun n hn => by
    simp only [c]; rw [norm_mul, norm_coe_symbol, mul_assoc]
    have := (hmem n).1 hn
    gcongr
    · exact hU _
    · exact (hγt n).trans (by gcongr)
  refine (hasBand_of_integral (Ω := L) (M := Measure.count) (S := fun n => (2 * Real.pi / a) • ((n : ZLattice.dual 𝓛) : E d)) (C := fun n => c n) Measurable.of_discrete
    Integrable.of_finite (ae_of_all _ fun n _ => ?_) (m := ∑ n ∈ L, U * s' * t) ?_ fun y => ?_).mono le_rfl ?_
  · have h1 := (hmem n).1 n.2
    rw [← hac, norm_smul, Real.norm_of_nonneg ha.le] at h1
    rwa [le_div_iff₀' ha]
  · rw [integral_count, Finset.sum_coe_sort L fun n => ‖c n‖]; exact Finset.sum_le_sum hcn
  · rw [integral_count, Finset.sum_coe_sort L fun n => Complex.exp (Complex.I * (⟪(2 * Real.pi / a) • (n : E d), y⟫ : ℝ)) * c n]
    -- Poisson summation for every node
    have h1 : ∀ k, ((a ^ d * ZLattice.covolume 𝓛 : ℝ) : ℂ) * ∑' l : 𝓛, (ker φ a (y - a • (w' k + (l : E d))) : ℂ) =
        ∑ n ∈ L, Complex.exp (Complex.I * (⟪(2 * Real.pi / a) • (n : E d), y⟫ : ℝ)) *
          (φ ((2 * Real.pi) • (n : E d)) * Complex.exp (-(Complex.I * (⟪(2 * Real.pi) • (n : E d), w' k⟫ : ℝ)))) := fun k => by
      have hP := poisson_symbol (𝓛 := 𝓛) (hφ.contDiff_coe ha) (hφ.hasCompactSupport_coe ha) ha (w' k) y
      simp_rw [ker_eq_integral hφ ha]
      rw [tsum_mul_left, ← mul_assoc, ← Complex.ofReal_mul, hP, tsum_eq_sum (s := L)]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [hac, inner_sub_right, real_inner_smul_right, ← real_inner_smul_left, hac, mul_comm (φ _ : ℂ), ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      · intro n hn
        rw [hac, hφ.zero _ (not_le.1 fun h => hn ((hmem n).2 h)).le, Complex.ofReal_zero, mul_zero]
    have h2 : (smooth φ om w' a (fun _ : Fin N × 𝓛 => 0) y : ℂ) = ∑ n ∈ L, Complex.exp (Complex.I * (⟪(2 * Real.pi / a) • (n : E d), y⟫ : ℝ)) *
        (φ ((2 * Real.pi) • (n : E d)) * γ w' n) := by
      have hsm := summable_smooth hS hφ ha ha1 y
      rw [smooth, hsm.tsum_prod, tsum_fintype, Complex.ofReal_sum]
      simp only [γ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h3 : ((∑' l : 𝓛, mass 𝓛 om a (k, l) * ker φ a (y - (pos 𝓛 w' a (k, l) + 0)) : ℝ) : ℂ) =
          om k * (((a ^ d * ZLattice.covolume 𝓛 : ℝ) : ℂ) * ∑' l : 𝓛, (ker φ a (y - a • (w' k + (l : E d))) : ℂ)) := by
        rw [Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun l => ?_
        rw [add_zero, mass, pos]; push_cast; ring
      rw [h3, h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    have h0 : (0 : ZLattice.dual 𝓛) ∈ L := (hmem 0).2 (by simpa using hs0.le)
    have h4 : ∑ n ∈ L, Complex.exp (Complex.I * (⟪(2 * Real.pi / a) • (n : E d), y⟫ : ℝ)) * (φ ((2 * Real.pi) • (n : E d)) * γ w n) = 1 := by
      rw [Finset.sum_eq_single_of_mem 0 h0 fun n hn hn0 => by rw [hγ n hn hn0, mul_zero], hγ0]
      simp [hφ.one 0 (by simpa using hs.le)]
    push_cast
    rw [h2, ← h4, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by simp only [c]; ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have : 0 ≤ U * s' * t := by positivity
    nlinarith

theorem low_frequency (hc : IsCubature 𝓛 Mg w om) (hφ : IsSymbol φ s s') (hs : 0 < s) (hs' : s' < √Mg) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ a t r : ℝ, 0 < a → a ≤ 1 → 0 ≤ t → t ≤ 1 →
    0 ≤ r → r ≤ a → ∀ w' : Fin N → E d, (∀ k, ‖w' k - w k‖ ≤ t) → ∀ X : Fin N × 𝓛 → E d, (∀ j, ‖X j‖ ≤ r) → ContDiff ℝ ∞ (smooth φ om w' a X) ∧
      ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i (fun y => smooth φ om w' a X y - 1) y‖ ≤ C * (a⁻¹ ^ k * t + a⁻¹ ^ (k + 1) * r) := by
  have hs0 := hφ.pos_outer hs
  have hom : ∀ k, 0 ≤ om k := fun k => (hc.pos k).le
  obtain ⟨C₁, hC₁, hb⟩ := hasBand_rest hc hφ hs hs'
  obtain ⟨C₂, hC₂, hk⟩ := ker_sub_le hφ k (d + 1)
  set W := ∑ k, ‖w k‖ + 1 with hW
  obtain ⟨B, hB, hS⟩ := exists_spread (𝓛 := 𝓛) hom hc.sum_one W
  obtain ⟨C₃, hC₃, hsw⟩ := sum_weight_le (𝓛 := 𝓛) hom hc.sum_one W
  refine ⟨(1 + s') ^ k * C₁ + C₂ * C₃, by positivity, fun a t r ha ha1 ht ht1 hr hra w' hw' X hX => ?_⟩
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  have hw1 : ∀ k, ‖w' k‖ ≤ W := fun k => by
    have h1 := norm_sub_norm_le (w' k) (w k)
    have h2 := Finset.single_le_sum (f := fun k => ‖w k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    linarith [hw' k]
  have hXa : ∀ j, ‖X j‖ ≤ a := fun j => (hX j).trans hra
  have hS0 := hS w' a (fun _ => 0) hw1 ha ha1 (fun _ => by simp [ha.le])
  have hSX := hS w' a X hw1 ha ha1 hXa
  have hB0 := hb a t ha ha1 ht w' hw'
  have hsk := contDiff_ker hφ ha
  set G : Fin N × 𝓛 → E d → ℝ := fun j y => ker φ a (y - (pos 𝓛 w' a j + 0) - X j) - ker φ a (y - (pos 𝓛 w' a j + 0)) with hG
  have hGc : ∀ j, ContDiff ℝ ∞ (G j) := fun j =>
    (hsk.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).sub (hsk.comp (contDiff_id.sub contDiff_const))
  have hGd : ∀ n j y, iteratedFDeriv ℝ n (G j) y = iteratedFDeriv ℝ n (ker φ a) (y - (pos 𝓛 w' a j + 0) - X j) - iteratedFDeriv ℝ n (ker φ a) (y - (pos 𝓛 w' a j + 0)) := fun n j y => by
    have e : G j = (fun y => ker φ a (y - ((pos 𝓛 w' a j + 0) + X j))) - fun y => ker φ a (y - (pos 𝓛 w' a j + 0)) := by
      funext y; simp only [hG, Pi.sub_apply, sub_sub]
    have hn : ∀ z, ContDiff ℝ n fun y => ker φ a (y - z) := fun z => (hsk.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)
    rw [e, iteratedFDeriv_sub_apply (hn _).contDiffAt (hn _).contDiffAt,
      iteratedFDeriv_shift, iteratedFDeriv_shift, sub_sub]
  have hGb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j y, ‖iteratedFDeriv ℝ n (G j) y‖ ≤ C * (1 + ‖y - (pos 𝓛 w' a j + 0)‖)⁻¹ ^ (d + 1) := fun n => by
    obtain ⟨C, hC, h⟩ := ker_sub_le hφ n (d + 1)
    refine ⟨C * a⁻¹ ^ (d + n + 1) * a, by positivity, fun j y => ?_⟩
    rw [hGd]
    refine (h a ha n le_rfl _ _ (hXa j)).trans ?_
    calc _ ≤ C * a⁻¹ ^ (d + n + 1) * (1 + ‖y - (pos 𝓛 w' a j + 0)‖)⁻¹ ^ (d + 1) * a := by
          gcongr
          · exact le_div_self (norm_nonneg _) ha ha1
          · exact hXa j
      _ = _ := by ring
  have hser := hS0.series hGc hGb
  have e : smooth φ om w' a X = fun y => (∑' j, mass 𝓛 om a j * G j y) + ((smooth φ om w' a (fun _ : Fin N × 𝓛 => 0) y - 1) + 1) := by
    funext y
    have h1 := summable_smooth hSX hφ ha ha1 y
    have h2 := summable_smooth hS0 hφ ha ha1 y
    rw [sub_add_cancel, smooth, smooth, ← Summable.tsum_add ((h1.sub h2).congr fun j => ?_) h2]
    · refine tsum_congr fun j => ?_
      simp only [hG, add_zero, sub_sub]; ring
    · simp only [hG, add_zero, sub_sub]; ring
  have hc2 : ContDiff ℝ ∞ (fun y => smooth φ om w' a (fun _ : Fin N × 𝓛 => 0) y - 1) := hB0.contDiff
  refine ⟨by rw [e]; exact hser.1.add (hc2.add contDiff_const), fun i hi y => ?_⟩
  have e2 : (fun y => smooth φ om w' a X y - 1) = (fun y => ∑' j, mass 𝓛 om a j * G j y) + fun y => smooth φ om w' a (fun _ : Fin N × 𝓛 => 0) y - 1 := by
    rw [e]; funext y; simp only [Pi.add_apply]; ring
  rw [e2, iteratedFDeriv_add_apply (hser.1.of_le (by exact_mod_cast le_top)).contDiffAt (hc2.of_le (by exact_mod_cast le_top)).contDiffAt]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖iteratedFDeriv ℝ i (fun y => ∑' j, mass 𝓛 om a j * G j y) y‖ ≤ C₂ * C₃ * (a⁻¹ ^ (k + 1) * r) := by
    have hw := (hsw w' a (fun _ => 0) hw1 ha (fun _ => by simp [ha.le]) y).1
    have e3 : ∀ j, mass 𝓛 om a j * (C₂ * a⁻¹ ^ (d + i + 1) * (1 + ‖y - (pos 𝓛 w' a j + 0)‖ / a)⁻¹ ^ (d + 1) * r) =
        C₂ * a⁻¹ ^ (d + i + 1) * r * (mass 𝓛 om a j * (1 + ‖y - (pos 𝓛 w' a j + 0)‖ / a)⁻¹ ^ (d + 1)) := fun j => by ring
    refine (hS0.norm_series_le hGc hGb (b := fun j => C₂ * a⁻¹ ^ (d + i + 1) * (1 + ‖y - (pos 𝓛 w' a j + 0)‖ / a)⁻¹ ^ (d + 1) * r) ?_ fun j => ?_).trans ?_
    · simp_rw [e3]; exact hw.1.mul_left _
    · rw [hGd]; exact (hk a ha i hi _ _ (hXa j)).trans (by gcongr; exact hX j)
    · simp_rw [e3]; rw [tsum_mul_left]
      calc _ ≤ C₂ * a⁻¹ ^ (d + i + 1) * r * (C₃ * a ^ d) := by gcongr; exact hw.2
        _ = C₂ * C₃ * (a⁻¹ ^ (i + 1) * r) * (a⁻¹ ^ d * a ^ d) := by rw [add_assoc, pow_add]; ring
        _ = C₂ * C₃ * (a⁻¹ ^ (i + 1) * r) := by rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, mul_one]
        _ ≤ _ := by gcongr
  have hB : ‖iteratedFDeriv ℝ i (fun y => smooth φ om w' a (fun _ : Fin N × 𝓛 => 0) y - 1) y‖ ≤ (1 + s') ^ k * C₁ * (a⁻¹ ^ k * t) := by
    refine (hB0.norm_iteratedFDeriv_le (by positivity) (by positivity) i y).trans ?_
    calc _ ≤ ((1 + s') * a⁻¹) ^ i * (C₁ * t) := by gcongr; rw [div_eq_mul_inv]; gcongr; linarith
      _ ≤ ((1 + s') * a⁻¹) ^ k * (C₁ * t) := by gcongr; exact one_le_mul_of_one_le_of_one_le (by linarith) hai
      _ = _ := by rw [mul_pow]; ring
  have h5 : 0 ≤ a⁻¹ ^ k * t := by positivity
  have h6 : 0 ≤ a⁻¹ ^ (k + 1) * r := by positivity
  have h7 : 0 ≤ (1 + s') ^ k * C₁ := by positivity
  have h8 : 0 ≤ C₂ * C₃ := by positivity
  nlinarith
end SGF.Cut
