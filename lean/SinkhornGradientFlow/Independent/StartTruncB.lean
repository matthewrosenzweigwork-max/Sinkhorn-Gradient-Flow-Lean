module

public import SinkhornGradientFlow.Independent.StartTrunc

/-! # The truncation `v̂` of the profile (lines 17306 to 17334) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- the error of the truncation at one time -/
lemma trunc_error {B α T H M : ℝ} {v v₁ : ℝ → ℝ → EuclideanSpace ℝ ι} (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05)
    (α0 : 0 < α) (H0 : 0 ≤ H) (hH : ∀ s, 0 ≤ s → |deriv chiH s| ≤ H) (cv : Continuous (Function.uncurry v))
    (cv₁ : Continuous (Function.uncurry v₁)) {τ : ℝ} (iv : Integrable (v τ) (gaussianReal 0 1))
    (iv₁ : Integrable (v₁ τ) (gaussianReal 0 1)) (cen : ∫ u, v τ u ∂gaussianReal 0 1 = 0)
    (m1 : ∫ u, v₁ τ u ∂gaussianReal 0 1 = 0)
    (hS : eLpNorm (v τ) 40 (gaussianReal 0 1) + eLpNorm (v₁ τ) 40 (gaussianReal 0 1)
      ≤ ENNReal.ofReal (M * ell B α T τ)) :
    eLpNorm (fun u => (trW B α T v τ u - ∫ x, trW B α T v τ x ∂gaussianReal 0 1) - v τ u) 2 (gaussianReal 0 1) +
        eLpNorm (fun u => (trW1 B α T v v₁ τ u - ∫ x, trW1 B α T v v₁ τ x ∂gaussianReal 0 1) - v₁ τ u) 2
          (gaussianReal 0 1)
      ≤ ENNReal.ofReal ((2 * ((1 + 4 * H) * (2 * max M 0) ^ 20 + (2 + 2 * H) * (max M 0 * (2 * max M 0) ^ 19)))
          * ell B α T τ ^ (1.95 : ℝ)) := by
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 0 := ⟨_, rfl⟩
  rw [← hM']
  have M'0 : 0 ≤ M' := hM' ▸ le_max_right _ _
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = ell B α T τ := ⟨_, rfl⟩
  rw [← hℓ] at hS ⊢
  have ℓ0 : 0 < ℓ := hℓ ▸ ell_pos α0
  obtain ⟨s, hs⟩ : ∃ s, s = trS B α T τ := ⟨_, rfl⟩
  have sℓ : s = ℓ ^ (0.95 : ℝ) := by rw [hs, hℓ, trS]
  have s0 : 0 < s := hs ▸ trS_pos α0 τ
  have q : s ≠ 0 := s0.ne'
  have Mℓ : 0 ≤ M' * ℓ := mul_nonneg M'0 ℓ0.le
  have hb : eLpNorm (v τ) 40 (gaussianReal 0 1) + eLpNorm (v₁ τ) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal (M' * ℓ) :=
    hS.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hM' ▸ le_max_left _ _) ℓ0.le))
  have cvτ : Continuous (v τ) := cv.comp (Continuous.prodMk_right τ)
  have cv₁τ : Continuous (v₁ τ) := cv₁.comp (Continuous.prodMk_right τ)
  obtain ⟨E, hE⟩ : ∃ E : Set ℝ, E = {u | s / 2 < ‖v τ u‖} := ⟨_, rfl⟩
  have mE : MeasurableSet E := hE ▸ measurableSet_lt measurable_const cvτ.norm.measurable
  have γE : gaussianReal 0 1 E ≤ ENNReal.ofReal ((2 * M') ^ 40 * ℓ ^ 2) := by
    rw [hE]
    refine (measure_large_le cvτ.aestronglyMeasurable (half_pos s0) Mℓ (le_self_add.trans hb)).trans (le_of_eq ?_)
    have e : M' * ℓ / (s / 2) = (2 * M') * ℓ ^ (0.05 : ℝ) := by
      have e : ℓ ^ (0.05 : ℝ) = ℓ / s := by
        have t : (0.05 : ℝ) = 1 - 0.95 := by norm_num
        rw [t, Real.rpow_sub ℓ0, Real.rpow_one, sℓ]
      rw [e]
      field_simp
    have p : (ℓ ^ (0.05 : ℝ)) ^ 40 = ℓ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ℓ0.le, ← Real.rpow_natCast ℓ 2]
      congr 1
      norm_num
    rw [e, mul_pow, p]
  obtain ⟨half, big⟩ := rpow_measure_le (mul_nonneg two_pos.le M'0) ℓ0 γE
  -- outside `E` nothing changes
  have out : ∀ u ∉ E, trW B α T v τ u = v τ u ∧ trW1 B α T v v₁ τ u = v₁ τ u := by
    intro u hu
    rw [hE] at hu
    have n : ‖v τ u‖ ≤ s / 2 := not_lt.1 hu
    have nz : ‖s⁻¹ • v τ u‖ ≤ 1 / 2 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_le_iff₀ s0]
      linarith
    obtain ⟨c1, c2⟩ := chi_small nz
    refine ⟨?_, ?_⟩
    · rw [trW, ← hs, c1, smul_smul, mul_inv_cancel₀ q, one_smul]
    · rw [trW1, ← hs, c2, c2, c1, sub_self, smul_zero, zero_add]
  have d0 : ∀ u, ‖trW B α T v τ u - v τ u‖ ≤ E.indicator (fun u => s + 1 * ‖v τ u‖) u := fun u => by
    by_cases hu : u ∈ E
    · rw [indicator_of_mem hu, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hs ▸ norm_trW_le α0 τ u) le_rfl)
    · rw [indicator_of_notMem hu, (out u hu).1, sub_self, norm_zero]
  have d1 : ∀ u, ‖trW1 B α T v v₁ τ u - v₁ τ u‖ ≤ E.indicator (fun u => 4 * H * s + (2 + 2 * H) * ‖v₁ τ u‖) u := fun u => by
    by_cases hu : u ∈ E
    · rw [indicator_of_mem hu]
      have h : ‖trW1 B α T v v₁ τ u‖ ≤ 4 * H * s + (1 + 2 * H) * ‖v₁ τ u‖ := hs ▸ norm_trW1_le hB1 hB2 α0 H0 hH τ u
      refine (norm_sub_le _ _).trans ((add_le_add h le_rfl).trans (le_of_eq ?_))
      ring
    · rw [indicator_of_notMem hu, (out u hu).2, sub_self, norm_zero]
  have mv := cvτ.aestronglyMeasurable (μ := gaussianReal 0 1)
  have mv₁ := cv₁τ.aestronglyMeasurable (μ := gaussianReal 0 1)
  have iW := integrable_trW (B := B) (T := T) α0 cv τ
  have iW1 := integrable_trW1 (T := T) hB1 hB2 α0 H0 hH cv cv₁ iv₁
  have mf0 : AEStronglyMeasurable (fun u => trW B α T v τ u - v τ u) (gaussianReal 0 1) := iW.aestronglyMeasurable.sub mv
  have mf1 : AEStronglyMeasurable (fun u => trW1 B α T v v₁ τ u - v₁ τ u) (gaussianReal 0 1) :=
    iW1.aestronglyMeasurable.sub mv₁
  have H4 : 0 ≤ 4 * H * s := mul_nonneg (mul_nonneg (by norm_num) H0) s0.le
  have L0 := eLpNorm_le_of_indicator mE mf0 mv s0.le zero_le_one d0
  have L1 := eLpNorm_le_of_indicator mE mf1 mv₁ H4 (by positivity : (0 : ℝ) ≤ 2 + 2 * H) d1
  rw [ENNReal.ofReal_one, one_mul] at L0
  have e0 : (fun u => (trW B α T v τ u - ∫ x, trW B α T v τ x ∂gaussianReal 0 1) - v τ u)
      = fun u => (trW B α T v τ u - v τ u) - ∫ x, (trW B α T v τ x - v τ x) ∂gaussianReal 0 1 := funext fun u => by
    rw [integral_sub iW iv, cen, sub_zero]
    abel
  have e1 : (fun u => (trW1 B α T v v₁ τ u - ∫ x, trW1 B α T v v₁ τ x ∂gaussianReal 0 1) - v₁ τ u)
      = fun u => (trW1 B α T v v₁ τ u - v₁ τ u) - ∫ x, (trW1 B α T v v₁ τ x - v₁ τ x) ∂gaussianReal 0 1 :=
    funext fun u => by
      rw [integral_sub iW1 iv₁, m1, sub_zero]
      abel
  rw [e0, e1]
  refine (add_le_add ((eLpNorm_sub_integral_le mf0).trans (mul_le_mul_right L0 _))
    ((eLpNorm_sub_integral_le mf1).trans (mul_le_mul_right L1 _))).trans ?_
  obtain ⟨g2, hg2⟩ : ∃ h, h = gaussianReal 0 1 E ^ ((1 : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨g4, hg4⟩ : ∃ h, h = gaussianReal 0 1 E ^ ((19 : ℝ) / 40) := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ n, n = eLpNorm (v τ) 40 (gaussianReal 0 1) := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ n, n = eLpNorm (v₁ τ) 40 (gaussianReal 0 1) := ⟨_, rfl⟩
  rw [← hg2, ← hg4, ← hn0, ← hn1]
  rw [← hg2] at half
  rw [← hg4] at big
  rw [← hn0, ← hn1] at hb
  have k1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + 2 * H) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have sum : n0 + ENNReal.ofReal (2 + 2 * H) * n1 ≤ ENNReal.ofReal (2 + 2 * H) * ENNReal.ofReal (M' * ℓ) := by
    refine le_trans ?_ (mul_le_mul_right hb _)
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left zero_le k1) le_rfl
  have split : ENNReal.ofReal s + ENNReal.ofReal (4 * H * s) = ENNReal.ofReal ((1 + 4 * H) * s) := by
    rw [← ENNReal.ofReal_add s0.le H4]
    congr 1
    ring
  have collect : 2 * (ENNReal.ofReal s * g2 + n0 * g4) + 2 * (ENNReal.ofReal (4 * H * s) * g2
        + ENNReal.ofReal (2 + 2 * H) * (n1 * g4))
      = 2 * (ENNReal.ofReal ((1 + 4 * H) * s) * g2 + (n0 + ENNReal.ofReal (2 + 2 * H) * n1) * g4) := by
    rw [← split]
    ring
  rw [collect]
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right half _) (mul_le_mul' sum big)) _).trans (le_of_eq ?_)
  have a0 : 0 ≤ (1 + 4 * H) * s := mul_nonneg (by linarith) s0.le
  have b0 : 0 ≤ (2 * M') ^ 20 * ℓ := mul_nonneg (by positivity) ℓ0.le
  have c0 : (0 : ℝ) ≤ 2 + 2 * H := by linarith
  have d0' : 0 ≤ (2 * M') ^ 19 * ℓ ^ (0.95 : ℝ) := mul_nonneg (by positivity) (Real.rpow_nonneg ℓ0.le _)
  have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  rw [two, ← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul (mul_nonneg c0 Mℓ),
    ← ENNReal.ofReal_add (mul_nonneg a0 b0) (mul_nonneg (mul_nonneg c0 Mℓ) d0'), ← ENNReal.ofReal_mul two_pos.le]
  congr 1
  have p : ℓ ^ (1.95 : ℝ) = ℓ ^ (0.95 : ℝ) * ℓ := by
    have t : (1.95 : ℝ) = 0.95 + 1 := by norm_num
    rw [t, Real.rpow_add ℓ0, Real.rpow_one]
  rw [p, sℓ]
  ring

/-- **l. 17306–17334**: the truncation `v̂`; `C M` is the constant if `v` and its derivative are at most `M ℓ` in `L^40`; both are
assumed locally bounded in time in `L^40`, as they are for `profile` -/
theorem truncated_profile (ι : Type) [Fintype ι] {B : ℝ} (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) : ∃ C : ℝ → ℝ,
    ∀ α ∈ Ioc (0 : ℝ) 1, ∀ (T : ℝ) (v v₁ : ℝ → ℝ → EuclideanSpace ℝ ι), Continuous (Function.uncurry v) →
      Continuous (Function.uncurry v₁) → (∀ τ u, HasDerivAt (fun s => v s u) (v₁ τ u) τ) → (∀ τ u, v τ (-u) = v τ u) →
      (∀ τ, ∫ u, v τ u ∂gaussianReal 0 1 = 0) → (∀ r, ∃ M : ℝ, ∀ τ ∈ Icc r T,
        eLpNorm (v τ) 40 (gaussianReal 0 1) + eLpNorm (v₁ τ) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal M) →
      ∃ vh vh₁ : ℝ → ℝ → EuclideanSpace ℝ ι, Measurable (Function.uncurry vh) ∧ Measurable (Function.uncurry vh₁) ∧
        (∀ τ ≤ T, (∀ u, vh τ (-u) = vh τ u) ∧ ∫ u, vh τ u ∂gaussianReal 0 1 = 0 ∧
          ∀ u, ‖vh τ u‖ ≤ 2 * ell B α T τ ^ (0.95 : ℝ)) ∧
        (∀ r τ u, r ≤ τ → τ ≤ T → IntervalIntegrable (fun s => vh₁ s u) volume r τ ∧
          vh τ u = vh r u + ∫ s in r..τ, vh₁ s u) ∧
        ∀ (M : ℝ) (S : Set ℝ), S ⊆ Iic T →
          (∀ τ ∈ S, eLpNorm (v τ) 40 (gaussianReal 0 1) + eLpNorm (v₁ τ) 40 (gaussianReal 0 1) ≤
            ENNReal.ofReal (M * ell B α T τ)) →
          ∀ᵐ τ, τ ∈ S → eLpNorm (fun u => vh τ u - v τ u) 2 (gaussianReal 0 1) +
            eLpNorm (fun u => vh₁ τ u - v₁ τ u) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (C M * ell B α T τ ^ (1.95 : ℝ)) := by
  obtain ⟨H, H0, hH⟩ := exists_deriv_chiH_bound
  refine ⟨fun M => 2 * ((1 + 4 * H) * (2 * max M 0) ^ 20 + (2 + 2 * H) * (max M 0 * (2 * max M 0) ^ 19)),
    fun α hα T v v₁ cv cv₁ dv even cen loc => ?_⟩
  have α0 := hα.1
  have loc' : LocBdd T v v₁ := loc
  have cW := continuous_trW (B := B) (T := T) α0 cv
  have mW1 := measurable_trW1 (B := B) (T := T) α0 cv cv₁
  have mE0 : Measurable fun τ => ∫ u, trW B α T v τ u ∂gaussianReal 0 1 :=
    (cW.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)).measurable
  have mE1 : Measurable fun τ => ∫ u, trW1 B α T v v₁ τ u ∂gaussianReal 0 1 :=
    (mW1.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)).measurable
  refine ⟨fun τ u => trW B α T v τ u - ∫ x, trW B α T v τ x ∂gaussianReal 0 1,
    fun τ u => trW1 B α T v v₁ τ u - ∫ x, trW1 B α T v v₁ τ x ∂gaussianReal 0 1,
    cW.measurable.sub (mE0.comp measurable_fst), mW1.sub (mE1.comp measurable_fst),
    fun τ _ => ⟨fun u => ?_, ?_, fun u => ?_⟩, fun r τ u rτ τT => ?_, fun M S SS hS => ?_⟩
  · have p : trW B α T v τ (-u) = trW B α T v τ u := by rw [trW, trW, even]
    exact congrArg (· - _) p
  · rw [integral_sub (integrable_trW α0 cv τ) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  · have a : ‖∫ x, trW B α T v τ x ∂gaussianReal 0 1‖ ≤ trS B α T τ := by
      refine (norm_integral_le_of_norm_le_const (.of_forall (norm_trW_le α0 τ))).trans (le_of_eq ?_)
      rw [probReal_univ, mul_one]
    have e : ell B α T τ ^ (0.95 : ℝ) = trS B α T τ := rfl
    rw [e, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_trW_le α0 τ u) a)
  · obtain ⟨ii, p⟩ := trW_prim (T := T) hB1 hB2 α0 H0 hH cv cv₁ dv u rτ
    obtain ⟨jj, q⟩ := trW_mean hB1 hB2 α0 H0 hH cv cv₁ dv loc' rτ τT
    refine ⟨ii.sub jj, ?_⟩
    have key : ∀ (a b c d : EuclideanSpace ℝ ι) (f g : ℝ → EuclideanSpace ℝ ι), IntervalIntegrable f volume r τ →
        IntervalIntegrable g volume r τ → a - b = ∫ x in r..τ, f x → ∫ x in r..τ, g x = c - d →
        a - c = (b - d) + ∫ x in r..τ, (f x - g x) := by
      intro a b c d f g hf hg h1 h2
      rw [intervalIntegral.integral_sub hf hg, ← h1, h2]
      abel
    exact key _ _ _ _ _ _ ii jj p q
  · have ne : ∀ᵐ τ : ℝ, τ ≠ T := by
      simp [ae_iff]
    filter_upwards [ae_integral_deriv_eq_zero cv cv₁ dv cen hB1 hB2 loc', ne] with τ h1 h2 τS
    have τT : τ < T := lt_of_le_of_ne (SS τS) h2
    obtain ⟨iv, iv₁⟩ := integrable_of_locBdd cv cv₁ loc' τT.le
    exact trunc_error hB1 hB2 α0 H0 hH cv cv₁ iv iv₁ (cen τ) (h1 τT) (hS τ τS)

end SGF.StartText
