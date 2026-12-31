module
public import SinkhornGradientFlow.Independent.EndSetup
import SinkhornGradientFlow.Independent.ChangeThm
import SinkhornGradientFlow.Flow.ReferenceTarget
import SinkhornGradientFlow.Flow.LabelProduct
import SinkhornGradientFlow.Flow.ClipVelocity
import SinkhornGradientFlow.Flow.EndClip

/-! # The residual of the comparison trajectory, l. 18380–18399 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

theorem eventually_le_cutL {Λ : ℝ} (hΛ : 0 < Λ) (M : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), M ≤ cutL Λ t := by
  have h1 : Tendsto (fun t : ℝ => √(Real.log (1 / t))) (𝓝[>] 0) atTop := by
    refine Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ?_)
    exact (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun t => (one_div t).symm
  exact (h1.const_mul_atTop hΛ).eventually (eventually_ge_atTop M)

variable {J e e' : ℕ} [NeZero J]

/-- the constant that bounds all positions of the orbits -/
def Setup.size (D : Setup J e e') (K : ℝ) : ℝ := max K 1 + ∑ i, ‖D.S.x i‖ + ∑ j, ‖D.S'.x j‖

theorem Setup.le_size (D : Setup J e e') (K : ℝ) : max K 1 ≤ D.size K ∧ (∀ i, max K 1 + ‖D.S.x i‖ ≤ D.size K) ∧ ∀ j, max K 1 + ‖D.S'.x j‖ ≤ D.size K := by
  have h1 : 0 ≤ ∑ i, ‖D.S.x i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ ∑ j, ‖D.S'.x j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨by unfold Setup.size; linarith, fun i => ?_, fun j => ?_⟩
  · have := Finset.single_le_sum (f := fun i => ‖D.S.x i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    unfold Setup.size; linarith
  · have := Finset.single_le_sum (f := fun j => ‖D.S'.x j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    unfold Setup.size; linarith

theorem Setup.size_pos (D : Setup J e e') (K : ℝ) : 1 ≤ D.size K := (le_max_right _ _).trans (D.le_size K).1

/-- the exponential ends of a curve bound all its positions -/
theorem bounds_of_ends {V : Type} [NormedAddCommGroup V] {z : ℝ → V} {x : V} {K : ℝ}
    (h : ∀ T ≥ 0, ‖z (-T)‖ ≤ K * Real.exp (-0.98 * T) ∧ ‖z T - x‖ ≤ K * Real.exp (-1.85 * T)) (τ : ℝ) :
    ‖z τ‖ ≤ max K 1 + ‖x‖ ∧ (τ ≤ 0 → ‖z τ‖ ≤ max K 1 * Real.exp (0.98 * τ)) := by
  have hK : 0 ≤ max K 1 := zero_le_one.trans (le_max_right _ _)
  have h1 : τ ≤ 0 → ‖z τ‖ ≤ max K 1 * Real.exp (0.98 * τ) := fun hτ => by
    have := (h (-τ) (by linarith)).1
    rw [neg_neg, show -0.98 * -τ = 0.98 * τ by ring] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine ⟨?_, h1⟩
  rcases le_total τ 0 with hτ | hτ
  · refine (h1 hτ).trans ?_
    have : Real.exp (0.98 * τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [norm_nonneg x]
  · have h2 := (h τ hτ).2
    have : Real.exp (-1.85 * τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : K * Real.exp (-1.85 * τ) ≤ max K 1 :=
      (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.exp_pos _).le).trans (mul_le_of_le_one_right hK this)
    calc ‖z τ‖ = ‖(z τ - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)

theorem Setup.OrbitPair.bounds {D : Setup J e e'} {K t : ℝ} {ε : Coeff} {Z : ℝ → Fin D.S.n → Blk J e} {Z' : ℝ → Fin D.S'.n → Blk J e'}
    (h : D.OrbitPair K t ε Z Z') (τ : ℝ) :
    (∀ i, ‖Z τ i‖ ≤ D.size K ∧ (τ ≤ 0 → ‖Z τ i‖ ≤ max K 1 * Real.exp (0.98 * τ))) ∧
      ∀ j, ‖Z' τ j‖ ≤ D.size K ∧ (τ ≤ 0 → ‖Z' τ j‖ ≤ max K 1 * Real.exp (0.98 * τ)) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have := bounds_of_ends (z := fun τ => Z τ i) (fun T hT => h.ends₁ T hT i) τ
    exact ⟨this.1.trans ((D.le_size K).2.1 i), this.2⟩
  · have := bounds_of_ends (z := fun τ => Z' τ j) (fun T hT => h.ends₂ T hT j) τ
    exact ⟨this.1.trans ((D.le_size K).2.2 j), this.2⟩

theorem rpow_two_mul_le {L C Kr : ℝ} (hL : 0 ≤ L) (hC : 2 * |C| ≤ Kr) : (1 + 2 * L) ^ C ≤ (1 + L) ^ Kr := by
  calc (1 + 2 * L) ^ C ≤ (1 + 2 * L) ^ |C| := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self C)
    _ ≤ ((1 + L) ^ (2 : ℝ)) ^ |C| := Real.rpow_le_rpow (by positivity) (by rw [Real.rpow_two]; nlinarith) (abs_nonneg _)
    _ = (1 + L) ^ (2 * |C|) := by rw [← Real.rpow_mul (by positivity)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hC

/-- **l. 18380–18399**: the residual of `R` in the scaled time at `p_t` -/
theorem path_residual (D : Setup J e e') {Λ : ℝ} (hΛ : 1000 ≤ Λ) (K : ℝ) :
    ∃ Kr : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ Z Z', D.OrbitPair K t ε Z Z' → ∀ τ : ℝ, ∀ q : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')),
      q.meas = (labelMeasure D.B D.S D.S').map (D.path Z Z' (cutL Λ t) τ) → ∀ i j, ∀ x ∈ Icc (-cutL Λ t) (cutL Λ t),
        ‖ε.1 • velocity ε q (D.p t) (joint (Z τ i) (Z' τ j) x) -
            joint (deriv (fun s => Z s i) τ) (deriv (fun s => Z' s j) τ) 0‖ ≤
          t ^ 20000 + Kr * t ^ 47 * (1 + cutL Λ t) ^ Kr * min 1 (Real.exp (47 * 0.98 * τ)) := by
  obtain ⟨a, C₁, ha, HR⟩ := D.exists_reference
  obtain ⟨t₀, t0, ⟨C, HC⟩, HK⟩ := target_change (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') (2 * Λ) a C₁ ha
  obtain ⟨C', HC'⟩ := HK (D.size K)
  set K' := max K 1
  have hK' : 1 ≤ K' := le_max_right _ _
  have hK47 : 1 ≤ K' ^ 47 := one_le_pow₀ hK'
  set A := |C| + |C'|
  have hA : 0 ≤ A := by positivity
  have hAK : 2 * A ≤ 2 * A * K' ^ 47 := le_mul_of_one_le_right (by positivity) hK47
  refine ⟨2 * A * K' ^ 47, ?_⟩
  filter_upwards [clip_velocity_le D.pair.pos D.pair.lt hΛ, eventually_le_cutL (Λ := Λ) (by linarith) (2 * D.size K), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds t0), eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds D.time_pos)] with t hclip hcut h0 ht0 ht1
    ε hε Z Z' hO τ q hq i j x hx
  have h0 : 0 < t := h0
  have ht0 : t < t₀ := ht0
  have hs := D.size_pos K
  have hL : 0 ≤ cutL Λ t := by linarith
  obtain ⟨m₁, m₂, p₀, hp₀, g₀, gt, hraw, hcond⟩ := HR t ⟨h0, ht1⟩
  obtain ⟨q₁, hq₁, hd₁⟩ := hO.orbit₁
  obtain ⟨q₂, hq₂, hd₂⟩ := hO.orbit₂
  obtain ⟨q₃, g, hg, hq₃⟩ := exists_clip_law D.B (cutL Λ t) hL
  obtain ⟨-, hv⟩ := hclip ε hε q₃ g hg hq₃
  have hxa : |x| ≤ cutL Λ t := abs_le.2 hx
  obtain ⟨b₁, b₂⟩ := hO.bounds τ
  set z := joint (Z τ i) (Z' τ j) x with hz
  have hqT : q.meas = tripleLaw (q₁ τ).meas (q₂ τ).meas q₃.meas := hq.trans (by rw [hq₁, hq₂, hq₃]; exact map_joint_labels D (Z τ) (Z' τ) _)
  have hpT : p₀.meas = tripleLaw (D.p₁ t).meas (D.p₂ t).meas g.meas := by rw [hg]; exact hp₀
  have m₃ : HasGaussianMoment g.meas := by
    have := isGaussian_lineGaussian D.B
    rw [hg]; exact IsGaussian.exists_integrable_exp_sq _
  have E1 : ε.1 • velocity ε q p₀ z = joint (deriv (fun s => Z s i) τ) (deriv (fun s => Z' s j) τ) (ε.1 * velocity ε q₃ g x) := by
    rw [hz, velocity_triple ε hqT hpT m₁ m₂ m₃, smul_joint, (hd₁ τ i).deriv, (hd₂ τ j).deriv]
  have E2 : ‖ε.1 • velocity ε q p₀ z - joint (deriv (fun s => Z s i) τ) (deriv (fun s => Z' s j) τ) 0‖ ≤ t ^ 20000 := by
    rw [E1, joint_sub, sub_self, sub_self, sub_zero]
    refine (norm_joint_le _ _ _).trans ?_
    rw [norm_zero, norm_zero, zero_add, zero_add, abs_mul, abs_of_pos ε.2]
    exact hv x hx
  have hmeas : Measurable (D.path Z Z' (cutL Λ t) τ) := measurable_joint_labels (Z τ) (Z' τ) _
  have hzL : ‖z‖ ≤ 2 * cutL Λ t := (norm_joint_le _ _ _).trans (by linarith [(b₁ i).1, (b₂ j).1])
  have hsup : ∀ y ∈ q.meas.support, ‖y‖ ≤ 2 * cutL Λ t := by
    rw [hq]
    refine forall_mem_support hmeas (isClosed_le continuous_norm continuous_const) fun w => ?_
    exact (norm_joint_le _ _ _).trans (by linarith [(b₁ w.1.1).1, (b₂ w.1.2).1, abs_clip_le hL w.2])
  have hball : ∀ r, (∀ i, ‖Z τ i‖ ≤ r) → (∀ j, ‖Z' τ j‖ ≤ r) → ∀ y ∈ insert z q.meas.support, ‖blockOne y‖ ≤ r ∧ ‖blockTwo y‖ ≤ r := by
    intro r r1 r2 y hy
    rcases hy with rfl | hy
    · exact ⟨r1 i, r2 j⟩
    · rw [hq] at hy
      exact forall_mem_support hmeas (C := {y | ‖blockOne y‖ ≤ r ∧ ‖blockTwo y‖ ≤ r})
        ((isClosed_le continuous_blockOne.norm continuous_const).inter (isClosed_le continuous_blockTwo.norm continuous_const)) (fun w => ⟨r1 _, r2 _⟩) y hy
  have hOk : 2 * cutL Λ t = 2 * Λ * √(Real.log (1 / t)) ∧ 1 ≤ 2 * cutL Λ t := ⟨by rw [cutL]; ring, by linarith⟩
  have E3 : ‖condMean ε q (D.p t) z - condMean ε q p₀ z‖ ≤
      A * t ^ 48 * (1 + cutL Λ t) ^ (2 * A * K' ^ 47) * (K' ^ 47 * min 1 (Real.exp (47 * 0.98 * τ))) := by
    have ep : (K' * Real.exp (0.98 * τ)) ^ 47 = K' ^ 47 * Real.exp (47 * 0.98 * τ) := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    have pw : 0 ≤ (1 + cutL Λ t) ^ (2 * A * K' ^ 47) := by positivity
    rcases le_or_gt (K' * Real.exp (0.98 * τ)) 1 with hδ | hδ
    · have hτ : τ ≤ 0 := by
        have : Real.exp (0.98 * τ) ≤ 1 := (le_mul_of_one_le_left (Real.exp_pos _).le hK').trans hδ
        have := Real.exp_le_one_iff.1 this
        linarith
      have hm : min 1 (Real.exp (47 * 0.98 * τ)) = Real.exp (47 * 0.98 * τ) := min_eq_right (Real.exp_le_one_iff.2 (by linarith))
      refine (HC t (2 * cutL Λ t) (K' * Real.exp (0.98 * τ)) ε q (D.p t) p₀ z h0 ht0 ⟨hOk.1, hOk.2, hε, gt, g₀, hraw, hcond, hsup, hzL⟩
        (by positivity) hδ (hball _ (fun i => (b₁ i).2 hτ) fun j => (b₂ j).2 hτ)).trans ?_
      rw [hm, ← ep]
      gcongr
      · exact (le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg _))
      · exact rpow_two_mul_le hL ((by linarith [abs_nonneg C'] : 2 * |C| ≤ 2 * A).trans hAK)
    · have h1 : 1 ≤ K' ^ 47 * min 1 (Real.exp (47 * 0.98 * τ)) := by
        rw [mul_min_of_nonneg _ _ (by positivity), mul_one, ← ep]
        exact le_min hK47 (one_le_pow₀ hδ.le)
      refine (HC' t (2 * cutL Λ t) ε q (D.p t) p₀ z h0 ht0 ⟨hOk.1, hOk.2, hε, gt, g₀, hraw, hcond, hsup, hzL⟩
        (hball _ (fun i => (b₁ i).1) fun j => (b₂ j).1)).trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) h1))
      gcongr
      · exact (le_abs_self C').trans (le_add_of_nonneg_left (abs_nonneg _))
      · exact rpow_two_mul_le hL ((by linarith [abs_nonneg C] : 2 * |C'| ≤ 2 * A).trans hAK)
  have E4 : ε.1 • velocity ε q (D.p t) z - ε.1 • velocity ε q p₀ z = ε.1 • (condMean ε q (D.p t) z - condMean ε q p₀ z) := by
    rw [← smul_sub, velocity, velocity, sub_sub_sub_cancel_right]
  have E5 : ‖ε.1 • velocity ε q (D.p t) z - ε.1 • velocity ε q p₀ z‖ ≤
      2 * A * K' ^ 47 * t ^ 47 * (1 + cutL Λ t) ^ (2 * A * K' ^ 47) * min 1 (Real.exp (47 * 0.98 * τ)) := by
    rw [E4, norm_smul, Real.norm_of_nonneg ε.2.le, hε]
    refine (mul_le_mul_of_nonneg_left E3 (by positivity)).trans ?_
    have pm : 0 ≤ min 1 (Real.exp (47 * 0.98 * τ)) := le_min zero_le_one (Real.exp_pos _).le
    have pw : 0 ≤ (1 + cutL Λ t) ^ (2 * A * K' ^ 47) := by positivity
    have e : t⁻¹ * (A * t ^ 48 * (1 + cutL Λ t) ^ (2 * A * K' ^ 47) * (K' ^ 47 * min 1 (Real.exp (47 * 0.98 * τ)))) =
        A * K' ^ 47 * t ^ 47 * (1 + cutL Λ t) ^ (2 * A * K' ^ 47) * min 1 (Real.exp (47 * 0.98 * τ)) := by
      rw [pow_succ t 47]; field_simp
    rw [e]
    gcongr
    linarith
  calc _ = ‖(ε.1 • velocity ε q (D.p t) z - ε.1 • velocity ε q p₀ z) + (ε.1 • velocity ε q p₀ z - joint (deriv (fun s => Z s i) τ) (deriv (fun s => Z' s j) τ) 0)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

end SGF.EndText
