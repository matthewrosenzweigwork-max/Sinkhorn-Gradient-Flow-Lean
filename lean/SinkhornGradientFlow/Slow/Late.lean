module

public import SinkhornGradientFlow.Slow.LateTools
public import SinkhornGradientFlow.Slow.ApproachCore

/-! # Proposition C.11: confinement for all later times (l. 18312–18326) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the last coordinate is right-continuous in the supremum norm -/
theorem Run.right_cont {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) {q : ℝ} (q0 : 0 ≤ q)
    (hV : ∀ u ∈ Icc 0 T, ∀ᵐ w ∂Λ.P, |lastCoord ((R.st u).V w)| ≤ q * (1 + (R.st u).v)) {u : ℝ} (hu : u ∈ Ico 0 T) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] u, ∀ᵐ w ∂Λ.P, |(R.st r).H w - (R.st u).H w| ≤ η := by
  have P := R.path le_rfl R.time le_rfl q0 hV le_rfl
  have iv : IntervalIntegrable (fun u => q * (1 + (R.st u).v)) volume u T := (intervalIntegrable_const.add (R.integrable_v u T)).const_mul q
  have c1 : ContinuousWithinAt (fun r => ∫ x in u..r, q * (1 + (R.st x).v)) (Icc u T) u := by
    have := intervalIntegral.continuousOn_primitive_interval' iv left_mem_uIcc
    rw [uIcc_of_le hu.2.le] at this
    exact this u ⟨le_rfl, hu.2.le⟩
  have c2 : Tendsto (fun r => ∫ x in u..r, q * (1 + (R.st x).v)) (𝓝[>] u) (𝓝 0) := by
    have h := c1.tendsto
    rw [intervalIntegral.integral_same] at h
    exact h.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hu.2))
  filter_upwards [c2.eventually (ge_mem_nhds hη), Ioo_mem_nhdsGT hu.2] with r h1 h2
  exact P.mono fun w hw => (hw.1 u ⟨hu.1, hu.2.le⟩ r ⟨h2.1.le, h2.2.le⟩).trans h1

/-- the damped field depends on the position only up to null sets -/
theorem Space.g_congr (Λ : D.Space) (s : D.Selection) {H H' : Λ.Ω → ℝ} (h : ∀ᵐ w ∂Λ.P, H w = H' w) : ∀ᵐ w ∂Λ.P, Λ.g s H w = Λ.g s H' w := by
  have hc : ∀ᵐ w ∂Λ.P, ∀ α, Λ.col H α w = Λ.col H' α w := h.mono fun w hw α => by rw [Λ.col_eq, Λ.col_eq, hw]
  have e1 : ∀ α, Λ.dAt H α = Λ.dAt H' α := fun α => by
    rw [Space.dAt, Space.dAt]
    congr 1
    exact integral_congr_ae (h.mono fun w hw => by dsimp only; rw [Λ.monomialAt_pos, Λ.monomialAt_pos, hw])
  have e2 : ∀ᵐ w ∂Λ.P, Λ.U H w = Λ.U H' w := hc.mono fun w hw => by simp only [Space.U, e1, hw]
  have e3 : Λ.gram s H = Λ.gram s H' := by
    funext γ γ'
    exact integral_congr_ae (hc.mono fun w hw => by dsimp only; rw [hw, hw])
  have e4 : Λ.colAdj s H (Λ.U H) = Λ.colAdj s H' (Λ.U H') := by
    funext γ
    refine integral_congr_ae ?_
    filter_upwards [hc, e2] with w a1 a2
    rw [a1, a2]
  have e5 : Λ.theta s H = Λ.theta s H' := by
    have : Λ.m s H = Λ.m s H' := funext fun γ => e1 _
    rw [Space.theta, Space.theta, e3, e4, this]
  filter_upwards [hc, e2] with w a1 a2
  rw [Λ.g_eq, Λ.g_eq, a2, e5, Space.colMap, Space.colMap]
  simp only [a1]

theorem Space.aemeas_F (Λ : D.Space) : AEMeasurable Λ.F Λ.P := D.measurable_F.comp_aemeasurable Λ.law.aemeasurable

theorem Space.memLp_near (Λ : D.Space) {H : Λ.Ω → ℝ} {R : ℝ} (hR : 0 ≤ R) (mH : Measurable H) (h : ∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R) : MemLp H 400 Λ.P :=
  (Λ.near_F hR mH.aestronglyMeasurable h).2.1

section step

variable {s : D.Selection} {cs : ℝ} {R₀ C : ℝ}

/-- a solution of the damped equation moves with bounded speed in the supremum norm -/
theorem Space.IsSol.right_cont {Λ : D.Space} (R00 : 0 < R₀)
    (hL : ∀ (H H' : Λ.Ω → ℝ), Measurable H → Measurable H' → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R₀) → (∀ᵐ w ∂Λ.P, |H' w - Λ.F w| ≤ R₀) →
      ∀ r, (∀ᵐ w ∂Λ.P, |H w - H' w| ≤ r) → ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.g s H' w| ≤ C * r) (hF : ∀ w, Λ.g s Λ.F w = 0)
    {S : ℝ} {Φ : ℝ → Λ.Ω → ℝ} (h : Λ.IsSol (Λ.g s) S Φ) (hb : ∀ u ∈ Icc 0 S, ∀ᵐ w ∂Λ.P, |Φ u w - Λ.F w| ≤ R₀) {u : ℝ} (hu : u ∈ Ico 0 S) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] u, ∀ᵐ w ∂Λ.P, |Φ r w - Φ u w| ≤ η := by
  have S0 : 0 ≤ S := hu.1.trans hu.2.le
  -- a path that stays in the ball for all times
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → Λ.Ω → ℝ, Ψ = fun u => Φ (max 0 (min u S)) := ⟨_, rfl⟩
  have pr : ∀ u : ℝ, max 0 (min u S) ∈ Icc 0 S := fun u => ⟨le_max_left _ _, max_le S0 (min_le_right _ _)⟩
  have eΨ : ∀ u ∈ Icc 0 S, Ψ u = Φ u := fun u hu => by rw [hΨ]; dsimp only; rw [min_eq_left hu.2, max_eq_right hu.1]
  have mΨ : Measurable (Function.uncurry Ψ) := by
    rw [hΨ]; exact h.meas.comp ((measurable_const.max (measurable_fst.min measurable_const)).prodMk measurable_snd)
  have mu : ∀ u, Measurable (Φ u) := fun u => h.meas.comp measurable_prodMk_left
  have bΨ : ∀ u, ∀ᵐ w ∂Λ.P, |Ψ u w - Λ.F w| ≤ R₀ := fun u => by rw [hΨ]; exact hb _ (pr u)
  obtain ⟨x, mx, ex⟩ := Λ.exists_g s mΨ fun u => Λ.memLp_near R00.le (mΨ.comp measurable_prodMk_left) (bΨ u)
  -- the bound of the field at each time
  obtain ⟨F', mF', eF'⟩ := Λ.aemeas_F
  have hF' : ∀ᵐ w ∂Λ.P, |F' w - Λ.F w| ≤ R₀ := eF'.mono fun w hw => by rw [hw, sub_self, abs_zero]; exact R00.le
  have bg : ∀ u ∈ Icc 0 S, ∀ᵐ w ∂Λ.P, |x (u, w)| ≤ C * R₀ := fun u hu => by
    have k := hL (Ψ u) F' (mΨ.comp measurable_prodMk_left) mF' (bΨ u) hF' R₀ (by filter_upwards [bΨ u, eF'] with w a1 a2; rwa [← a2])
    filter_upwards [k, ex, Λ.g_congr s (H := F') (H' := Λ.F) (eF'.mono fun w hw => hw.symm)] with w a1 a2 a3
    rwa [a3, hF, sub_zero, a2] at a1
  have sw := ae_swap_of (P := Λ.P) (measurableSet_le mx.abs measurable_const) bg
  have key : ∀ᵐ w ∂Λ.P, ∀ r ∈ Icc u S, |Φ r w - Φ u w| ≤ C * R₀ * (r - u) := by
    filter_upwards [sw, h.eqn, ex] with w a1 a2 a3 r hr
    have hr0 : r ∈ Icc 0 S := ⟨hu.1.trans hr.1, hr.2⟩
    rw [(a2 r hr0).2, (a2 u ⟨hu.1, hu.2.le⟩).2, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (a2 r hr0).1 (a2 u ⟨hu.1, hu.2.le⟩).1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (f := fun v => Λ.g s (Φ v) w) (a := u) (b := r) (C := C * R₀) (by
      filter_upwards [a1] with v hv hi
      rw [uIoc_of_le hr.1] at hi
      have hv' : v ∈ Icc 0 S := ⟨hu.1.trans hi.1.le, hi.2.trans hr.2⟩
      rw [← eΨ v hv', a3]; exact hv hv')
    rwa [abs_of_nonneg (sub_nonneg.2 hr.1)] at this
  have c2 : Tendsto (fun r => C * R₀ * (r - u)) (𝓝[>] u) (𝓝 0) := by
    have : Continuous fun r => C * R₀ * (r - u) := by fun_prop
    have h := this.tendsto u
    rw [sub_self, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [c2.eventually (ge_mem_nhds hη), Ioo_mem_nhdsGT hu.2] with r h1 h2
  exact key.mono fun w hw => (hw r ⟨h2.1.le, h2.2.le⟩).trans h1

/-- **l. 18312–18322**: one interval: the last coordinate follows the solution of the damped equation -/
theorem Run.late_step {Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) {q τ δ₁ : ℝ} (R00 : 0 < R₀) (C0 : 0 ≤ C) (q0 : 0 ≤ q) (τ0 : 0 ≤ τ) (δ0 : 0 ≤ δ₁)
    (hV : ∀ u ∈ Icc 0 T, ∀ᵐ w ∂Λ.P, |lastCoord ((R.st u).V w)| ≤ q * (1 + (R.st u).v)) (hm : ∀ u ∈ Icc 0 T, ∀ γ, |Λ.m s (R.st u).H γ| ≤ q * τ)
    (hI : ∀ b ∈ Icc 0 T, ∀ᵐ w ∂Λ.P, ∀ u ∈ Icc b T, IntervalIntegrable (fun u => Λ.f s (R.st u).H w) volume b u ∧ |(R.st u).H w - (R.st b).H w - ∫ r in b..u, Λ.f s (R.st r).H w| ≤ (u - b + 1) * δ₁)
    (hfg : ∀ H : Λ.Ω → ℝ, Measurable H → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R₀) → ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.f s H w| ≤ C * ∑ γ, |Λ.m s H γ|)
    (hL : ∀ (H H' : Λ.Ω → ℝ), Measurable H → Measurable H' → (∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R₀) → (∀ᵐ w ∂Λ.P, |H' w - Λ.F w| ≤ R₀) →
      ∀ r, (∀ᵐ w ∂Λ.P, |H w - H' w| ≤ r) → ∀ᵐ w ∂Λ.P, |Λ.g s H w - Λ.g s H' w| ≤ C * r) (hF : ∀ w, Λ.g s Λ.F w = 0)
    {S R₁ B : ℝ} (S0 : 0 < S) (R₁R : R₁ ≤ R₀) {b : ℝ} (hb : b ∈ Icc 0 T) {Φ : ℝ → Λ.Ω → ℝ} (h : Λ.IsSol (Λ.g s) S Φ) (h0 : Φ 0 = (R.st b).H)
    (near : ∀ u ∈ Icc 0 S, ∀ᵐ w ∂Λ.P, |Φ u w - Λ.F w| < R₁ / 2) (B0 : 0 ≤ B) (hB : B * Real.exp (C * S) ≤ R₁ / 4) (small : (S + 1) * δ₁ + C * (Fintype.card s.idxR * (q * τ)) * S < B) :
    ∀ v ∈ Icc 0 (min S (T - b)), ∀ᵐ w ∂Λ.P, |(R.st (b + v)).H w - Φ v w| ≤ B * Real.exp (C * v) := by
  have T0 : 0 ≤ T - b := sub_nonneg.2 hb.2
  have S₁0 : 0 ≤ min S (T - b) := le_min S0.le T0
  have le1 : ∀ v ∈ Icc 0 (min S (T - b)), v ∈ Icc 0 S ∧ b + v ∈ Icc 0 T ∧ b + v ∈ Icc b T := fun v hv => by
    have a1 := hv.2.trans (min_le_left _ _)
    have a2 := hv.2.trans (min_le_right _ _)
    exact ⟨⟨hv.1, a1⟩, ⟨add_nonneg hb.1 hv.1, by linarith⟩, by linarith [hv.1], by linarith⟩
  have nearR : ∀ u ∈ Icc 0 S, ∀ᵐ w ∂Λ.P, |Φ u w - Λ.F w| ≤ R₀ := fun u hu => (near u hu).mono fun w hw => by linarith
  -- measurable versions of the two fields
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → Λ.Ω → ℝ, Ψ = fun u => Φ (max 0 (min u S)) := ⟨_, rfl⟩
  have pr : ∀ u : ℝ, max 0 (min u S) ∈ Icc 0 S := fun u => ⟨le_max_left _ _, max_le S0.le (min_le_right _ _)⟩
  have eΨ : ∀ u ∈ Icc 0 S, Ψ u = Φ u := fun u hu => by rw [hΨ]; dsimp only; rw [min_eq_left hu.2, max_eq_right hu.1]
  have mΨ : Measurable (Function.uncurry Ψ) := by
    rw [hΨ]; exact h.meas.comp ((measurable_const.max (measurable_fst.min measurable_const)).prodMk measurable_snd)
  have mu : ∀ u, Measurable (Φ u) := fun u => h.meas.comp measurable_prodMk_left
  obtain ⟨x, mx, ex⟩ := Λ.exists_g s mΨ fun u => Λ.memLp_near R00.le (mΨ.comp measurable_prodMk_left) (by rw [hΨ]; exact nearR _ (pr u))
  obtain ⟨g, mg, eg⟩ := R.exists_f
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Λ.Ω → ℝ, G = fun u w => g (b + u, w) - x (u, w) := ⟨_, rfl⟩
  have mG : Measurable (Function.uncurry G) := by rw [hG]; exact (mg.comp ((measurable_fst.const_add b).prodMk measurable_snd)).sub mx
  have eG : ∀ᵐ w ∂Λ.P, ∀ u ∈ Icc 0 S, G u w = Λ.f s (R.st (b + u)).H w - Λ.g s (Φ u) w := by
    filter_upwards [ex, eg] with w a1 a2 u hu
    rw [hG, a2, ← eΨ u hu, a1]
  set n : ℝ := (Fintype.card s.idxR : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have e0 : 0 ≤ C * (n * (q * τ)) := by positivity
  refine barrier_sup (P := Λ.P) (X := fun v w => (R.st (b + v)).H w - Φ v w) (G := G) mG (A := (S + 1) * δ₁) (ε := C * (n * (q * τ))) S₁0 C0 e0
    (lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) e0)) small) ?_ ?_ ?_ B0
  · filter_upwards [hI b hb, h.eqn, eG] with w a1 a2 a3 v hv
    obtain ⟨m1, m2, m3⟩ := le1 v hv
    obtain ⟨b1, b2⟩ := a1 (b + v) m3
    obtain ⟨c1, c2⟩ := a2 v m1
    have i1 : IntervalIntegrable (fun u => Λ.f s (R.st (b + u)).H w) volume 0 v := by
      have := b1.comp_add_left b
      simpa using this
    have e1 : ∫ u in (0 : ℝ)..v, Λ.f s (R.st (b + u)).H w = ∫ r in b..(b + v), Λ.f s (R.st r).H w := by
      rw [intervalIntegral.integral_comp_add_left (fun r => Λ.f s (R.st r).H w) b, add_zero]
    have e2 : ∫ u in (0 : ℝ)..v, G u w = (∫ r in b..(b + v), Λ.f s (R.st r).H w) - ∫ u in (0 : ℝ)..v, Λ.g s (Φ u) w := by
      rw [← e1, ← intervalIntegral.integral_sub i1 c1]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le m1.1] at hu
      exact a3 u ⟨hu.1, hu.2.trans m1.2⟩
    have e3 : (R.st (b + v)).H w - Φ v w = ((R.st (b + v)).H w - (R.st b).H w - ∫ r in b..(b + v), Λ.f s (R.st r).H w) + ∫ u in (0 : ℝ)..v, G u w := by
      rw [e2, c2, h0]; ring
    rw [e3]
    refine (abs_add_le _ _).trans (add_le_add (b2.trans (mul_le_mul_of_nonneg_right ?_ δ0)) le_rfl)
    rw [add_sub_cancel_left]; linarith [m1.2]
  · intro v hv hX
    obtain ⟨m1, m2, m3⟩ := le1 v hv
    have b1 : B * Real.exp (C * v) ≤ R₁ / 4 := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left m1.2 C0)) B0).trans hB
    have mH := (R.st (b + v)).last.meas
    have nH : ∀ᵐ w ∂Λ.P, |(R.st (b + v)).H w - Λ.F w| ≤ R₀ := by
      filter_upwards [hX, near v m1] with w a1 a2
      calc |(R.st (b + v)).H w - Λ.F w| = |((R.st (b + v)).H w - Φ v w) + (Φ v w - Λ.F w)| := by rw [sub_add_sub_cancel]
        _ ≤ B * Real.exp (C * v) + R₁ / 2 := (abs_add_le _ _).trans (add_le_add a1 a2.le)
        _ ≤ R₀ := by linarith
    filter_upwards [hfg _ mH nH, hL _ _ mH (mu v) nH (nearR v m1) _ hX, eG] with w a1 a2 a3
    rw [a3 v m1]
    have k1 : ∑ γ, |Λ.m s (R.st (b + v)).H γ| ≤ n * (q * τ) := (Finset.sum_le_sum fun γ _ => hm _ m2 γ).trans (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ])
    have k2 := a1.trans (mul_le_mul_of_nonneg_left k1 C0)
    calc |Λ.f s (R.st (b + v)).H w - Λ.g s (Φ v) w| = |(Λ.g s (R.st (b + v)).H w - Λ.g s (Φ v) w) - (Λ.g s (R.st (b + v)).H w - Λ.f s (R.st (b + v)).H w)| := by congr 1; ring
      _ ≤ C * (B * Real.exp (C * v)) + C * (n * (q * τ)) := (abs_sub _ _).trans (add_le_add a2 k2)
      _ = _ := add_comm _ _
  · intro u hu η hη
    have hu1 : u < S := hu.2.trans_le (min_le_left _ _)
    have hu2 : u < T - b := hu.2.trans_le (min_le_right _ _)
    have k1 := R.right_cont q0 hV (u := b + u) ⟨add_nonneg hb.1 hu.1, by linarith⟩ (half_pos hη)
    have k2 := h.right_cont R00 hL hF nearR ⟨hu.1, hu1⟩ (half_pos hη)
    have k3 : Tendsto (fun r => b + r) (𝓝[>] u) (𝓝[>] (b + u)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact add_lt_add_right hr b
    filter_upwards [k3.eventually k1, k2] with r a1 a2
    filter_upwards [a1, a2] with w b1 b2
    calc |(R.st (b + r)).H w - Φ r w - ((R.st (b + u)).H w - Φ u w)| = |((R.st (b + r)).H w - (R.st (b + u)).H w) - (Φ r w - Φ u w)| := by congr 1; ring
      _ ≤ η / 2 + η / 2 := (abs_sub _ _).trans (add_le_add b1 b2)
      _ = η := add_halves η

end step

end SGF.SlowText.Data
