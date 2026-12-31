module

public import SinkhornGradientFlow.Slow.IntegralEq
public import SinkhornGradientFlow.Slow.CurveCut
public import SinkhornGradientFlow.Slow.RhoCurve

/-! # Proposition C.11: the integral equation on long intervals and the comparison with `Y^L` (l. 18170–18202) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- summation over intervals of length one -/
theorem chain_unit {f H : ℝ → ℝ} {a T δ : ℝ} (ha : a ≤ T)
    (h : ∀ n : ℕ, ∀ y ∈ Icc (min (a + n) T) (min (a + n + 1) T), IntervalIntegrable f volume (min (a + n) T) y ∧ |H y - H (min (a + n) T) - ∫ u in (min (a + n) T)..y, f u| ≤ δ) :
    ∀ u ∈ Icc a T, IntervalIntegrable f volume a u ∧ |H u - H a - ∫ r in a..u, f r| ≤ (u - a + 1) * δ := by
  have key : ∀ n : ℕ, ∀ u ∈ Icc a T, u ≤ a + n → IntervalIntegrable f volume a u ∧ |H u - H a - ∫ r in a..u, f r| ≤ n * δ := by
    intro n
    induction n with
    | zero =>
      intro u hu h1
      obtain rfl : u = a := le_antisymm (by simpa using h1) hu.1
      simp
    | succ n ih =>
      intro u hu h1
      rcases le_total u (a + n) with h2 | h2
      · obtain ⟨i1, i2⟩ := ih u hu h2
        refine ⟨i1, i2.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) ?_)⟩
        have := (h 0 (min (a + (0 : ℕ)) T) ⟨le_rfl, min_le_min_right _ (by linarith)⟩).2
        exact (abs_nonneg _).trans this
      · have e1 : min (a + n) T = a + n := min_eq_left (h2.trans hu.2)
        obtain ⟨i1, i2⟩ := ih (a + n) ⟨by linarith [n.cast_nonneg (α := ℝ)], h2.trans hu.2⟩ le_rfl
        have h3 := h n u ⟨by rw [e1]; exact h2, le_min (by push_cast at h1; linarith) hu.2⟩
        rw [e1] at h3
        refine ⟨i1.trans h3.1, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals i1 h3.1]
        have e2 : H u - H a - ((∫ r in a..(a + n), f r) + ∫ r in (a + n)..u, f r) = (H (a + n) - H a - ∫ r in a..(a + n), f r) + (H u - H (a + n) - ∫ r in (a + n)..u, f r) := by ring
        rw [e2]
        refine (abs_add_le _ _).trans ((add_le_add i2 h3.2).trans (le_of_eq (by push_cast; ring)))
  intro u hu
  obtain ⟨i1, i2⟩ := key ⌈u - a⌉₊ u hu (by linarith [Nat.le_ceil (u - a)])
  refine ⟨i1, i2.trans (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (sub_nonneg.2 hu.1)).le ?_)⟩
  exact (abs_nonneg _).trans (h 0 (min (a + (0 : ℕ)) T) ⟨le_rfl, min_le_min_right _ (by linarith)⟩).2

section run

variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T)

theorem Run.memLp_H (u : ℝ) : MemLp (R.st u).H 400 Λ.P := (R.st u).last.memLp

theorem Run.integral_from {δ : ℝ} (h : ∀ b c, 0 ≤ b → b ≤ c → c ≤ T → c ≤ b + 1 → ∀ᵐ w ∂Λ.P, ∀ y ∈ Icc b c,
      IntervalIntegrable (fun u => Λ.f s (R.st u).H w) volume b y ∧ |(R.st y).H w - (R.st b).H w - ∫ u in b..y, Λ.f s (R.st u).H w| ≤ δ) {a : ℝ} (ha : a ∈ Icc 0 T) :
    ∀ᵐ w ∂Λ.P, ∀ u ∈ Icc a T, IntervalIntegrable (fun u => Λ.f s (R.st u).H w) volume a u ∧ |(R.st u).H w - (R.st a).H w - ∫ r in a..u, Λ.f s (R.st r).H w| ≤ (u - a + 1) * δ := by
  have k : ∀ᵐ w ∂Λ.P, ∀ n : ℕ, ∀ y ∈ Icc (min (a + n) T) (min (a + n + 1) T), IntervalIntegrable (fun u => Λ.f s (R.st u).H w) volume (min (a + n) T) y ∧
      |(R.st y).H w - (R.st (min (a + n) T)).H w - ∫ u in (min (a + n) T)..y, Λ.f s (R.st u).H w| ≤ δ := by
    refine ae_all_iff.2 fun n => h _ _ (le_min (add_nonneg ha.1 n.cast_nonneg) (ha.1.trans ha.2)) (min_le_min_right _ (by linarith)) (min_le_right _ _) ?_
    rcases le_total (a + n) T with h1 | h1
    · rw [min_eq_left h1]; exact min_le_left _ _
    · rw [min_eq_right h1]; exact (min_le_right _ _).trans (by linarith)
  exact k.mono fun w hw => chain_unit (H := fun u => (R.st u).H w) ha.2 hw

/-- the projected field agrees with a function that is measurable in time and label -/
theorem Run.exists_f : ∃ g : ℝ × Λ.Ω → ℝ, Measurable g ∧ ∀ᵐ w ∂Λ.P, ∀ u, Λ.f s (R.st u).H w = g (u, w) := by
  obtain ⟨x, mx, ex⟩ := Λ.exists_col R.measH
  have m1 := measurable_comb (Ω := Λ.Ω) (orders J e e' 49 49) (fun α => Λ.meas_coefU R.measH α) mx
  have m2 := measurable_comb (Ω := Λ.Ω) (Finset.univ : Finset s.idxR) (fun γ => Λ.meas_xi s R.measH R.memLp_H γ) fun γ => mx γ
  refine ⟨_, m1.sub m2, ex.mono fun w hw u => ?_⟩
  rw [Space.f_eq]
  simp only [hw]
  rfl

/-- **l. 18184–18202**: the comparison with `Y^L`, with explicit constants -/
theorem Run.follow {ρ : ℝ → ℝ} (hρ : D.IsRho ρ) {L U δ₁ γ C M : ℝ} (hU : U ∈ Icc 0 T) (hL : 0 ≤ L) (hLt : D.L Ccut t = L) (t0 : 0 ≤ t) (δ0 : 0 ≤ δ₁) (γ0 : 0 ≤ γ) (C0 : 0 ≤ C) (M0 : 0 ≤ M)
    (h1 : ∀ᵐ w ∂Λ.P, ∀ u ∈ Icc 0 T, IntervalIntegrable (fun u => Λ.f s (R.st u).H w) volume 0 u ∧ |(R.st u).H w - (R.st 0).H w - ∫ r in (0 : ℝ)..u, Λ.f s (R.st r).H w| ≤ (u - 0 + 1) * δ₁)
    (hγ : ∀ ρ, MemLp (fun w => D.YL L ρ (Λ.lab w) - D.Y ρ (Λ.lab w)) 2 Λ.P ∧ √(∫ w, (D.YL L ρ (Λ.lab w) - D.Y ρ (Λ.lab w)) ^ 2 ∂Λ.P) ≤ γ)
    (h2 : ∀ u ∈ Icc 0 T, √(∫ w, (Λ.f s (R.st u).H w - D.kappa * (2 - ρ u) * (D.F (Λ.lab w) - ρ u * (R.st u).H w)) ^ 2 ∂Λ.P) ≤ C * √(∫ w, ((R.st u).H w - D.Y (ρ u) (Λ.lab w)) ^ 2 ∂Λ.P) ∧
      ∀ᵐ w ∂Λ.P, |Λ.f s (R.st u).H w - D.kappa * (2 - ρ u) * (D.F (Λ.lab w) - ρ u * (R.st u).H w)| ≤ M * √(∫ w, ((R.st u).H w - D.Y (ρ u) (Λ.lab w)) ^ 2 ∂Λ.P)) :
    let δ := t ^ 26 + (U + 1) * δ₁
    let d := (δ + C * γ * U) * Real.exp ((C + D.kappa) * U)
    (∀ u ∈ Icc 0 U, √(∫ w, ((R.st u).H w - D.YL L (ρ u) (Λ.lab w)) ^ 2 ∂Λ.P) ≤ d) ∧
      ∀ u ∈ Icc 0 U, ∀ᵐ w ∂Λ.P, |(R.st u).H w - D.YL L (ρ u) (Λ.lab w)| ≤ (δ + M * (d + γ) * U) * Real.exp (D.kappa * U) := by
  intro δ d
  obtain ⟨κ0, -, hρc⟩ := rho_curve D
  have hρc := hρc ρ hρ
  have bρ : ∀ u ∈ Icc 0 T, 0 ≤ ρ u * (2 - ρ u) ∧ ρ u * (2 - ρ u) ≤ 1 := fun u hu => by
    have := (hρc u hu.1).1
    exact ⟨mul_nonneg this.1 (by linarith [this.2]), by nlinarith [sq_nonneg (1 - ρ u)]⟩
  obtain ⟨l, ml, el⟩ := Λ.law.aemeasurable
  obtain ⟨g, mg, eg⟩ := R.exists_f
  -- the scalar curve, continuous on the whole line
  have cρ : ContinuousOn ρ (Ici 0) := fun u hu => (hρ.2 u hu).continuousAt.continuousWithinAt
  obtain ⟨σ, cσ, eσ⟩ : ∃ σ : ℝ → ℝ, Continuous σ ∧ ∀ u, 0 ≤ u → σ u = ρ u :=
    ⟨fun u => ρ (max u 0), cρ.comp_continuous (continuous_id.max continuous_const) fun u => le_max_right _ _, fun u hu => by dsimp only; rw [max_eq_left hu]⟩
  have mY : Measurable fun p : ℝ × Λ.Ω => D.YL L (σ p.1) (l p.2) := (D.measurable_YL L).comp ((cσ.measurable.comp measurable_fst).prodMk (ml.comp measurable_snd))
  have mF : Measurable fun p : ℝ × Λ.Ω => D.F (l p.2) := D.measurable_F.comp (ml.comp measurable_snd)
  have mσ : Measurable fun p : ℝ × Λ.Ω => σ p.1 := cσ.measurable.comp measurable_fst
  obtain ⟨E, hE⟩ : ∃ E : ℝ → Λ.Ω → ℝ, E = fun u w => (R.st u).H w - D.YL L (σ u) (l w) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Λ.Ω → ℝ, G = fun u w => g (u, w) - D.kappa * (2 - σ u) * (D.F (l w) - σ u * D.YL L (σ u) (l w)) := ⟨_, rfl⟩
  have mE : Measurable (Function.uncurry E) := by rw [hE]; exact R.measH.sub mY
  have mG : Measurable (Function.uncurry G) := by rw [hG]; exact mg.sub (((mσ.const_sub 2).const_mul D.kappa).mul (mF.sub (mσ.mul mY)))
  have eE : ∀ᵐ w ∂Λ.P, ∀ u, 0 ≤ u → E u w = (R.st u).H w - D.YL L (ρ u) (Λ.lab w) := el.mono fun w hw u hu => by rw [hE, hw, ← eσ u hu]
  have eG : ∀ᵐ w ∂Λ.P, ∀ u, 0 ≤ u → G u w = Λ.f s (R.st u).H w - D.kappa * (2 - ρ u) * (D.F (Λ.lab w) - ρ u * D.YL L (ρ u) (Λ.lab w)) := by
    filter_upwards [el, eg] with w hw h3 u hu
    rw [hG, hw, h3, ← eσ u hu]
  have δp : 0 ≤ δ := add_nonneg (pow_nonneg t0 _) (mul_nonneg (by linarith [hU.1]) δ0)
  have iE : ∀ u, 0 ≤ u → ∫ w, E u w ^ 2 ∂Λ.P = ∫ w, ((R.st u).H w - D.YL L (ρ u) (Λ.lab w)) ^ 2 ∂Λ.P := fun u hu => integral_congr_ae (eE.mono fun w hw => by dsimp only; rw [hw u hu])
  obtain ⟨K, hK⟩ : ∃ K, ∀ r ∈ Icc 0 U, ∀ᵐ w ∂Λ.P, |E r w| ≤ K := by
    refine ⟨2 * L + ((∑ ij, |nodeF D.h D.S D.S' ij|) + L), fun r hr => ?_⟩
    filter_upwards [eE, (R.st r).last.sup] with w hw h3
    rw [hw r hr.1]
    rw [hLt] at h3
    have b := (hρc r hr.1).1
    have h4 : |D.YL L (ρ r) (Λ.lab w)| ≤ (∑ ij, |nodeF D.h D.S D.S' ij|) + L := by
      rw [YL]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg b.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) b.2.le).trans (D.abs_F_le _)
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 (by linarith [sq_nonneg (ρ r)]))).trans (abs_clip_le hL _)
    exact (abs_sub _ _).trans (add_le_add h3 h4)
  have near : ∀ r ∈ Icc 0 U, MemLp (E r) 2 Λ.P ∧ √(∫ w, ((R.st r).H w - D.Y (ρ r) (Λ.lab w)) ^ 2 ∂Λ.P) ≤ √(∫ w, E r w ^ 2 ∂Λ.P) + γ := fun r hr => by
    have m1 : MemLp (E r) 2 Λ.P := MemLp.of_bound (mE.comp measurable_prodMk_left).aestronglyMeasurable K (hK r hr)
    refine ⟨m1, (sqrt_integral_add_le (f := fun w => (R.st r).H w - D.Y (ρ r) (Λ.lab w)) m1 (hγ (ρ r)).1 (eE.mono fun w hw => ?_) (((R.memLp_H r).aestronglyMeasurable).sub (aemeas_curve Λ _))).trans (add_le_add le_rfl (hγ (ρ r)).2)⟩
    rw [hw r hr.1]
    exact le_trans (le_of_eq (congrArg abs (by ring))) (abs_add_le _ _)
  have split : ∀ r ∈ Icc 0 U, ∀ᵐ w ∂Λ.P, G r w = (Λ.f s (R.st r).H w - D.kappa * (2 - ρ r) * (D.F (Λ.lab w) - ρ r * (R.st r).H w)) - D.kappa * (ρ r * (2 - ρ r)) * E r w := fun r hr => by
    filter_upwards [eE, eG] with w a1 a2
    rw [a1 r hr.1, a2 r hr.1]; ring
  have low : ∀ r ∈ Icc 0 U, ∀ x : ℝ, |D.kappa * (ρ r * (2 - ρ r)) * x| ≤ D.kappa * |x| := fun r hr x => by
    have b := bρ r ⟨hr.1, hr.2.trans hU.2⟩
    rw [abs_mul, abs_mul, abs_of_pos κ0, abs_of_nonneg b.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right κ0.le b.2) (abs_nonneg _)
  have tr := track (P := Λ.P) mE mG (U := U) (δ := δ) (γ := γ) (C := C) (M := M) (a := D.kappa) (K := K) hU.1 δp γ0 C0 M0 κ0.le ?_ ?_ ?_ hK
  · refine ⟨fun u hu => by rw [← iE u hu.1]; exact tr.1 u hu, fun u hu => ?_⟩
    filter_upwards [tr.2, eE] with w a1 a2
    rw [← a2 u hu.1]; exact a1 u hu
  · filter_upwards [h1, eE, eG, R.start] with w a1 a2 a3 a4 u hu
    obtain ⟨b1, b2⟩ := a1 u ⟨hu.1, hu.2.trans hU.2⟩
    have hd : ∀ r ∈ uIcc 0 u, HasDerivAt (fun r => D.YL L (ρ r) (Λ.lab w)) (D.kappa * (2 - ρ r) * (D.F (Λ.lab w) - ρ r * D.YL L (ρ r) (Λ.lab w))) r := fun r hr => by
      rw [uIcc_of_le hu.1] at hr
      exact ((hρc r hr.1).2.2 (Λ.lab w)).2 L
    have cρ' : ContinuousOn ρ (uIcc 0 u) := cρ.mono (by rw [uIcc_of_le hu.1]; exact fun r hr => hr.1)
    have cY : ContinuousOn (fun r => D.YL L (ρ r) (Λ.lab w)) (uIcc 0 u) := fun r hr => (hd r hr).continuousAt.continuousWithinAt
    have i2 : IntervalIntegrable (fun r => D.kappa * (2 - ρ r) * (D.F (Λ.lab w) - ρ r * D.YL L (ρ r) (Λ.lab w))) volume 0 u :=
      ((continuousOn_const.mul (continuousOn_const.sub cρ')).mul (continuousOn_const.sub (cρ'.mul cY))).intervalIntegrable
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd i2
    have e3 : ∫ r in (0 : ℝ)..u, G r w = (∫ r in (0 : ℝ)..u, Λ.f s (R.st r).H w) - (D.YL L (ρ u) (Λ.lab w) - D.YL L (ρ 0) (Λ.lab w)) := by
      rw [← ftc, ← intervalIntegral.integral_sub b1 i2]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hu.1] at hr
      exact a3 r hr.1
    have e4 : D.YL L (ρ 0) (Λ.lab w) = EndText.clip L (Λ.lab w).2 := by rw [hρ.1, YL]; simp
    have e5 : E u w = ((R.st 0).H w - EndText.clip (D.L Ccut t) (Λ.lab w).2) + ((R.st u).H w - (R.st 0).H w - ∫ r in (0 : ℝ)..u, Λ.f s (R.st r).H w) + ∫ r in (0 : ℝ)..u, G r w := by
      rw [a2 u hu.1, e3, e4, hLt]; ring
    rw [e5]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a4.2 (b2.trans ?_))) le_rfl)
    exact mul_le_mul_of_nonneg_right (by linarith [hu.2]) δ0
  · intro r hr
    have hr' : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hU.2⟩
    obtain ⟨n1, n2⟩ := near r hr
    have mA : AEStronglyMeasurable (fun w => Λ.f s (R.st r).H w - D.kappa * (2 - ρ r) * (D.F (Λ.lab w) - ρ r * (R.st r).H w)) Λ.P := by
      have m1 : AEStronglyMeasurable (fun w => g (r, w)) Λ.P := (mg.comp measurable_prodMk_left).aestronglyMeasurable
      have m2 : AEStronglyMeasurable (fun w => D.F (Λ.lab w)) Λ.P := (D.measurable_F.comp_aemeasurable Λ.law.aemeasurable).aestronglyMeasurable
      exact (m1.congr (eg.mono fun w hw => (hw r).symm)).sub ((m2.sub ((R.memLp_H r).aestronglyMeasurable.const_mul _)).const_mul _)
    have A2 : MemLp (fun w => Λ.f s (R.st r).H w - D.kappa * (2 - ρ r) * (D.F (Λ.lab w) - ρ r * (R.st r).H w)) 2 Λ.P := MemLp.of_bound mA _ ((h2 r hr').2.mono fun w hw => (Real.norm_eq_abs _).trans_le hw)
    have B2 : MemLp (fun w => D.kappa * E r w) 2 Λ.P := n1.const_mul _
    have k1 := sqrt_integral_add_le A2 B2 (f := G r) ((split r hr).mono fun w hw => by
      rw [hw]
      refine (abs_sub _ _).trans (add_le_add le_rfl ((low r hr _).trans (le_of_eq ?_)))
      rw [abs_mul, abs_of_pos κ0]) (mG.comp measurable_prodMk_left).aestronglyMeasurable
    refine k1.trans (add_le_add ((h2 r hr').1.trans (mul_le_mul_of_nonneg_left n2 C0)) (le_of_eq ?_))
    simp only [mul_pow]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq κ0.le]
  · intro r hr
    have hr' : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hU.2⟩
    filter_upwards [split r hr, (h2 r hr').2] with w a1 a2
    rw [a1]
    exact (abs_sub _ _).trans (add_le_add (a2.trans (mul_le_mul_of_nonneg_left (near r hr).2 M0)) (low r hr _))

end run

end SGF.SlowText.Data
