module
public import SinkhornGradientFlow.Background.CutRowAux
public import SinkhornGradientFlow.Background.CutLow

/-! # The array: Fourier coefficients and the effect of the motions

Manuscript, l. 6373-6399 (N138): the Fourier series of `T_a μ⁰` with the displaced cubature as coefficients, and the change of `T_a μ_X` under the
motions, by the mean value theorem on the kernel. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

section coefficients
variable {𝓛 : Submodule ℤ (E d)} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {om : Fin N → ℝ} {w : Fin N → E d} {s s' : ℝ} {φ : E d → ℝ}

omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- the frequencies are `2π` times the dual lattice -/
theorem frequencies_eq_range : frequencies 𝓛 = range fun n : ZLattice.dual 𝓛 => (2 * Real.pi) • (n : E d) := by
  ext l
  refine ⟨fun h => ⟨⟨(2 * Real.pi)⁻¹ • l, ZLattice.mem_dual.2 fun x hx => ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := h x hx
    exact ⟨k, by rw [real_inner_smul_left, hk]; field_simp⟩
  · exact smul_inv_smul₀ (by positivity) l
  · rintro ⟨n, rfl⟩; exact Cut.mem_frequencies_of_dual n

omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- a series over the dual lattice as a series over the frequencies -/
theorem tsum_dual_eq (f : E d → ℂ) : ∑' n : ZLattice.dual 𝓛, f ((2 * Real.pi) • (n : E d)) = ∑' l : frequencies 𝓛, f l.1 := by
  have hinj : Function.Injective fun n : ZLattice.dual 𝓛 => (2 * Real.pi) • (n : E d) := fun n m h => Subtype.ext (smul_right_injective _ (by positivity) h)
  rw [frequencies_eq_range]
  exact (tsum_range f hinj).symm

/-- the Fourier series of the array at rest -/
theorem smooth_zero_series (hom : ∀ k, 0 ≤ om k) (h1 : ∑ k, om k = 1) (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) (y : E d) :
    (Cut.smooth φ om w a (0 : Fin N × 𝓛 → E d) y : ℂ) = ∑' l : frequencies 𝓛, (φ l.1 : ℂ) *
        (∑ k, (om k : ℂ) * Complex.exp (-(Complex.I * (⟪l.1, w k⟫ : ℝ)))) * Complex.exp (Complex.I * (⟪a⁻¹ • l.1, y⟫ : ℝ)) := by
  classical
  have hψ := hφ.contDiff_coe ha
  have hψc := hφ.hasCompactSupport_coe ha
  obtain ⟨C, hC, hk⟩ := Cut.ker_abs_le hφ (d + 1)
  obtain ⟨C₂, hC₂, hw⟩ := Cut.sum_weight_le (𝓛 := 𝓛) hom h1 (∑ k, ‖w k‖)
  have hw1 := (hw w a 0 (fun k => Finset.single_le_sum (f := fun k => ‖w k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)) ha (fun _ => by simpa using ha.le) y).1.1
  have hsum : Summable fun j : Fin N × 𝓛 => Cut.mass 𝓛 om a j * ker φ a (y - (Cut.pos 𝓛 w a j + (0 : Fin N × 𝓛 → E d) j)) := by
    refine .of_norm_bounded (hw1.mul_left (C * a⁻¹ ^ d)) fun j => ?_
    have hm := Cut.mass_nonneg (𝓛 := 𝓛) hom ha.le j
    rw [norm_mul, Real.norm_of_nonneg hm, Real.norm_eq_abs]
    calc _ ≤ Cut.mass 𝓛 om a j * (C * a⁻¹ ^ d * (1 + ‖y - (Cut.pos 𝓛 w a j + (0 : Fin N × 𝓛 → E d) j)‖ / a)⁻¹ ^ (d + 1)) := by gcongr; exact hk a ha _
      _ = _ := by ring
  have hfin : {n : ZLattice.dual 𝓛 | ‖(2 * Real.pi) • (n : E d)‖ ≤ s'}.Finite := Cut.finite_dual_ball 𝓛 s'
  let F : Fin N → ZLattice.dual 𝓛 → ℂ := fun k n => (om k : ℂ) * (Complex.exp (Complex.I * (⟪(2 * Real.pi / a) • (n : E d), y - a • w k⟫ : ℝ)) *
    (φ (a • ((2 * Real.pi / a) • (n : E d))) : ℂ))
  have e0 : ∀ n : E d, a • ((2 * Real.pi / a) • n) = (2 * Real.pi) • n := fun n => by rw [smul_smul, mul_div_cancel₀ _ ha.ne']
  have hF : ∀ k, Summable (F k) := fun k => by
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun n hn => ?_
    have h0 : φ ((2 * Real.pi) • (n : E d)) = 0 := hφ.zero _ (not_le.1 fun h => hn (hfin.mem_toFinset.2 h)).le
    simp only [F]
    rw [e0, h0]; simp
  have h2 : ∀ k, ((∑' l : 𝓛, Cut.mass 𝓛 om a (k, l) * ker φ a (y - (Cut.pos 𝓛 w a (k, l) + 0)) : ℝ) : ℂ) = ∑' n, F k n := fun k => by
    simp only [F]
    rw [tsum_mul_left, ← Cut.poisson_symbol (𝓛 := 𝓛) hψ hψc ha (w k) y, Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    push_cast
    rw [Cut.ker_eq_integral hφ ha, Cut.mass, Cut.pos, add_zero]; push_cast; ring
  rw [Cut.smooth, hsum.tsum_prod, tsum_fintype]
  simp only [Pi.zero_apply]
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun k _ => h2 k, ← Summable.tsum_finsetSum fun k _ => hF k]
  refine Eq.trans (tsum_congr fun n => ?_) (tsum_dual_eq (𝓛 := 𝓛) fun l => (φ l : ℂ) *
    (∑ k, (om k : ℂ) * Complex.exp (-(Complex.I * (⟪l, w k⟫ : ℝ)))) * Complex.exp (Complex.I * (⟪a⁻¹ • l, y⟫ : ℝ)))
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [F]
  rw [e0]
  have e1 : ⟪(2 * Real.pi / a) • (n : E d), y - a • w k⟫ = ⟪a⁻¹ • (2 * Real.pi) • (n : E d), y⟫ - ⟪(2 * Real.pi) • (n : E d), w k⟫ := by
    simp only [real_inner_smul_left, inner_sub_right, real_inner_smul_right]; field_simp
  rw [e1, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]; ring
end coefficients

theorem neg_mem_frequencies {𝓛 : Submodule ℤ (E d)} {l : E d} (h : l ∈ frequencies 𝓛) : -l ∈ frequencies 𝓛 := fun x hx => by
  obtain ⟨k, hk⟩ := h x hx
  exact ⟨-k, by rw [inner_neg_left, hk]; push_cast; ring⟩

/-- **l. 6373–6381**: before the motions the Fourier coefficient at `l/a` is the displaced cubature sum; the displaced sums differ from the
original coefficients by `O(|l| t)`, and the latter vanish for the finitely many `l ≠ 0` with `|l| ≤ θ₂` -/
theorem array_coefficients (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) :
    (∀ a : ℝ, 0 < a → ∀ y, (D.Tμ ϑ a 0 y : ℂ) = ∑' l : frequencies D.𝓛, (ϑ l.1 : ℂ) *
        (∑ k, (D.om k : ℂ) * Complex.exp (-(Complex.I * (⟪l.1, D.wt (D.t a) k⟫ : ℝ)))) * Complex.exp (Complex.I * (⟪a⁻¹ • l.1, y⟫ : ℝ))) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l : E d, ‖∑ k, (D.om k : ℂ) * Complex.exp (-(Complex.I * (⟪l, D.wt t k⟫ : ℝ))) -
        ∑ k, (D.om k : ℂ) * Complex.exp (-(Complex.I * (⟪l, D.w k⟫ : ℝ)))‖ ≤ ‖l‖ * (D.C * t)) ∧
      {l ∈ frequencies D.𝓛 | ‖l‖ ≤ D.θ₂}.Finite ∧
      ∀ l ∈ frequencies D.𝓛, l ≠ 0 → ‖l‖ ≤ D.θ₂ → ∑ k, (D.om k : ℂ) * Complex.exp (-(Complex.I * (⟪l, D.w k⟫ : ℝ))) = 0 := by
  obtain ⟨_, _⟩ := hD.isZLattice
  refine ⟨fun a ha y => smooth_zero_series hD.om_nonneg hD.cubature.sum_one hϑ ha y, ?_, ?_, fun l hl h0 hle => ?_⟩
  · filter_upwards [hD.interp, self_mem_nhdsWithin] with t h (ht : 0 < t) l
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k, D.om k * (‖l‖ * (D.C * t)) := Finset.sum_le_sum fun k _ => by
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hD.om_nonneg k)]
          exact mul_le_mul_of_nonneg_left ((Cut.exp_neg_sub_le l _ _).trans (by gcongr; exact (h.2 k).1)) (hD.om_nonneg k)
      _ = _ := by rw [← Finset.sum_mul, hD.cubature.sum_one, one_mul]
  · refine ((Cut.finite_dual_ball D.𝓛 D.θ₂).image fun n : ZLattice.dual D.𝓛 => (2 * Real.pi) • (n : E d)).subset fun l hl => ?_
    obtain ⟨n, rfl⟩ := frequencies_eq_range (𝓛 := D.𝓛) ▸ hl.1
    exact ⟨n, hl.2, rfl⟩
  · have h1 := hD.cubature.cancel (-l) (neg_mem_frequencies hl) (neg_ne_zero.2 h0) (by
      rw [norm_neg]
      have h2 : ‖l‖ < √D.Mg := hle.trans_lt hD.θ₂_lt
      exact (Real.lt_sqrt (norm_nonneg _)).1 h2)
    simpa [inner_neg_left] using h1

/-- **l. 6388–6399**: the effect of the motions, by the mean value theorem on the kernel; the integral of the supremum of the
kernel, and then the bound of (eq:low) -/
theorem motion_effect (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (j : ℕ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ y,
    ‖iteratedFDeriv ℝ j (fun y => D.Tμ ϑ a X y - D.Tμ ϑ a 0 y) y‖ ≤
        D.r a * D.S a 0 (fun z => ⨆ e : Metric.closedBall (0 : E d) (D.r a), ‖iteratedFDeriv ℝ (j + 1) (ker ϑ a) (y - z + e.1)‖) ∧
      D.r a * D.S a 0 (fun z => ⨆ e : Metric.closedBall (0 : E d) (D.r a), ‖iteratedFDeriv ℝ (j + 1) (ker ϑ a) (y - z + e.1)‖) ≤
        C * D.r a * a⁻¹ ^ (j + 1) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.exists_node
  obtain ⟨C, hC, hk⟩ := Cut.ker_decay hϑ (d + 1) (j + 1)
  obtain ⟨C₂, hC₂, hsw⟩ := Cut.sum_weight_le (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W
  obtain ⟨B, hB, hS⟩ := Cut.exists_spread (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W
  refine ⟨C * 2 ^ (d + 1) * C₂, ?_⟩
  filter_upwards [hW] with a ⟨ha, ha1, hr, hw, hXa⟩ X hX y
  have hr0 := (D.r_pos a).le
  have hX := hX
  have hXa := hXa X hX
  have h0a : ∀ j : Fin N × D.𝓛, ‖(0 : Fin N × D.𝓛 → E d) j‖ ≤ a := fun _ => by simpa using ha.le
  have hsk := Cut.contDiff_ker hϑ ha
  have hS0 := hS (D.wt (D.t a)) a 0 hw ha ha1 h0a
  have hSX := hS (D.wt (D.t a)) a X hw ha ha1 hXa
  set P := fun j => Cut.pos D.𝓛 (D.wt (D.t a)) a j + (0 : Fin N × D.𝓛 → E d) j with hP
  -- the supremum of the kernel near a point
  have hker : ∀ x (e : Metric.closedBall (0 : E d) (D.r a)), ‖iteratedFDeriv ℝ (j + 1) (ker ϑ a) (x + e.1)‖ ≤
      C * 2 ^ (d + 1) * a⁻¹ ^ (d + (j + 1)) * (1 + ‖x‖ / a)⁻¹ ^ (d + 1) := fun x e => by
    have he : ‖e.1‖ ≤ a := (mem_closedBall_zero_iff.1 e.2).trans hr
    have h1 : (1 + ‖x + e.1‖ / a)⁻¹ ≤ 2 * (1 + ‖x‖ / a)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      have h3 : ‖x‖ ≤ ‖x + e.1‖ + a := by have := norm_sub_le (x + e.1) e.1; rw [add_sub_cancel_right] at this; linarith
      have h4 : ‖x‖ / a ≤ ‖x + e.1‖ / a + 1 := by rw [div_add_one ha.ne']; gcongr
      have : 0 ≤ ‖x + e.1‖ / a := by positivity
      linarith
    calc _ ≤ C * a⁻¹ ^ (d + (j + 1)) * (1 + ‖x + e.1‖ / a)⁻¹ ^ (d + 1) := hk a ha _
      _ ≤ C * a⁻¹ ^ (d + (j + 1)) * (2 * (1 + ‖x‖ / a)⁻¹) ^ (d + 1) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  let σ : E d → ℝ := fun x => ⨆ e : Metric.closedBall (0 : E d) (D.r a), ‖iteratedFDeriv ℝ (j + 1) (ker ϑ a) (x + e.1)‖
  have hne : Nonempty (Metric.closedBall (0 : E d) (D.r a)) := ⟨⟨0, by simpa using hr0⟩⟩
  have hσ0 : ∀ x, 0 ≤ σ x := fun x => Real.iSup_nonneg fun e => norm_nonneg _
  have hσ1 : ∀ x, σ x ≤ C * 2 ^ (d + 1) * a⁻¹ ^ (d + (j + 1)) * (1 + ‖x‖ / a)⁻¹ ^ (d + 1) := fun x => ciSup_le (hker x)
  have hσ2 : ∀ x (e : E d), ‖e‖ ≤ D.r a → ‖iteratedFDeriv ℝ (j + 1) (ker ϑ a) (x + e)‖ ≤ σ x := fun x e he =>
    le_ciSup (f := fun e : Metric.closedBall (0 : E d) (D.r a) => ‖iteratedFDeriv ℝ (j + 1) (ker ϑ a) (x + e.1)‖)
      ⟨_, forall_mem_range.2 (hker x)⟩ ⟨e, mem_closedBall_zero_iff.2 he⟩
  have hsw0 := (hsw (D.wt (D.t a)) a 0 hw ha h0a y).1
  have hsσ : Summable fun j => D.mass a j * σ (y - P j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hD.mass_nonneg ha.le j) (hσ0 _)) (fun i => ?_) (hsw0.1.mul_left (C * 2 ^ (d + 1) * a⁻¹ ^ (d + (j + 1))))
    calc _ ≤ D.mass a i * (C * 2 ^ (d + 1) * a⁻¹ ^ (d + (j + 1)) * (1 + ‖y - P i‖ / a)⁻¹ ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left (hσ1 _) (hD.mass_nonneg ha.le i)
      _ = _ := by rw [D.mass_eq]; ring
  have eS : D.S a 0 (fun z => ⨆ e : Metric.closedBall (0 : E d) (D.r a), ‖iteratedFDeriv ℝ (j + 1) (ker ϑ a) (y - z + e.1)‖) = ∑' j, D.mass a j * σ (y - P j) := rfl
  rw [eS]
  constructor
  · -- the series of the differences
    let G : Fin N × D.𝓛 → E d → ℝ := fun i y => ker ϑ a (y - P i - X i) - ker ϑ a (y - P i)
    have hGc : ∀ i, ContDiff ℝ ∞ (G i) := fun i =>
      (hsk.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).sub (hsk.comp (contDiff_id.sub contDiff_const))
    have hGd : ∀ n i y, iteratedFDeriv ℝ n (G i) y = iteratedFDeriv ℝ n (ker ϑ a) (y - P i - X i) - iteratedFDeriv ℝ n (ker ϑ a) (y - P i) := fun n i y => by
      have e : G i = (fun y => ker ϑ a (y - (P i + X i))) - fun y => ker ϑ a (y - P i) := by funext y; simp only [G, Pi.sub_apply, sub_sub]
      have hn : ∀ z, ContDiff ℝ n fun y => ker ϑ a (y - z) := fun z => (hsk.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)
      rw [e, iteratedFDeriv_sub_apply (hn _).contDiffAt (hn _).contDiffAt, Cut.iteratedFDeriv_shift, Cut.iteratedFDeriv_shift, sub_sub]
    have hGb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, ‖iteratedFDeriv ℝ n (G i) y‖ ≤ C * (1 + ‖y - P i‖)⁻¹ ^ (d + 1) := fun n => by
      obtain ⟨C, hC, h⟩ := Cut.ker_sub_le hϑ n (d + 1)
      refine ⟨C * a⁻¹ ^ (d + n + 1) * a, by positivity, fun i y => ?_⟩
      rw [hGd]
      refine (h a ha n le_rfl _ _ (hXa i)).trans ?_
      calc _ ≤ C * a⁻¹ ^ (d + n + 1) * (1 + ‖y - P i‖)⁻¹ ^ (d + 1) * a := by
            gcongr
            · exact le_div_self (norm_nonneg _) ha ha1
            · exact hXa i
        _ = _ := by ring
    have e : (fun y => D.Tμ ϑ a X y - D.Tμ ϑ a 0 y) = fun y => ∑' i, Cut.mass D.𝓛 D.om a i * G i y := by
      funext y
      have h1 := Cut.summable_smooth hSX hϑ ha ha1 y
      have h2 := Cut.summable_smooth hS0 hϑ ha ha1 y
      rw [D.Tμ_eq, D.Tμ_eq, Cut.smooth, Cut.smooth, ← h1.tsum_sub h2]
      refine tsum_congr fun i => ?_
      simp only [G, hP, Pi.zero_apply, add_zero, sub_sub]; ring
    have hd : Differentiable ℝ (iteratedFDeriv ℝ j (ker ϑ a)) := hsk.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
    have hmv : ∀ i, ‖iteratedFDeriv ℝ j (G i) y‖ ≤ D.r a * σ (y - P i) := fun i => by
      rw [hGd]
      set x := y - P i
      have h1 := (convex_segment x (x - X i)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ j (ker ϑ a)) (C := σ x) (fun v _ => hd v) (fun v hv => by
        rw [norm_fderiv_iteratedFDeriv]
        obtain ⟨b, hb, rfl⟩ := segment_eq_image' ℝ x (x - X i) ▸ hv
        refine hσ2 x _ ?_
        rw [norm_smul, sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg hb.1]
        nlinarith [hb.2, norm_nonneg (X i), hX.1 i]) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      rw [sub_sub_cancel_left, norm_neg] at h1
      refine h1.trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hX.1 i) (hσ0 _)
    rw [e, ← tsum_mul_left]
    refine (hS0.norm_series_le hGc hGb (b := fun i => D.r a * σ (y - P i)) ?_ hmv).trans_eq (tsum_congr fun i => ?_)
    · exact (hsσ.mul_left (D.r a)).congr fun i => by rw [D.mass_eq]; ring
    · rw [D.mass_eq]; ring
  · have h1 : ∑' j, D.mass a j * σ (y - P j) ≤ C * 2 ^ (d + 1) * a⁻¹ ^ (d + (j + 1)) * (C₂ * a ^ d) := by
      refine (hsσ.tsum_le_tsum (fun i => ?_) (hsw0.1.mul_left (C * 2 ^ (d + 1) * a⁻¹ ^ (d + (j + 1))))).trans ?_
      · calc _ ≤ D.mass a i * (C * 2 ^ (d + 1) * a⁻¹ ^ (d + (j + 1)) * (1 + ‖y - P i‖ / a)⁻¹ ^ (d + 1)) :=
              mul_le_mul_of_nonneg_left (hσ1 _) (hD.mass_nonneg ha.le i)
          _ = _ := by rw [D.mass_eq]; ring
      · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hsw0.2 (by positivity)
    calc _ ≤ D.r a * (C * 2 ^ (d + 1) * a⁻¹ ^ (d + (j + 1)) * (C₂ * a ^ d)) := mul_le_mul_of_nonneg_left h1 hr0
      _ = C * 2 ^ (d + 1) * C₂ * D.r a * a⁻¹ ^ (j + 1) * (a⁻¹ * a) ^ d := by rw [pow_add, mul_pow]; ring
      _ = _ := by rw [inv_mul_cancel₀ ha.ne', one_pow, mul_one]
end SGF.Arr
