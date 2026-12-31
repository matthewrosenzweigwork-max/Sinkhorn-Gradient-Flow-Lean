module
public import SinkhornGradientFlow.Background.ComplexBands
public import SinkhornGradientFlow.Background.SpecFamily

/-! # The band-limited factors of the construction at complex points

Support for the convergence on complex boxes (manuscript, Section 5.7, lines 7830 to 7852): the extensions of the factors
`c` and `κ` tend to the extensions of `u` and `H u`, uniformly on bounded sets. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {d : ℕ} {𝓛 : Submodule ℤ (E d)} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ}
namespace ArraySpec

section defs
variable (D : ArraySpec (E d) 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → E d)

/-- the extension of the correction -/
def corrC : CE d → ℂ :=
  bandCorrC 𝓛 D.ν (period D.Cn D.B₀ a) (nodeShare (κ := κ) (cellSize D.Cn D.B₀ a) D.om)
    (nodePos D.b (cellSize D.Cn D.B₀ a) a (D.w' a) X) D.θ (level 𝓛 (period D.Cn D.B₀ a) (D.δ / a)) (D.F a) (D.c a)
    fun l => a⁻¹ • D.Ai l

/-- the extension of the factor `c` -/
def cXC (w : CE d) : ℂ :=
  bandUC 𝓛 D.ν (period D.Cn D.B₀ a) (nodeShare (κ := κ) (cellSize D.Cn D.B₀ a) D.om)
    (nodePos D.b (cellSize D.Cn D.B₀ a) a (D.w' a) X) D.θ (level 𝓛 (period D.Cn D.B₀ a) (D.ϑ / a)) w +
    (D.l a : ℂ) * D.corrC a X w

/-- the extension of the factor `κ` -/
def κXC : CE d → ℂ :=
  bandHC 𝓛 D.ν (period D.Cn D.B₀ a) (nodeShare (κ := κ) (cellSize D.Cn D.B₀ a) D.om)
    (nodePos D.b (cellSize D.Cn D.B₀ a) a (D.w' a) X) D.θ (level 𝓛 (period D.Cn D.B₀ a) (D.ϑ / a))

theorem cXC_toC (x : E d) : D.cXC a X (toC x) = (D.cX a X x : ℝ) := by
  rw [cXC, corrC, bandUC_toC, bandCorrC_toC, ← Complex.ofReal_mul, ← Complex.ofReal_add]; rfl

theorem κXC_toC (x : E d) : D.κXC a X (toC x) = (D.κX a X x : ℝ) := bandHC_toC x
end defs

variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
variable {D : ArraySpec (E d) 𝓛 κ N} (hD : D.OK) {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0))
  {X : ι → Fin N × 𝓛 → E d} (hX : ∀ᶠ i in L, D.IsMotion (a i) (X i))

include hD ha in
/-- the correction -/
theorem corrC_small : (∀ᶠ i in L, Differentiable ℂ (D.corrC (a i) (X i))) ∧ ∀ R ≥ 0, ∀ ε > 0, ∀ᶠ i in L, ∀ w : CE d,
    ‖w‖ ≤ R → ‖(D.l (a i) : ℂ) * D.corrC (a i) (X i) w‖ ≤ ε := by
  have := hD.finite
  have hδ := hD.δ_pos
  have hn := ha.eventually hD.node
  obtain ⟨B, hB', h⟩ := exists_bandCorrC_le (K := D.K) 𝓛 hD.band hD.meas hD.phase
  set σ : ι → ℝ := fun i => (D.η + 2 * D.δ) / a i with hσ
  have key : ∀ᶠ i in L, Differentiable ℂ (D.corrC (a i) (X i)) ∧ ∀ R ≥ 0, ∀ w : CE d, ‖w‖ ≤ R →
      ‖D.corrC (a i) (X i) w‖ ≤ B * (period D.Cn D.B₀ (a i) * (D.δ / a i)) ^ Module.finrank ℝ (E d) *
        Real.exp (R * σ i + σ i ^ 2 / 2) * (D.C₀ * (D.t (a i))⁻¹ ^ D.J) := by
    have hK : ∀ᶠ i in L, a i * D.K < D.δ := by
      have h1 : Tendsto (fun i => a i * D.K) L (𝓝 (0 * D.K)) := (ha.mono_right nhdsWithin_le_nhds).mul_const D.K
      rw [zero_mul] at h1
      exact h1.eventually (gt_mem_nhds hδ)
    filter_upwards [eventually_pos ha, eventually_one_le_period ha hD.one_le_Cn hD.B₀_pos,
      eventually_one_le_period_mul ha hD.one_le_Cn hD.B₀_pos hδ, hn, hK] with i i1 i2 i3 i4 i6
    have hc := cellSize_pos hD.one_le_Cn hD.B₀_pos i1
    have h1 := h _ _ (nodePos D.b (cellSize D.Cn D.B₀ (a i)) (a i) (D.w' (a i)) (X i))
      (nodeShare_nonneg (κ := κ) hD.cubature.pos) (sum_nodeShare hc hD.cubature.sum_one) (period D.Cn D.B₀ (a i))
      (by linarith) (D.δ / a i) (by positivity) i3 (D.F (a i)) (D.c (a i)) (fun l => (a i)⁻¹ • D.Ai l) (σ i)
      (fun k hk => by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 i1).le, hσ]
        have h2 : D.K ≤ D.δ / a i := ((le_div_iff₀' i1).2 i6.le)
        have h3 : (a i)⁻¹ * ‖D.Ai k‖ ≤ (a i)⁻¹ * D.η := by
          have := (inv_pos.2 i1).le; gcongr; exact (i4.freq k hk).2.1
        calc _ ≤ D.δ / a i + D.δ / a i + (a i)⁻¹ * D.η := by gcongr
          _ = (D.η + 2 * D.δ) / a i := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring)
    refine ⟨h1.1, fun R hR w hw => (h1.2 R hR w hw).trans ?_⟩
    have : 0 ≤ period D.Cn D.B₀ (a i) := by linarith
    gcongr
    exact i4.coeff
  refine ⟨key.mono fun i h => h.1, fun R hR ε hε => ?_⟩
  have hrate : Rate L a (D.sl + -(D.J * D.β) - (D.η + 2 * D.δ) ^ 2 / 2) fun i => D.l (a i) * (B *
      (period D.Cn D.B₀ (a i) * (D.δ / a i)) ^ Module.finrank ℝ (E d) * Real.exp (R * σ i + σ i ^ 2 / 2) *
        (D.C₀ * (D.t (a i))⁻¹ ^ D.J)) := by
    have r1 : Rate L a 0 fun i => period D.Cn D.B₀ (a i) * (D.δ / a i) := by
      simpa [div_eq_mul_inv] using (rate_period ha hD.one_le_Cn hD.B₀_pos).mul ((rate_inv ha).const_mul ha D.δ)
    have r2 : Rate L a (0 + -((D.η + 2 * D.δ) ^ 2 / 2)) fun i => Real.exp (R * σ i + σ i ^ 2 / 2) := by
      refine ((rate_exp_inv ha (R * (D.η + 2 * D.δ))).mul (rate_exp (-((D.η + 2 * D.δ) ^ 2 / 2)))).of_le
        (.of_forall fun i => le_of_eq ?_)
      rw [← Real.exp_add, hσ]; congr 2; ring
    have h3 := (rate_l (D := D) (L := L) (a := a)).mul ((((r1.pow_zero_rate ha (Module.finrank ℝ (E d))).const_mul ha
      B).mul r2).mul (rate_coeff (D := D) ha))
    exact h3.mono (le_of_eq (by ring))
  filter_upwards [key, hrate.eventually_small ha (rate_condition hD ha) hε] with i h1 h2 w hw
  refine le_trans ?_ h2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  gcongr
  exact (h1.2 R hR w hw).trans (le_abs_self _)

variable {𝒰 ℋ : CE d → ℂ} (h𝒰 : Differentiable ℂ 𝒰) (hℋ : Differentiable ℂ ℋ) (h𝒰u : ∀ w, 𝒰 (toC w) = (D.u w : ℝ))
  (hℋu : ∀ w, ℋ (toC w) = (heat 1 D.u w : ℝ))

include hD ha in
/-- the extensions of the factors are entire -/
theorem differentiable_factors : ∀ᶠ i in L, Differentiable ℂ (D.cXC (a i) (X i)) ∧
    Differentiable ℂ (D.κXC (a i) (X i)) := by
  have := hD.finite
  filter_upwards [(corrC_small hD ha (X := X)).1, eventually_pos ha, eventually_one_le_period ha hD.one_le_Cn hD.B₀_pos,
    eventually_one_le_period_mul ha hD.one_le_Cn hD.B₀_pos hD.ϑ_pos] with i i0 h1 h2 h3
  have hϑ := hD.ϑ_pos
  have h4 := differentiable_band (z := nodePos D.b (cellSize D.Cn D.B₀ (a i)) (a i) (D.w' (a i)) (X i)) 𝓛 hD.band hD.meas
    hD.phase (nodeShare_nonneg (κ := κ) (n := cellSize D.Cn D.B₀ (a i)) hD.cubature.pos)
    (sum_nodeShare (cellSize_pos hD.one_le_Cn hD.B₀_pos h1) hD.cubature.sum_one) (T := period D.Cn D.B₀ (a i))
    (by linarith) (ρ := D.ϑ / a i) (by positivity) h3
  refine ⟨?_, h4.2⟩
  have h5 := h4.1
  exact h5.fun_add ((differentiable_const _).fun_mul i0)

include hD ha hX h𝒰 hℋ h𝒰u hℋu in
/-- the extensions of the factors tend to the extensions of `u` and `H u`, uniformly on bounded sets -/
theorem factorsC_close {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in L, ∀ w : CE d, ‖w‖ ≤ R →
    ‖D.cXC (a i) (X i) w - 𝒰 w‖ ≤ ε ∧ ‖D.κXC (a i) (X i) w - ℋ w‖ ≤ ε := by
  have := hD.finite
  have hϑ := hD.ϑ_pos
  have hβ := hD.β_pos
  have hCn := hD.one_le_Cn
  have hB := hD.B₀_pos
  obtain ⟨B, hB', h⟩ := exists_bandC_sub_le 𝓛 hD.band hD.meas hD.phase hD.fourier h𝒰 hℋ h𝒰u hℋu
  set τ : ι → ℝ := fun i => D.ϑ / a i * ((a i + 1) * |D.μ (a i)|) with hτ
  have hbound : ∀ᶠ i in L, ∀ w : CE d, ‖w‖ ≤ R →
      ‖bandUC 𝓛 D.ν (period D.Cn D.B₀ (a i)) (nodeShare (κ := κ) (cellSize D.Cn D.B₀ (a i)) D.om)
        (nodePos D.b (cellSize D.Cn D.B₀ (a i)) (a i) (D.w' (a i)) (X i)) D.θ
          (level 𝓛 (period D.Cn D.B₀ (a i)) (D.ϑ / a i)) w - 𝒰 w‖ ≤ B *
        (period D.Cn D.B₀ (a i) * (D.ϑ / a i)) ^ Module.finrank ℝ (E d) * (Real.exp (R * (D.ϑ / a i + D.K)) * τ i) ∧
      ‖D.κXC (a i) (X i) w - ℋ w‖ ≤ B *
        (period D.Cn D.B₀ (a i) * (D.ϑ / a i)) ^ Module.finrank ℝ (E d) *
          (Real.exp (R * (D.ϑ / a i + D.K)) * τ i) := by
    filter_upwards [eventually_pos ha, eventually_one_le_period ha hCn hB, eventually_one_le_period_mul ha hCn hB hϑ,
      near hD ha, motion_le hD hX] with i h1 h2 h3 h4 h5
    have hn := cellSize_pos hCn hB h1
    refine h _ _ _ (nodeShare_nonneg hD.cubature.pos) (sum_nodeShare hn hD.cubature.sum_one) _ (by linarith) _
      (by positivity) h3 (τ i) (by positivity) (fun m hm hm0 => ?_) R hR
    have hm' : ‖freqOf (period D.Cn D.B₀ (a i)) (m : E d)‖ ≤ D.ϑ / a i := hm
    have hz := coef_nodePos_eq_zero D.b hD.cubature hn h1 m.2 (fun h => hm0 (Subtype.ext h)) (by
      refine lt_of_le_of_lt ?_ hD.ϑ_sq
      rw [norm_smul, Real.norm_of_nonneg h1.le]
      have h6 : a i * ‖freqOf (period D.Cn D.B₀ (a i)) (m : E d)‖ ≤ D.ϑ := by
        rw [← le_div_iff₀' h1]; exact hm'
      exact pow_le_pow_left₀ (by positivity) h6 2)
    have h7 := norm_coef_sub_le (nodeShare_nonneg (κ := κ) (n := cellSize D.Cn D.B₀ (a i)) hD.cubature.pos)
      (sum_nodeShare hn hD.cubature.sum_one) (z := nodePos D.b (cellSize D.Cn D.B₀ (a i)) (a i) (D.w' (a i)) (X i))
      (z' := nodePos D.b (cellSize D.Cn D.B₀ (a i)) (a i) D.w 0) (r := (a i + 1) * |D.μ (a i)|) (fun p => by
        have h8 : nodePos D.b (cellSize D.Cn D.B₀ (a i)) (a i) (D.w' (a i)) (X i) p -
            nodePos D.b (cellSize D.Cn D.B₀ (a i)) (a i) D.w 0 p = a i • (D.w' (a i) p.1 - D.w p.1) +
              X i (p.1, cellPt D.b _ p.2) := by
          rw [nodePos, nodePos, Pi.zero_apply]; module
        rw [h8]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg h1.le, add_mul, one_mul]
        have h9 := (h4 p.1).trans (le_abs_self _)
        have h10 := (h5 (p.1, cellPt D.b _ p.2)).trans (le_abs_self _)
        gcongr) (freqOf (period D.Cn D.B₀ (a i)) (m : E d))
    rw [show period D.Cn D.B₀ (a i) = 2 * (cellSize D.Cn D.B₀ (a i) : ℝ) * a i from rfl, hz, sub_zero] at h7
    refine h7.trans ?_
    exact mul_le_mul_of_nonneg_right hm' (by positivity)
  have hrate : Rate L a D.β fun i => B * (period D.Cn D.B₀ (a i) * (D.ϑ / a i)) ^ Module.finrank ℝ (E d) *
      (Real.exp (R * (D.ϑ / a i + D.K)) * τ i) := by
    have r1 : Rate L a 0 fun i => period D.Cn D.B₀ (a i) * (D.ϑ / a i) := by
      simpa [div_eq_mul_inv] using (rate_period ha hCn hB).mul ((rate_inv ha).const_mul ha D.ϑ)
    have r2 : Rate L a 0 fun i => Real.exp (R * (D.ϑ / a i + D.K)) := by
      refine ((rate_exp_inv ha (R * D.ϑ)).const_mul ha (Real.exp (R * D.K))).of_le (.of_forall fun i => le_of_eq ?_)
      rw [← Real.exp_add]; congr 2; ring
    have r3 : Rate L a D.β τ := by
      have h1 : Rate L a D.β fun i => |D.μ (a i)| := (rate_μ ha).of_le (.of_forall fun i => by rw [abs_abs])
      have h2 : Rate L a 0 fun i => a i + 1 := by
        refine (rate_const ha 2).of_le ?_
        filter_upwards [eventually_pos ha, eventually_lt ha one_pos] with i h3 h4
        rw [abs_of_pos (by linarith), abs_two]; linarith
      have h3 := ((rate_inv ha).const_mul ha D.ϑ).mul (h2.mul h1)
      simpa [div_eq_mul_inv, hτ] using h3
    have h4 := ((r1.pow_zero_rate ha (Module.finrank ℝ (E d))).const_mul ha B).mul (r2.mul r3)
    simpa using h4
  filter_upwards [hbound, hrate.eventually_small ha hβ (half_pos hε), (corrC_small hD ha (X := X)).2 R hR _ (half_pos hε)]
    with i h1 h2 h3 w hw
  have h4 := (h1 w hw).1.trans ((le_abs_self _).trans h2)
  have h5 := (h1 w hw).2.trans ((le_abs_self _).trans h2)
  refine ⟨?_, by linarith⟩
  rw [cXC, add_sub_right_comm]
  linarith [norm_add_le_of_le h4 (h3 w hw)]
end ArraySpec
end SGF
