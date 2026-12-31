module
public import SinkhornGradientFlow.Background.SpecFamily

/-! # The data of the arrays from the hypotheses of Proposition 5.5

Support for Proposition 5.5 (manuscript, line 6240): the hypotheses give an `ArraySpec` with all its properties. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF

/-- the diagonal map with entries `s` -/
def diagMap {d : ℕ} (s : Fin d → ℝ) : E d →L[ℝ] E d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => s i * x i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }

section diag
variable {d : ℕ} (s s' : Fin d → ℝ)
@[simp] theorem diagMap_apply (x : E d) (i : Fin d) : diagMap s x i = s i * x i := rfl

theorem diagMap_comp (x : E d) : diagMap s (diagMap s' x) = diagMap (fun i => s i * s' i) x := by
  ext i; simp [mul_assoc]

theorem diagMap_one (h : ∀ i, s i = 1) (x : E d) : diagMap s x = x := by ext i; simp [h i]

theorem diagMap_symm (x y : E d) : ⟪diagMap s x, y⟫ = ⟪x, diagMap s y⟫ := by
  simp only [PiLp.inner_apply, diagMap_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem norm_diagMap_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |s i| ≤ C) (x : E d) : ‖diagMap s x‖ ≤ C * ‖x‖ := by
  rw [← Real.sqrt_sq hC, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (sq_nonneg C)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diagMap_apply, norm_mul, mul_pow, Real.norm_eq_abs (s i)]
  have := h i
  gcongr
end diag

theorem tendsto_exp_neg_div_sq {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun a : ℝ => Real.exp (-(β / a ^ 2))) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun a => Real.exp_pos _⟩
  exact (rate_exp (L := 𝓝[>] (0 : ℝ)) (a := id) β).tendsto tendsto_id hβ

/-- the data of the construction -/
theorem exists_spec {d : ℕ} [NeZero d] {α : Fin d → ℝ} (hα : ∀ i, 0 < α i ∧ α i < 1) {u : E d → ℝ} (hu : IsFactor u)
    (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {M n₀ : ℝ} {J : ℕ}
    (hcub : HasInterpolatedCubature 𝓛 M n₀ J False) (hrange : ∀ i, n₀ / α i ^ 2 < M) :
    ∃ (N : ℕ) (D : ArraySpec (E d) 𝓛 (Fin d) N), D.OK ∧ D.A = diagMap α ∧ D.u = u := by
  obtain ⟨N, w, om, hc, c₀, C₀, hc₀, hC₀, hev⟩ := hcub
  obtain ⟨⟨cu, hcu, hucu⟩, ν, θ, K, hν, hθ, hθ1, hK, hfou⟩ := hu
  have hN : Nonempty (Fin N) := by
    by_contra h
    have := not_nonempty_iff.1 h
    have h1 := hc.sum_one
    simp at h1
  -- the interpolants as functions of `t`
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y : (Fin N → E d) × Finset (E d) × (E d → ℂ) × (E d → ℝ),
      IsTrig y.2.1 y.2.2.1 y.2.2.2 ∧ (∀ k ∈ y.2.1, k ∈ frequencies 𝓛 ∧ ‖k‖ ^ 2 ≤ n₀) ∧
      ∑ k ∈ y.2.1, ‖y.2.2.1 k‖ ≤ C₀ * t⁻¹ ^ J ∧ ∀ i, ‖y.1 i - w i‖ ≤ C₀ * t ∧ gradient y.2.2.2 (y.1 i) = 0 ∧
        ∀ v, iteratedFDeriv ℝ 2 y.2.2.2 (y.1 i) ![v, v] ≤ -c₀ * ‖v‖ ^ 2 := by
    filter_upwards [hev] with t ⟨w', P, ⟨F, c, hF, hS, hP⟩, h⟩
    exact ⟨(w', F, c, P), hP, hF, hS, fun i => ⟨(h i).1, (h i).2.2⟩⟩
  obtain ⟨Y, hY⟩ := hev'.choice
  -- the frequencies are not empty, so `n₀` is nonnegative
  have hn₀ : 0 ≤ n₀ := by
    obtain ⟨t, hP, hF, -, h⟩ := hY.exists
    by_contra hneg
    have hempty : (Y t).2.1 = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => by
      have := (hF k hk).2; nlinarith [sq_nonneg ‖k‖]
    obtain ⟨i⟩ := hN
    have h0 : (Y t).2.2.2 = fun _ => 0 := by
      funext y
      have h1 := hP y
      rw [hempty, Finset.sum_empty] at h1
      exact_mod_cast h1
    let v : E d := EuclideanSpace.single 0 1
    have hv : ‖v‖ = 1 := by simp [v]
    have h2 := (h i).2.2 v
    rw [h0, iteratedFDeriv_const_of_ne (by norm_num), hv] at h2
    simp at h2; linarith
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => (α i)⁻¹) ⟨0, Finset.mem_univ _⟩
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image Finset.univ α ⟨0, Finset.mem_univ _⟩
  have hαi : 0 < (α i₀)⁻¹ := inv_pos.2 (hα i₀).1
  set η := (α i₀)⁻¹ * √n₀ with hη
  have hηM : η ^ 2 < M := by
    have h1 := hrange i₀
    rwa [hη, mul_pow, Real.sq_sqrt hn₀, inv_pow, mul_comm, ← div_eq_mul_inv]
  obtain ⟨ϑ, δ, γ, β, Δ, B₀, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ :=
    exists_params (hα i₁).1.le (hα i₁).2 (by positivity : 0 ≤ η) hηM J
  have hfin : Module.finrank ℤ 𝓛 = d := by rw [ZLattice.rank ℝ 𝓛, finrank_euclideanSpace_fin]
  let b : Module.Basis (Fin d) ℤ 𝓛 := Module.finBasisOfFinrankEq ℤ 𝓛 hfin
  set W := ∑ i, ‖w i‖ + 1 with hW
  have hWi : ∀ i, ‖w i‖ + 1 ≤ W := fun i =>
    add_le_add (Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) le_rfl
  obtain ⟨Cn, hCn, Cc, hCc, hscale⟩ := exists_scale (N := N) b W (by positivity)
  have hK' : ν (Metric.closedBall 0 (max K 0))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (Metric.closedBall_subset_closedBall (le_max_left _ _))) hK
  obtain ⟨U, -, hU⟩ := exists_factor_bound hK' hθ hθ1 hfou
  let D : ArraySpec (E d) 𝓛 (Fin d) N :=
    { b := b, ν := ν, θ := θ, u := u, K := max K 0, cu := cu, U := U, w := w, om := om, M := M, A := diagMap α
      Ai := diagMap fun i => (α i)⁻¹, α := α i₁, η := η, D₀ := √n₀, ϑ := ϑ, δ := δ, γ := γ, β := β, Δ := Δ, B₀ := B₀
      J := J, c₀ := c₀, C₀ := C₀, Cn := Cn, Cc := Cc, W := W
      w' := fun a => (Y (Real.exp (-(β / a ^ 2)))).1
      F := fun a => (Y (Real.exp (-(β / a ^ 2)))).2.1
      c := fun a => (Y (Real.exp (-(β / a ^ 2)))).2.2.1
      P := fun a => (Y (Real.exp (-(β / a ^ 2)))).2.2.2 }
  refine ⟨N, D, ?_, rfl, rfl⟩
  exact
    { finite := hν, band := hK', K_nonneg := le_max_right _ _, meas := hθ, phase := hθ1, fourier := hfou
      cu_pos := hcu, cu_le := hucu, le_U := hU, cubature := hc, α_nonneg := (hα i₁).1.le, α_lt_one := (hα i₁).2
      norm_A := norm_diagMap_le α (hα i₁).1.le fun i => by
        rw [abs_of_pos (hα i).1]; exact hi₁ i (Finset.mem_univ i)
      inv_A := fun y => by
        rw [show D.Ai (D.A y) = _ from diagMap_comp _ _ y]
        exact diagMap_one _ (fun i => inv_mul_cancel₀ (hα i).1.ne') y
      symm_Ai := diagMap_symm _
      ϑ_pos := p1, ϑ_sq := p2, δ_pos := p3, γ_sq := p4, β_pos := p5, Δ_nonneg := p6, B₀_pos := p7, range := p8
      rate₁ := p9, rate₂ := p10, rate₃ := p11, c₀_pos := hc₀, C₀_pos := hC₀
      node := by
        filter_upwards [(tendsto_exp_neg_div_sq p5).eventually hY] with a ⟨h1, h2, h3, h4⟩
        have hk : ∀ k ∈ D.F a, ‖k‖ ≤ √n₀ := fun k hk => Real.le_sqrt_of_sq_le (h2 k hk).2
        refine ⟨h1, fun k hk' => ⟨(h2 k hk').1, ?_, hk k hk'⟩, h3, fun k => (h4 k).1, fun k => (h4 k).2.1,
          fun k => (h4 k).2.2⟩
        refine (norm_diagMap_le _ hαi.le (fun i => ?_) k).trans (mul_le_mul_of_nonneg_left (hk k hk') hαi.le)
        rw [abs_of_pos (inv_pos.2 (hα i).1)]; exact hi₀ i (Finset.mem_univ i)
      one_le_Cn := hCn, Cc_pos := hCc, le_W := hWi, scale := hscale }
end SGF
