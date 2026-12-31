module
public import SinkhornGradientFlow.Background.VarGood
public import SinkhornGradientFlow.Background.SpecExists
public import SinkhornGradientFlow.Background.BandFactor

/-! # The arrays of Lemma 8.3

Support for Lemma 8.3 (manuscript, Section 8.2, from line 10057). The cubature, its interpolants and the cutoffs are those
of one `ArraySpec` for the matrix `α₀ I`; they depend on the dimension only. For `1 - α² = ε λ α` and `α ≥ α₀` the factor is
`v (√(α ε) ·)`, the matrix is `α I`, the range is of order `ε⁻¹` and the box of order `ε⁻²`. With `a⁻² = K log (1/ε)` the
box has the rate `-2/K`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF

/-- the constant factor -/
theorem mesh_isFactor_one {d : ℕ} : IsFactor (fun _ : E d => (1 : ℝ)) := by
  refine ⟨⟨1, one_pos, fun _ => le_rfl⟩, Measure.dirac 0, fun _ => 1, 0, inferInstance, measurable_const, by simp, ?_,
    fun w => ?_⟩
  · rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]; simp
  · rw [integral_dirac]; simp

/-- the pairs `(ε, α)` with `1 - α² = ε λ α` and `α₀ ≤ α` -/
def MeshIndex (lam α₀ : ℝ) : Type :=
  {i : ℝ × ℝ // (0 < i.1 ∧ i.1 < 1) ∧ (α₀ ≤ i.2 ∧ i.2 < 1) ∧ 1 - i.2 ^ 2 = i.1 * lam * i.2}

namespace MeshIndex
variable {lam α₀ : ℝ}
def e (i : MeshIndex lam α₀) : ℝ := i.1.1
def α (i : MeshIndex lam α₀) : ℝ := i.1.2
theorem e_pos (i : MeshIndex lam α₀) : 0 < i.e := i.2.1.1
theorem e_lt (i : MeshIndex lam α₀) : i.e < 1 := i.2.1.2
theorem α_ge (i : MeshIndex lam α₀) : α₀ ≤ i.α := i.2.2.1.1
theorem α_lt (i : MeshIndex lam α₀) : i.α < 1 := i.2.2.1.2
theorem rel (i : MeshIndex lam α₀) : 1 - i.α ^ 2 = i.e * lam * i.α := i.2.2.2
end MeshIndex

/-- `ε → 0` -/
def meshFilter (lam α₀ : ℝ) : Filter (MeshIndex lam α₀) := comap MeshIndex.e (𝓝[>] 0)

/-- the scale `a` with `a⁻² = K log (1/ε)` -/
def meshScale (K e : ℝ) : ℝ := (√(K * Real.log (1 / e)))⁻¹

theorem meshScale_pos {K e : ℝ} (hK : 0 < K) (he : 0 < e) (he1 : e < 1) : 0 < meshScale K e :=
  inv_pos.2 (Real.sqrt_pos.2 (mul_pos hK (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ he).2 he1))))

theorem exp_div_meshScale {K e : ℝ} (hK : 0 < K) (he : 0 < e) (he1 : e < 1) :
    Real.exp (-(-(1 / K) / meshScale K e ^ 2)) = e⁻¹ := by
  have h : 0 < Real.log (1 / e) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ he).2 he1)
  rw [meshScale, inv_pow, Real.sq_sqrt (by positivity), div_inv_eq_mul, neg_mul, neg_neg, ← mul_assoc,
    one_div_mul_cancel hK.ne', one_mul, Real.exp_log (by positivity), one_div]

theorem tendsto_meshScale {K : ℝ} (hK : 0 < K) : Tendsto (meshScale K) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun e : ℝ => Real.log (1 / e)) (𝓝[>] 0) atTop := by
      simp only [one_div, Real.log_inv]
      exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (h1.const_mul_atTop hK))
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with e h1 h2
    exact meshScale_pos hK h1 h2

theorem tendsto_mesh {K : ℝ} (hK : 0 < K) (lam α₀ : ℝ) :
    Tendsto (fun i : MeshIndex lam α₀ => meshScale K i.e) (meshFilter lam α₀) (𝓝[>] 0) :=
  (tendsto_meshScale hK).comp tendsto_comap

/-- a power of `1/ε` costs `1/K` in the rate -/
theorem rate_inv_e {K : ℝ} (hK : 0 < K) (lam α₀ : ℝ) :
    Rate (meshFilter lam α₀) (fun i => meshScale K i.e) (-(1 / K)) fun i => i.e⁻¹ :=
  (rate_exp (-(1 / K))).of_le (.of_forall fun i => le_of_eq (by rw [exp_div_meshScale hK i.e_pos i.e_lt]))

variable {d N : ℕ} {𝓛 : Submodule ℤ (E d)}

/-- the array data with the bounds of the factor -/
def ArraySpec.withFactor (D : ArraySpec (E d) 𝓛 (Fin d) N) (K cu U : ℝ) : ArraySpec (E d) 𝓛 (Fin d) N :=
  { D with K := K, cu := cu, U := U }

/-- the size of the range for `α` -/
def meshΔ (D : ArraySpec (E d) 𝓛 (Fin d) N) (α : ℝ) : ℝ :=
  max D.Δ (8 * ((D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β) / (1 - α ^ 2) + 1)

/-- the changing data: the factor `v (√(α ε) ·)`, the matrix `α I` and the box -/
def meshVar (D : ArraySpec (E d) 𝓛 (Fin d) N) (ν : Measure (E d)) (θ : E d → ℂ) (u : E d → ℝ) (e α : ℝ) : VarSpec (E d) where
  ν := ν.map fun x => √(α * e) • x
  θ := fun x => θ ((√(α * e))⁻¹ • x)
  u := fun w => u (√(α * e) • w)
  A := diagMap fun _ => α
  Ai := diagMap fun _ => α⁻¹
  α := α
  Δ := meshΔ D α
  B₀ := (1 + meshΔ D α) / (1 - α)

variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {D : ArraySpec (E d) 𝓛 (Fin d) N} (hD : D.OK) {α₀ : ℝ}
  (hα₀ : 0 < α₀) (hA : D.A = diagMap fun _ => α₀)

include hD hα₀ hA in
omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- the interpolants for the matrix `α I` with `α ≥ α₀` -/
theorem nodeOK_mesh (K cu U : ℝ) (ν : Measure (E d)) (θ : E d → ℂ) (u : E d → ℝ) : ∀ᶠ a in 𝓝[>] 0, ∀ e α, α₀ ≤ α →
    ((D.withFactor K cu U).vary (meshVar D ν θ u e α)).NodeOK a := by
  filter_upwards [hD.node] with a h e α hα
  have hAi : ∀ k, D.Ai k = α₀⁻¹ • k := fun k => by
    have h1 := hD.inv_A (α₀⁻¹ • k)
    rw [hA] at h1
    have h2 : diagMap (fun _ => α₀) (α₀⁻¹ • k) = k := by
      ext i; simp [inv_mul_cancel_left₀ hα₀.ne']
    rwa [h2] at h1
  refine ⟨h.trig, fun k hk => ⟨(h.freq k hk).1, ?_, (h.freq k hk).2.2⟩, h.coeff, h.near, h.crit, h.hess⟩
  have h3 := (h.freq k hk).2.1
  rw [hAi, norm_smul, Real.norm_of_nonneg (inv_pos.2 hα₀).le] at h3
  have hα' : 0 < α := hα₀.trans_le hα
  refine (norm_diagMap_le (fun _ => α⁻¹) (inv_pos.2 hα').le (fun _ => (abs_of_pos (inv_pos.2 hα')).le) k).trans ?_
  refine le_trans ?_ h3
  gcongr

omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem le_meshΔ (α : ℝ) : D.Δ ≤ meshΔ D α := le_max_left _ _

include hD in
omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem meshΔ_pos (α : ℝ) : 0 ≤ meshΔ D α := hD.Δ_nonneg.trans (le_meshΔ α)

include hD in
omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem rate_const_pos : 0 < (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β := by
  have := hD.β_pos
  positivity

include hD hα₀ hA in
omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- all properties of the array for one pair `(ε, α)` -/
theorem ok_mesh {K cu U : ℝ} {ν : Measure (E d)} {θ : E d → ℂ} {u : E d → ℝ} (hν : FactorRep ν θ K u) (hcu : 0 < cu)
    (hu : ∀ w, cu ≤ u w) (hU : ∀ w, |u w| ≤ U) {e α : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hα : α₀ ≤ α) (hα1 : α < 1) :
    ((D.withFactor K cu U).vary (meshVar D ν θ u e α)).OK := by
  have hα' : 0 < α := hα₀.trans_le hα
  have hs : 0 < √(α * e) := Real.sqrt_pos.2 (by positivity)
  have hs1 : √(α * e) ≤ 1 := Real.sqrt_le_one.2 ((mul_le_mul hα1.le he1 he.le zero_le_one).trans_eq (one_mul 1))
  have hK := hν.K_nonneg
  have h := (hν.scale hs).mono (mul_le_of_le_one_left hK hs1)
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 - α ^ 2 := by nlinarith
  have hΔ := meshΔ_pos hD α
  have hs₀ := rate_const_pos hD
  exact
    { finite := h.finite, band := h.band, K_nonneg := hK, meas := h.meas, phase := h.phase, fourier := h.fourier
      cu_pos := hcu, cu_le := fun w => hu _, le_U := fun w => hU _, cubature := hD.cubature, α_nonneg := hα'.le
      α_lt_one := hα1, norm_A := norm_diagMap_le _ hα'.le fun _ => (abs_of_pos hα').le
      inv_A := fun y => (diagMap_comp _ _ y).trans (diagMap_one _ (fun i => inv_mul_cancel₀ hα'.ne') y)
      symm_Ai := diagMap_symm _
      ϑ_pos := hD.ϑ_pos, ϑ_sq := hD.ϑ_sq, δ_pos := hD.δ_pos, γ_sq := hD.γ_sq, β_pos := hD.β_pos, Δ_nonneg := hΔ
      B₀_pos := show 0 < (1 + meshΔ D α) / (1 - α) by positivity
      range := by
        change α * ((1 + meshΔ D α) / (1 - α)) + α + meshΔ D α ≤ (1 + meshΔ D α) / (1 - α)
        have h3 : (1 + meshΔ D α) / (1 - α) - α * ((1 + meshΔ D α) / (1 - α)) = 1 + meshΔ D α := by field_simp
        linarith
      rate₁ := hD.rate₁, rate₂ := hD.rate₂
      rate₃ := by
        change (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β ≤ (1 - α ^ 2) / 8 * meshΔ D α ^ 2
        have h3 : 8 * ((D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β) / (1 - α ^ 2) + 1 ≤ meshΔ D α := le_max_right _ _
        set s := (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β with hs
        have h4 : 0 ≤ 8 * s / (1 - α ^ 2) := by positivity
        have h5 : meshΔ D α ≤ meshΔ D α ^ 2 := by nlinarith
        calc s = (1 - α ^ 2) / 8 * (8 * s / (1 - α ^ 2)) := by field_simp
          _ ≤ (1 - α ^ 2) / 8 * meshΔ D α ^ 2 := by gcongr; linarith
      c₀_pos := hD.c₀_pos, C₀_pos := hD.C₀_pos
      node := (nodeOK_mesh hD hα₀ hA K cu U ν θ u).mono fun a h => h e α hα
      one_le_Cn := hD.one_le_Cn, Cc_pos := hD.Cc_pos, le_W := hD.le_W, scale := hD.scale }

include hD hα₀ hA in
omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
/-- the uniform properties hold along `ε → 0`, with the loss `p = 2/K` -/
theorem unifVar_mesh {K₁ cu U : ℝ} {ν : Measure (E d)} {θ : E d → ℂ} {u : E d → ℝ} (hν : FactorRep ν θ K₁ u) (hcu : 0 < cu)
    (hu : ∀ w, cu ≤ u w) (hU : ∀ w, |u w| ≤ U) {lam : ℝ} (hlam : 1 ≤ lam) {K : ℝ} (hK : 0 < K) :
    UnifVar (D.withFactor K₁ cu U) (meshFilter lam α₀) (fun i => meshScale K i.e) (fun i => meshVar D ν θ u i.e i.α)
      (ν.real univ) α₀⁻¹ (2 / K) := by
  have ha := tendsto_mesh hK lam α₀
  have hs₀ := rate_const_pos hD
  set s := (D.η + 2 * D.δ) ^ 2 / 2 + (3 * D.J + 4) * D.β with hs
  have hr₃ : s ≤ D.Δ ^ 2 / 8 := by
    refine hD.rate₃.trans ?_
    have h1 : (1 - D.α ^ 2) / 8 ≤ 1 / 8 := by linarith [sq_nonneg D.α]
    calc _ ≤ 1 / 8 * D.Δ ^ 2 := by gcongr
      _ = _ := by ring
  have hΔ : 0 < D.Δ := lt_of_le_of_ne hD.Δ_nonneg fun h => by rw [← h] at hr₃; norm_num at hr₃; linarith
  -- the box is of order `ε⁻²`
  have hbox : ∀ i : MeshIndex lam α₀, 1 ≤ (1 + meshΔ D i.α) / (1 - i.α) ∧
      (1 + meshΔ D i.α) / (1 - i.α) ≤ 2 / α₀ * (2 + D.Δ + 8 * s / α₀) * i.e⁻¹ ^ 2 := fun i => by
    have e0 := i.e_pos
    have e1 : 1 ≤ i.e⁻¹ := (one_le_inv₀ e0).2 i.e_lt.le
    have a0 : 0 < i.α := hα₀.trans_le i.α_ge
    have a1 := i.α_lt
    have h1 : 0 < 1 - i.α := by linarith
    have h2 : α₀ * i.e ≤ 1 - i.α ^ 2 := by
      rw [i.rel]
      calc α₀ * i.e ≤ i.α * i.e := by gcongr; exact i.α_ge
        _ = i.e * 1 * i.α := by ring
        _ ≤ _ := by gcongr
    have h3 : α₀ * i.e / 2 ≤ 1 - i.α := by nlinarith
    have h4 := meshΔ_pos hD i.α
    have h5 : 1 + meshΔ D i.α ≤ (2 + D.Δ + 8 * s / α₀) * i.e⁻¹ := by
      have h6 : 8 * s / (1 - i.α ^ 2) ≤ 8 * s / α₀ * i.e⁻¹ := by
        rw [← div_eq_mul_inv, div_div]; gcongr
      have h7 : meshΔ D i.α ≤ D.Δ + (8 * s / α₀ * i.e⁻¹ + 1) :=
        max_le (le_add_of_nonneg_right (by positivity)) (by linarith)
      calc _ ≤ (2 + D.Δ) * 1 + 8 * s / α₀ * i.e⁻¹ := by linarith
        _ ≤ (2 + D.Δ) * i.e⁻¹ + 8 * s / α₀ * i.e⁻¹ := by gcongr
        _ = _ := by ring
    constructor
    · rw [one_le_div h1]; linarith
    · calc _ ≤ (2 + D.Δ + 8 * s / α₀) * i.e⁻¹ / (α₀ * i.e / 2) := by gcongr
        _ = _ := by field_simp
  refine ⟨fun i => ok_mesh hD hα₀ hA hν hcu hu hU i.e_pos i.e_lt.le i.α_ge i.α_lt, fun i => real_map_smul.le,
    fun i => (hbox i).1, by positivity, ?_, hΔ, fun i => le_meshΔ _, hr₃, fun i => ?_, ?_⟩
  · have h1 := ((rate_inv_e hK lam α₀).pow ha 2).const_mul ha (2 / α₀ * (2 + D.Δ + 8 * s / α₀))
    refine (h1.mono (le_of_eq (by push_cast; ring))).of_le (.of_forall fun i => ?_)
    have h2 := hbox i
    exact abs_le_abs_of_nonneg (zero_le_one.trans h2.1) h2.2
  · have hα' : 0 < i.α := hα₀.trans_le i.α_ge
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_pos.2 hα₀).le fun x => ?_
    refine (norm_diagMap_le (fun _ => i.α⁻¹) (inv_pos.2 hα').le (fun _ => (abs_of_pos (inv_pos.2 hα')).le) x).trans ?_
    gcongr; exact i.α_ge
  · filter_upwards [ha.eventually (nodeOK_mesh hD hα₀ hA K₁ cu U ν θ u)] with i h using h _ _ i.α_ge

include hD hα₀ hA in
/-- **the arrays of Lemma 8.3 are good** for all small `ε`, as soon as `2 d / K < β` -/
theorem eventually_good_mesh {K₁ cu U : ℝ} {ν : Measure (E d)} {θ : E d → ℂ} {u : E d → ℝ} (hν : FactorRep ν θ K₁ u)
    (hcu : 0 < cu) (hu : ∀ w, cu ≤ u w) (hU : ∀ w, |u w| ≤ U) {lam : ℝ} (hlam : 1 ≤ lam) {K : ℝ} (hK : 0 < K)
    (hdK : d * (2 / K) < D.β) : ∀ᶠ i : MeshIndex lam α₀ in meshFilter lam α₀,
      ((D.withFactor K₁ cu U).vary (meshVar D ν θ u i.e i.α)).Good (meshScale K i.e) :=
  (unifVar_mesh hD hα₀ hA hν hcu hu hU hlam hK).eventually_good (tendsto_mesh hK lam α₀)
    (by rw [finrank_euclideanSpace_fin]; exact hdK)
end SGF
