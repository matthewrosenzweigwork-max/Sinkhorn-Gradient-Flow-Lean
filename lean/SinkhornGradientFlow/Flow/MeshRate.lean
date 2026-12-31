module
public import SinkhornGradientFlow.Background.MeshMain
import SinkhornGradientFlow.Ranges.Choice

/-! # Lemma 8.3 with the rate `ε²`: (sh:loss), l. 10248–10255

The proof is the one of `Background/MeshMain`; a larger constant `CK` gives the rate `ε²` for the derivatives of the log ratio. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {d N : ℕ} {𝓛 : Submodule ℤ (E d)}

/-- the numerical conditions: `K = 8 (d + 2) k / β` -/
theorem mesh_budget_rate {β k D : ℝ} (hβ : 0 < β) (hk : 1 ≤ k) (hD : 0 ≤ D) : 0 < 8 * (D + 2) / β * k ∧
    D * (2 / (8 * (D + 2) / β * k)) < β ∧
      k / (2 * (8 * (D + 2) / β * k)) + 2 / (8 * (D + 2) / β * k) < β - max D k * (2 / (8 * (D + 2) / β * k)) := by
  have hK : 0 < 8 * (D + 2) / β * k := by positivity
  have h1 : β * (8 * (D + 2) / β * k) = 8 * (D + 2) * k := by field_simp
  set K := 8 * (D + 2) / β * k
  have hm : max D k ≤ D + k := max_le (by linarith) (by linarith)
  refine ⟨hK, ?_, ?_⟩
  · rw [mul_div_assoc', div_lt_iff₀ hK, h1]; nlinarith
  · rw [lt_sub_iff_add_lt, mul_div_assoc', show k / (2 * K) = k / 2 / K by field_simp, ← add_div, ← add_div, div_lt_iff₀ hK, h1]
    nlinarith

section main
variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {D : ArraySpec (E d) 𝓛 (Fin d) N} (hD : D.OK) {α₀ : ℝ}
  (hα₀ : 0 < α₀) (hA : D.A = diagMap fun _ => α₀)

include hD hα₀ hA in
/-- `mesh_index` with the rate `ε²` in place of an arbitrary `δ` -/
theorem mesh_index_rate {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ p q : Fin N × 𝓛, p ≠ q → σ ≤ ‖(D.w p.1 + (p.2 : E d)) - (D.w q.1 + (q.2 : E d))‖) [NeZero d] {lam : ℝ}
    (hlam : 1 ≤ lam) {k : ℕ} {K : ℝ} (hK : 0 < K) (hdK : d * (2 / K) < D.β)
    (hkK : k / (2 * K) + 2 / K < D.β - max (d : ℝ) k * (2 / K)) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    ∀ᶠ i : MeshIndex lam α₀ in meshFilter lam α₀, ∀ (ε : Coeff) (b : PTwo (E d)), ε.1 = i.e →
      IsScaledBackground ε lam i.α v b →
      ∃ (p s : PTwo (E d)) (n : ℕ) (x : Fin n → E d) (a : Fin n → ℝ) (κ : ℝ) (g : E d → ℝ),
        HasAnalyticDensity p.meas ∧ IsStrictEquilibrium ε p x a s κ ∧ HasLogRatio p b g ∧
        (∀ i' j, i' ≠ j → √α₀ * σ / 2 * meshScale K i.e * √i.e ≤ dist (x i') (x j)) ∧
        ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ i.e ^ 2 := by
  obtain ⟨cu, hcu, hu⟩ := hv.1
  obtain ⟨ν, θ, K₁, hν⟩ := hv.exists_rep
  have := hν.finite
  obtain ⟨U, -, hU⟩ := exists_factor_bound hν.band hν.meas hν.phase hν.fourier
  have ha := tendsto_mesh hK lam α₀
  have hV := unifVar_mesh hD hα₀ hA hν hcu hu hU hlam hK
  have hp : Module.finrank ℝ (E d) * (2 / K) < D.β := by rw [finrank_euclideanSpace_fin]; exact hdK
  obtain ⟨s', hs1, hs2⟩ := exists_between hkK
  have hs0 : 0 < D.β - max (d : ℝ) k * (2 / K) := lt_of_le_of_lt (by positivity) hkK
  have hlog := hV.eventually_logL ha hp (n := k) hs0
    (by
      rw [finrank_euclideanSpace_fin]
      change _ ≤ D.β - (d : ℝ) * (2 / K)
      gcongr; exact le_max_left _ _)
    (by
      change _ ≤ D.β - (k : ℝ) * (2 / K)
      gcongr; exact le_max_right _ _) hs2
  -- the norm of the map back to the original variable
  set R : MeshIndex lam α₀ → ℝ := fun i => max 1 (√α₀)⁻¹ * Real.exp (-(-(1 / (2 * K)) / meshScale K i.e ^ 2)) with hR
  have hRr : Rate (meshFilter lam α₀) (fun i => meshScale K i.e) (-(1 / (2 * K))) R := (rate_exp _).const_mul ha _
  have hRe : ∀ i : MeshIndex lam α₀, Real.exp (-(-(1 / (2 * K)) / meshScale K i.e ^ 2)) = (√i.e)⁻¹ := fun i => by
    have h1 := exp_div_meshScale hK i.e_pos i.e_lt
    have h2 : Real.exp (-(-(1 / (2 * K)) / meshScale K i.e ^ 2)) ^ 2 = i.e⁻¹ := by
      rw [← h1, ← Real.exp_natCast_mul]; congr 1; push_cast; field_simp
    rw [← Real.sqrt_inv, ← h2, Real.sqrt_sq (Real.exp_pos _).le]
  have hfin : Rate (meshFilter lam α₀) (fun i => meshScale K i.e) (s' - k / (2 * K)) fun i =>
      2 * R i ^ k * Real.exp (-(s' / meshScale K i.e ^ 2)) :=
    (((hRr.pow ha k).const_mul ha 2).mul (rate_exp s')).mono (le_of_eq (by ring))
  filter_upwards [hV.eventually_good ha hp, hV.eventually_separated ha hσ hsep, hlog,
    hfin (2 / K) (by linarith), eventually_pos ha] with i g1 g2 g3 g4 g5 ε b hε hb
  have hO := hV.ok i
  have e0 := i.e_pos
  have he2 : Real.exp (-(2 / K / meshScale K i.e ^ 2)) = i.e ^ 2 := by
    have h1 := exp_div_meshScale hK i.e_pos i.e_lt
    rw [show -(2 / K / meshScale K i.e ^ 2) = (2 : ℕ) * -(-(-(1 / K) / meshScale K i.e ^ 2)) by push_cast; ring, Real.exp_natCast_mul, Real.exp_neg, h1,
      inv_inv]
  have a0 : 0 < i.α := hα₀.trans_le i.α_ge
  have hα : ∀ _ : Fin d, 0 < i.α ∧ i.α < 1 := fun _ => ⟨a0, i.α_lt⟩
  have hinj : ∀ X, ((D.withFactor K₁ cu U).vary (meshVar D ν θ v i.e i.α)).IsMotion (meshScale K i.e) X →
      Function.Injective (((D.withFactor K₁ cu U).vary (meshVar D ν θ v i.e i.α)).pos (meshScale K i.e) X) :=
    fun X hX p q hpq => by
      by_contra hne
      have h1 := g2 X hX p q hne
      rw [hpq, sub_self, norm_zero] at h1
      have : 0 < meshScale K i.e * (σ / 2) := by positivity
      linarith
  obtain ⟨X, hX, s, p, ⟨n, x, c, κ, hstr⟩, hs, hpm⟩ := ArraySpec.exists_laws hO g1 (T := rootMap ε fun _ => i.α)
    (T' := rootInv ε fun _ => i.α) (inner_rootMap hα) (rootMap_rootInv hα) (rootInv_rootMap hα) hinj
  -- the background in the coordinate `w`
  have hb' : IsBackground ε (fun _ => lam) (fun _ => i.α) (meshVar D ν θ v i.e i.α).u b := by
    have h1 := hb.isBackground (by linarith) a0
    rwa [hε] at h1
  have hua := hV.analytic_u i
  obtain ⟨Kb, hKb, hbK⟩ := exists_background_eq (ε := ε) (lam := fun _ => lam) (α := fun _ => i.α) hα (fun _ => by
      rw [hε, i.rel]; field_simp) (ArraySpec.u_pos hO) hua.1.continuous (fun w =>
      hcu.trans_le (heat_mem_Icc hua.1.continuous hO.cu_le hO.le_U w).1) hua.2.continuous hb'
  have hT' : ‖rootInv ε fun _ : Fin d => i.α‖ ≤ R i := by
    have h1 : 0 < √(ε.1 * i.α) := Real.sqrt_pos.2 (mul_pos ε.2 a0)
    refine (ContinuousLinearMap.opNorm_le_bound _ (inv_pos.2 h1).le fun x =>
      norm_diagMap_le _ (inv_pos.2 h1).le (fun _ => (abs_of_pos (inv_pos.2 h1)).le) x).trans ?_
    simp only [hR, hRe]
    rw [hε, Real.sqrt_mul e0.le, mul_inv, mul_comm]
    have h2 : (√i.α)⁻¹ ≤ (√α₀)⁻¹ := by
      have := Real.sqrt_pos.2 hα₀
      gcongr; exact i.α_ge
    have : 0 < (√i.e)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 e0)
    gcongr; exact h2.trans (le_max_right _ _)
  have hR1 : 1 ≤ R i := by
    simp only [hR, hRe]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      ((one_le_inv₀ (Real.sqrt_pos.2 e0)).2 (Real.sqrt_le_one.2 i.e_lt.le))
  obtain ⟨l1, l2⟩ := g3 X hX
  obtain ⟨r1, r2⟩ := ArraySpec.jetLe_logV hO g1 hX (T := rootMap ε fun _ => i.α) (T' := rootInv ε fun _ => i.α)
    (inner_rootMap hα) (rootInv_rootMap hα) hKb hpm hbK l1 l2 hR1 hT'
  refine ⟨p, s, n, x, c, κ, _, ?_, hstr, r1, fun i' j hij => ?_, fun j hj y =>
    (r2 y j hj).trans ((le_abs_self _).trans (g4.trans_eq he2))⟩
  · rw [hpm]
    exact ArraySpec.hasAnalyticDensity_second hO g1 hX (inner_rootMap hα) (rootMap_rootInv hα) (rootInv_rootMap hα)
  · obtain ⟨q, -, hq⟩ := hstr.mem_atoms hs i'
    obtain ⟨q', -, hq'⟩ := hstr.mem_atoms hs j
    have hqq : q ≠ q' := fun h => hij (hstr.injective (by rw [← hq, ← hq', h]))
    have h1 := g2 X hX q q' hqq
    have h2 : ∀ z : E d, ‖rootMap ε (fun _ => i.α) z‖ = √i.e * √i.α * ‖z‖ := fun z => by
      have h3 : rootMap ε (fun _ => i.α) z = √(ε.1 * i.α) • z := by ext j; simp [rootMap]
      rw [h3, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hε, Real.sqrt_mul e0.le]
    rw [← hq, ← hq', dist_eq_norm, ← map_sub, h2]
    have h4 : √α₀ ≤ √i.α := Real.sqrt_le_sqrt i.α_ge
    calc √α₀ * σ / 2 * meshScale K i.e * √i.e = √i.e * √α₀ * (meshScale K i.e * (σ / 2)) := by ring
      _ ≤ _ := by gcongr
end main

/-- **Lemma 8.3 with explicit constants and the rate `ε²`** for a lattice with an interpolated cubature: `cd` and `CK` depend on the cubature
only, and `K = CK k` -/
theorem mesh_rate_of_cubature {d : ℕ} [NeZero d] (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {M n₀ : ℝ} {J : ℕ}
    (hcub : HasInterpolatedCubature 𝓛 M n₀ J False) (hn : n₀ < M) : ∃ cd > 0, ∃ CK > 0, ∀ L : ℝ, 1 < L → ∀ k : ℕ, 1 ≤ k →
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ (ε : Coeff) (α : ℝ) (b : PTwo (E d)),
      ε.1 = e → 0 < α → α < 1 → 1 - α ^ 2 = e * ((1 + L) / 2) * α → IsScaledBackground ε ((1 + L) / 2) α v b →
      ∃ (p s : PTwo (E d)) (n : ℕ) (x : Fin n → E d) (a : Fin n → ℝ) (κ : ℝ) (g : E d → ℝ),
        HasAnalyticDensity p.meas ∧ IsStrictEquilibrium ε p x a s κ ∧ HasLogRatio p b g ∧
        (∀ i j, i ≠ j → cd * (√(CK * k * Real.log (1 / e)))⁻¹ * √e ≤ dist (x i) (x j)) ∧
        ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ e ^ 2 := by
  -- the matrix `α₀ I`
  obtain ⟨α₀, hα1, hα0, hαM⟩ : ∃ α₀ : ℝ, α₀ < 1 ∧ 0 < α₀ ∧ n₀ / α₀ ^ 2 < M := by
    have h1 : Tendsto (fun x : ℝ => n₀ / x ^ 2) (𝓝[<] 1) (𝓝 (n₀ / 1 ^ 2)) :=
      ((tendsto_const_nhds.div (tendsto_id.pow 2) (by norm_num)) : Tendsto _ (𝓝 (1 : ℝ)) _).mono_left nhdsWithin_le_nhds
    rw [one_pow, div_one] at h1
    have h2 : ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1 := eventually_mem_nhdsWithin
    have h3 : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
    exact (h2.and (h3.and (h1.eventually (gt_mem_nhds hn)))).exists
  obtain ⟨N, D, hD, hA, -⟩ := exists_spec (fun _ : Fin d => ⟨hα0, hα1⟩) mesh_isFactor_one 𝓛 hcub fun _ => hαM
  obtain ⟨σ, hσ, hsep⟩ := exists_site_separation (𝓛 := 𝓛) hD.cubature.distinct
  have hβ := hD.β_pos
  refine ⟨√α₀ * σ / 2, by positivity, 8 * (d + 2) / D.β, by positivity, fun L hL k hk v hv => ?_⟩
  obtain ⟨hK, hdK, hkK⟩ := mesh_budget_rate (D := (d : ℝ)) hβ (by exact_mod_cast hk : (1 : ℝ) ≤ k) (Nat.cast_nonneg d)
  have hlam : 1 ≤ (1 + L) / 2 := by linarith
  have h1 := eventually_comap.1 (mesh_index_rate hD hα0 hA hσ hsep hlam hK hdK hkK hv)
  have h2 : 0 < (1 - α₀ ^ 2) / ((1 + L) / 2) := div_pos (by nlinarith) (by linarith)
  filter_upwards [h1, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h2)] with e g1 g2 g3 g4 ε α b hε ha0 ha1 hrel hb
  have g2 : 0 < e := g2
  have hαα : α₀ ≤ α := by
    rw [lt_div_iff₀ (by linarith)] at g4
    have h3 : e * ((1 + L) / 2) * α ≤ e * ((1 + L) / 2) * 1 := by
      have : 0 < e * ((1 + L) / 2) := by positivity
      gcongr
    exact (pow_le_pow_iff_left₀ hα0.le ha0.le two_ne_zero).1 (by linarith)
  exact g1 ⟨(e, α), ⟨g2, g3⟩, ⟨hαα, ha1⟩, hrel⟩ rfl ε b hε hb

/-- **(sh:loss)**: Lemma 8.3 with the rate `ε²` -/
theorem mesh_rate {d : ℕ} (hd : 3 ≤ d) : ∃ cd > 0, ∀ L : ℝ, 1 < L → ∀ k : ℕ, 2 ≤ k → ∃ K > 0, ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ,
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ (ε : Coeff) (α : ℝ) (b : PTwo (E d)), ε.1 = e → 0 < α → α < 1 → 1 - α ^ 2 = e * ((1 + L) / 2) * α →
      IsScaledBackground ε ((1 + L) / 2) α v b → ∃ (p s : PTwo (E d)) (n : ℕ) (x : Fin n → E d) (a : Fin n → ℝ) (κ : ℝ) (g : E d → ℝ),
        HasAnalyticDensity p.meas ∧ IsStrictEquilibrium ε p x a s κ ∧ HasLogRatio p b g ∧
        (∀ i j, i ≠ j → cd * (√(K * Real.log (1 / e)))⁻¹ * √e ≤ dist (x i) (x j)) ∧ ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ C * e ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨𝓛, h1, h2, J, h3⟩ := unitCubature_of_three_le hd
  have : IsZLattice ℝ 𝓛 := ⟨h2⟩
  obtain ⟨cd, hcd, CK, hCK, H⟩ := mesh_rate_of_cubature 𝓛 h3 (by norm_num)
  refine ⟨cd, hcd, fun L hL k hk => ⟨CK * k, ?_, fun v hv => ⟨1, ?_⟩⟩⟩
  · have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  · simpa only [one_mul] using H L hL k (by omega) v hv

end SGF
