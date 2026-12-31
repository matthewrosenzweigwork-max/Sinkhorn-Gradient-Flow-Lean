module
public import SinkhornGradientFlow.Nested.MeshAlong
public import SinkhornGradientFlow.Background.CutOmit
public import SinkhornGradientFlow.Background.CutInverse
import SinkhornGradientFlow.Background.CutKernel

/-! # The functions of the array of Section 8.2: smoothness and first bounds

Support for rows N217-N219 (manuscript, l. 10043-10260): the translation to the shared lemmas on sums over the sites, the bounds of
`u`, smoothness of `T_a μ_X`, `ρ_X`, `ρ_R`, and `0 ≤ ρ_R ≤ ρ_X ≤ C`. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- the bounds of the background factor; they pass to `u` for all `ε`, `α` -/
theorem band_facts (hd : 0 < d) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    ∃ m U K : ℝ, 0 < m ∧ 0 < U ∧ 0 ≤ K ∧ (∀ x, m ≤ v x) ∧ (∀ x, |v x| ≤ U) ∧ Arr.HasBand K U v := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨m, hm, h1⟩ := hv.1
  obtain ⟨ν, θ, K, h⟩ := hv.exists_rep
  have h2 := h.hasBand.mono (K' := K) (m' := ν.real univ + 1) le_rfl (by linarith)
  exact ⟨m, ν.real univ + 1, K, hm, by positivity, h.K_nonneg, h1, h2.abs_le h.K_nonneg (by positivity), h2⟩

namespace Par
variable {D : Par d N} {e a α : ℝ} {v : E d → ℝ} {X : Fin N × D.𝓛 → E d}

theorem OK.withB (hD : D.OK) {B₀ : ℝ} (h : 0 < B₀) : (D.withB B₀).OK := { hD with B₀_pos := h }

theorem OK.isZLattice (hD : D.OK) : ∃ _ : DiscreteTopology D.𝓛, IsZLattice ℝ D.𝓛 := by
  have := hD.discrete
  exact ⟨this, ⟨hD.span⟩⟩

/-- the scale is small enough for the shared lemmas; `W` bounds the displaced nodes -/
@[expose] def Small (D : Par d N) (W a : ℝ) : Prop := 0 < a ∧ a ≤ 1 ∧ D.r a ≤ a ∧ ∀ k, ‖D.wt (D.t a) k‖ ≤ W

theorem OK.small (hD : D.OK) : ∃ W : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), D.Small W a := by
  refine ⟨∑ i, ‖D.w i‖ + D.C, ?_⟩
  filter_upwards [hD.tendsto_t.eventually hD.interp, hD.t_le 0 one_pos, hD.r_le 1 one_pos, Ioo_mem_nhdsGT one_pos] with a h1 h2 h3 h4
  refine ⟨h4.1, h4.2.le, by simpa using h3, fun k => ?_⟩
  have h5 : ‖D.wt (D.t a) k‖ ≤ ‖D.w k‖ + ‖D.wt (D.t a) k - D.w k‖ := by
    have := norm_add_le (D.w k) (D.wt (D.t a) k - D.w k); rwa [add_sub_cancel] at this
  have h6 := Finset.single_le_sum (f := fun i => ‖D.w i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ k)
  have h7 := (h1.2 k).1
  have h8 : D.C * D.t a ≤ D.C := mul_le_of_le_one_right hD.C_pos.le (by simpa using h2)
  linarith

theorem pos_eq (a : ℝ) (X : Fin N × D.𝓛 → E d) (j : Fin N × D.𝓛) : D.pos a X j = Cut.pos D.𝓛 (D.wt (D.t a)) a j + X j := rfl
theorem mass_eq (a : ℝ) : D.mass a = Cut.mass D.𝓛 D.om a := rfl
theorem Tμ_eq (ϑ : E d → ℝ) (a : ℝ) (X : Fin N × D.𝓛 → E d) : D.Tμ ϑ a X = Cut.smooth ϑ D.om (D.wt (D.t a)) a X := rfl
theorem ρ_eq (e a α : ℝ) (v : E d → ℝ) (X : Fin N × D.𝓛 → E d) : D.ρ e a α v X = Cut.heatSum (uu e α v) D.om (D.wt (D.t a)) a X := rfl

theorem IsMotion.le {W : ℝ} (hX : D.IsMotion e a X) (h : D.Small W a) (j : Fin N × D.𝓛) : ‖X j‖ ≤ a := (hX.1 j).trans h.2.2.1

theorem OK.mass_pos (hD : D.OK) (ha : 0 < a) (j : Fin N × D.𝓛) : 0 < D.mass a j := by
  obtain ⟨_, _⟩ := hD.isZLattice
  exact mul_pos (mul_pos (pow_pos ha d) (ZLattice.covolume_pos D.𝓛 volume)) (hD.cubature.pos _)

/-- the retained sites are finitely many -/
theorem OK.finite_ret (hD : D.OK) (e : ℝ) (ha : 0 < a) : (D.ret e a).Finite := by
  obtain ⟨_, _⟩ := hD.isZLattice
  refine (Cut.finite_ball (D.wt (D.t a)) ha (√d * |D.R e a|)).subset fun j hj => ?_
  change ‖D.pos0 a j‖ ≤ _
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => (sq_le_sq' (by linarith [norm_nonneg (D.pos0 a j i), abs_nonneg (D.R e a)])
    ((hj i).trans (le_abs_self _)) : ‖D.pos0 a j i‖ ^ 2 ≤ |D.R e a| ^ 2))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (abs_nonneg _)]

theorem uu_bounds {m U : ℝ} (h1 : ∀ x, m ≤ v x) (h2 : ∀ x, |v x| ≤ U) (e α : ℝ) (w : E d) : m ≤ uu e α v w ∧ |uu e α v w| ≤ U := ⟨h1 _, h2 _⟩

/-- the bound and the smoothness of `ρ_X`, `ρ_R` and of the omitted part; `C` does not depend on `B₀`, `ε`, `v` -/
theorem OK.exists_sum_bound (hD : D.OK) (W : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (B₀ e a α : ℝ), D.Small W a → ∀ X, (D.withB B₀).IsMotion e a X → ∀ (v : E d → ℝ) (m U : ℝ),
    0 < m → (∀ x, m ≤ v x) → (∀ x, |v x| ≤ U) → ContDiff ℝ ∞ (D.ρ e a α v X) ∧ ContDiff ℝ ∞ ((D.withB B₀).ρR e a α v X) ∧
      (∀ y, (D.withB B₀).ρR e a α v X y ≤ D.ρ e a α v X y) ∧ (∀ y, 0 ≤ (D.withB B₀).ρR e a α v X y) ∧ (∀ y, D.ρ e a α v X y ≤ C * U) ∧
      (∀ y, D.ρ e a α v X y - (D.withB B₀).ρR e a α v X y =
        ∑' j : ↥(((D.withB B₀).ret e a)ᶜ), D.mass a j.1 * (uu e α v (D.pos a X j.1) * g (y - D.pos a X j.1))) ∧
      ∀ y, Summable fun j => D.mass a j * (uu e α v (D.pos a X j) * g (y - D.pos a X j)) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨B, hB, hS⟩ := Cut.exists_spread (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W
  obtain ⟨C, hC, h⟩ := Cut.Spread.gauss_sum (d := d) 0
  refine ⟨C * B, by positivity, fun B₀ e a α ha X hX v m U hm h1 h2 => ?_⟩
  have hX' : ∀ j, ‖X j‖ ≤ a := fun j => (hX.1 j).trans ha.2.2.1
  have hs := hS (D.wt (D.t a)) a X ha.2.2.2 ha.1 ha.2.1 hX'
  have hu : ∀ z, |uu e α v z| ≤ U := fun z => h2 _
  have hg : ∀ z : E d, 0 < g z := fun z => by unfold g; positivity
  have hsum : ∀ y, Summable fun j => D.mass a j * (uu e α v (D.pos a X j) * g (y - D.pos a X j)) := fun y => by
    have h3 := (h hs (uu e α v) U 0 y hu le_rfl (fun _ => norm_nonneg _) 0 le_rfl).1.mul_left U
    refine h3.of_norm_bounded fun j => ?_
    have h4 := (hD.mass_pos ha.1 j).le
    rw [norm_mul, norm_mul, Real.norm_of_nonneg h4, norm_iteratedFDeriv_zero, Real.norm_eq_abs (uu _ _ _ _)]
    calc _ ≤ D.mass a j * (U * ‖g (y - D.pos a X j)‖) := by gcongr; exact hu _
      _ = _ := by rw [mul_left_comm]; rfl
  have hnn : ∀ y j, 0 ≤ D.mass a j * (uu e α v (D.pos a X j) * g (y - D.pos a X j)) := fun y j =>
    mul_nonneg (hD.mass_pos ha.1 j).le (mul_nonneg (hm.le.trans (h1 _)) (hg _).le)
  have h5 := h hs (uu e α v) U 0 0 hu le_rfl (fun _ => norm_nonneg _) 0 le_rfl
  have h6 := h (hs.subtype ((D.withB B₀).ret e a)) (uu e α v) U 0 0 hu le_rfl (fun _ => norm_nonneg _) 0 le_rfl
  refine ⟨h5.2.2.1, h6.2.2.1, fun y => ?_, fun y => tsum_nonneg fun j => hnn y j.1, fun y => ?_, fun y => ?_, hsum⟩
  · exact Summable.tsum_subtype_le _ _ (hnn y) (hsum y)
  · have h7 := (h hs (uu e α v) U 0 y hu le_rfl (fun _ => norm_nonneg _) 0 le_rfl).2.2.2
    rw [norm_iteratedFDeriv_zero] at h7
    refine (le_abs_self _).trans (h7.trans_eq ?_)
    simp; ring
  · rw [sub_eq_iff_eq_add, add_comm]
    exact ((hsum y).tsum_subtype_add_tsum_subtype_compl _).symm

/-- `T_a μ_X` is smooth and bounded, at every small scale -/
theorem OK.smooth_Tμ (hD : D.OK) {ϑ : E d → ℝ} (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (W : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ a, D.Small W a → ∀ X : Fin N × D.𝓛 → E d, (∀ j, ‖X j‖ ≤ a) →
    ContDiff ℝ ∞ (D.Tμ ϑ a X) ∧ ∀ y, |D.Tμ ϑ a X y| ≤ C := by
  obtain ⟨_, _⟩ := hD.isZLattice
  have hom := fun k => (hD.cubature.pos k).le
  obtain ⟨B, hB, hS⟩ := Cut.exists_spread (𝓛 := D.𝓛) hom hD.cubature.sum_one W
  obtain ⟨B', hB', hS'⟩ := Cut.sum_weight_le (𝓛 := D.𝓛) hom hD.cubature.sum_one W
  obtain ⟨C, hC, hk⟩ := Cut.ker_abs_le (isSymbol_iff.1 hϑ) (d + 1)
  refine ⟨C * B', by positivity, fun a ha X hX => ?_⟩
  have ha0 := ha.1
  have hs := hS (D.wt (D.t a)) a X ha.2.2.2 ha.1 ha.2.1 hX
  have hG : ∀ j, ContDiff ℝ ∞ fun y => ker ϑ a (y - D.pos a X j) := fun j => (Cut.contDiff_ker (isSymbol_iff.1 hϑ) ha0).comp (contDiff_id.sub contDiff_const)
  refine ⟨(hs.series hG fun n => ?_).1, fun y => ?_⟩
  · obtain ⟨C', hC', h'⟩ := Cut.ker_decay (isSymbol_iff.1 hϑ) (d + 1) n
    refine ⟨C' * a⁻¹ ^ (d + n), by positivity, fun j y => ?_⟩
    have e1 := Cut.iteratedFDeriv_shift (ker ϑ a) n (D.pos a X j) y
    rw [e1]
    refine (h' a ha0 _).trans ?_
    gcongr
    exact le_div_self (norm_nonneg _) ha0 ha.2.1
  · have h1 := (hS' (D.wt (D.t a)) a X ha.2.2.2 ha0 hX y).1
    have h2 : ‖∑' j, D.mass a j * ker ϑ a (y - D.pos a X j)‖ ≤ ∑' j, C * a⁻¹ ^ d * (D.mass a j * (1 + ‖y - D.pos a X j‖ / a)⁻¹ ^ (d + 1)) := by
      refine tsum_of_norm_bounded (h1.1.mul_left _).hasSum fun j => ?_
      have h4 := (hD.mass_pos ha0 j).le
      rw [norm_mul, Real.norm_of_nonneg h4]
      calc _ ≤ D.mass a j * (C * a⁻¹ ^ d * (1 + ‖y - D.pos a X j‖ / a)⁻¹ ^ (d + 1)) := mul_le_mul_of_nonneg_left (hk a ha0 _) h4
        _ = _ := mul_left_comm _ _ _
    refine h2.trans ?_
    rw [tsum_mul_left]
    calc _ ≤ C * a⁻¹ ^ d * (B' * a ^ d) := mul_le_mul_of_nonneg_left h1.2 (by positivity)
      _ = _ := by rw [inv_pow]; field_simp
end Par
end SGF.MeshText
