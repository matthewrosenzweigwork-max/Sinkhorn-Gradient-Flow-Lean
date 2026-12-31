module
public import SinkhornGradientFlow.Background.CutRowTrunc
public import SinkhornGradientFlow.Background.CutFactors

/-! # Continuity of the gradient in the motions

Manuscript, l. 6539-6540 (N141): at a fixed scale the gradient of `log (F/G)` is continuous in the motions of the sites and in the point. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- `F` in the notation of the general lemmas -/
theorem FD_eq_facF (hD : D.OK) {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) (e : E d → ℝ) :
    D.FD ϑ a X e = Cut.facF ϑ D.u D.om (D.wt (D.t a)) a (D.l a) (dgL D.α) (hD.finite_ret ha).toFinset X e := by
  funext z
  rw [Data.FD, Cut.facF]
  congr 1; funext w
  rw [Data.βd, Cut.dens, Data.ρR, hD.SR_eq_sum ha]
  rfl

theorem GD_eq_facG (hD : D.OK) {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) :
    D.GD a X = Cut.facG D.u D.om (D.wt (D.t a)) a (dgL D.α) (hD.finite_ret ha).toFinset X := by
  funext z
  rw [Data.GD, hD.SR_eq_sum ha, Cut.facG]
  rfl

/-- **l. 6539–6540**: at a fixed small scale `∇ log (F/G)` is continuous in the motions and in the point -/
theorem gradient_continuous (hF : Full D ϑ χ) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (X : ℕ → Fin N × D.𝓛 → E d) (Y : Fin N × D.𝓛 → E d) (e : ℕ → E d → ℝ) (e' : E d → ℝ)
    (z : ℕ → E d) (y : E d), (∀ n, D.IsMotion a (X n)) → D.IsMotion a Y → (∀ n, D.IsInverse χ a (X n) (e n)) → D.IsInverse χ a Y e' →
      (∀ j, Tendsto (fun n => X n j) atTop (𝓝 (Y j))) → Tendsto z atTop (𝓝 y) →
      Tendsto (fun n => gradient (D.fX ϑ a (X n) (e n)) (z n)) atTop (𝓝 (gradient (D.fX ϑ a Y e') y)) := by
  have hD := hF.ok
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.exists_node
  obtain ⟨ν, θ, K, hrep⟩ := hD.exists_rep
  obtain ⟨cu, U, hcu, hu, hU⟩ := hD.exists_u_bound
  obtain ⟨α', hα0, hα1, hA⟩ := hD.exists_Az_bound
  obtain ⟨C, a₀, hC, ha₀, -, hb⟩ := Cut.hasBand_cutoff (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W hF.symχ hD.δ_pos K
  filter_upwards [hW, cX_facts hF hU, hD.ret_nonempty, eventually_small ha₀, hD.interp_t] with a ⟨ha, ha1, hr, hw, hXa⟩ h2 ⟨j₀, hj₀⟩ h4 h5
    X Y e e' z y hX hY he he' hXY hz
  set F := (hD.finite_ret ha).toFinset
  have hF0 : ∃ j ∈ F, 0 < D.om j.1 := ⟨j₀, (hD.finite_ret ha).mem_toFinset.2 hj₀, hD.cubature.pos _⟩
  have hoff : ∀ Z, D.IsMotion a Z → ∀ j ∉ F, Z j = 0 := fun Z hZ => hD.isMotion_off ha hZ
  have hQ := hasBand_scaled_poly hD.α_mem hF.dim ha h5.1
  have hm : 0 ≤ ∑ j ∈ F, Cut.mass D.𝓛 D.om a j := Finset.sum_nonneg fun j _ => hD.mass_nonneg ha.le j
  have key := Cut.tendsto_gradient_logFG (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one (w := D.wt (D.t a)) (φ := ϑ) (ψ := χ) (u := D.u)
    (Q := fun y => D.P (D.t a) (a⁻¹ • dg (fun i => (D.α i)⁻¹) y)) hF.symϑ hD.θ₂_pos hrep.hasBand (fun x => hcu.trans_le (hu x)) (A := dgL D.α)
    hα0 hα1 hA ha ha1 hF0 (D.l a) hF.symχ (X := X) (Y := Y) (fun n => ⟨hXa _ (hX n), hoff _ (hX n)⟩) ⟨hXa _ hY, hoff _ hY⟩ hXY
    (fun Z hZ hZF => (hb a ha h4.2 ν θ D.u hrep (D.wt (D.t a)) Z F hw hZ hZF).mul hQ
      (mul_nonneg (mul_nonneg hC.le measureReal_nonneg) (add_nonneg zero_le_one hm)) (mul_nonneg hD.C_pos.le (pow_nonneg (inv_nonneg.2 (D.t_pos a).le) _)))
    he he' (h2 Y hY e' he').2.1 hz
  have e1 : ∀ Z f, D.fX ϑ a Z f = fun y => Real.log (Cut.facF ϑ D.u D.om (D.wt (D.t a)) a (D.l a) (dgL D.α) F Z f y /
      Cut.facG D.u D.om (D.wt (D.t a)) a (dgL D.α) F Z y) := fun Z f => by
    funext y; rw [Data.fX, FD_eq_facF hD ha, GD_eq_facG hD ha]
  simp only [e1]
  exact key
end SGF.Arr
