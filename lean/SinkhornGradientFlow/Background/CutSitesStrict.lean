module
public import SinkhornGradientFlow.Background.CutRowConcave
public import SinkhornGradientFlow.Background.CutPairStrict

/-! # The velocity at critical sites

Manuscript, l. 6611-6619 (N142). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- `‖v‖ ≤ ‖D‖ ‖D⁻¹ v‖` -/
theorem Data.OK.norm_le_symm (hD : D.OK) (hd : 0 < d) (ε : Coeff) :
    0 < ⨆ i, √(ε.1 * D.α i) ∧ ∀ v : E d, ‖v‖ ≤ (⨆ i, √(ε.1 * D.α i)) * ‖(hD.DzE ε).symm v‖ := by
  have h1 (i : Fin d) : 0 < √(ε.1 * D.α i) := Real.sqrt_pos.2 (mul_pos ε.2 (hD.α_mem i).1)
  have h2 (i : Fin d) : √(ε.1 * D.α i) ≤ ⨆ i, √(ε.1 * D.α i) := le_ciSup (Set.finite_range fun i => √(ε.1 * D.α i)).bddAbove i
  have h3 := (h1 ⟨0, hd⟩).trans_le (h2 _)
  refine ⟨h3, fun v => ?_⟩
  conv_lhs => rw [← (hD.DzE ε).apply_symm_apply v]
  exact norm_dg_le h3.le (fun i => by rw [abs_of_pos (h1 i)]; exact h2 i) _

/-- **l. 6611–6619**: the velocity and its derivative at the sites, and the positive masses -/
theorem critical_sites_strict (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) (ε : Coeff) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → (∀ j ∈ D.ret a, gradient (D.fX ϑ a X e) (D.pos a X j) = 0) → ∀ s p : PTwo (E d),
      IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p → ∀ j ∈ D.ret a, 0 < s.meas {D.Dz ε (D.pos a X j)} ∧
        velocity ε s p (D.Dz ε (D.pos a X j)) = 0 ∧ ∀ v, ⟪fderiv ℝ (velocity ε s p) (D.Dz ε (D.pos a X j)) v, v⟫ =
            ε.1 * iteratedFDeriv ℝ 2 (D.fX ϑ a X e) (D.pos a X j) ![dg (fun i => (√(ε.1 * D.α i))⁻¹) v, dg (fun i => (√(ε.1 * D.α i))⁻¹) v] ∧
          ⟪fderiv ℝ (velocity ε s p) (D.Dz ε (D.pos a X j)) v, v⟫ ≤ -(c₁ * ε.1 * D.l a * a⁻¹ ^ 2 * ((⨆ i, √(ε.1 * D.α i)) ^ 2)⁻¹) * ‖v‖ ^ 2 := by
  have hD := hF.ok
  obtain ⟨c₁, hc₁, h⟩ := log_ratio_concave hF hR
  obtain ⟨hS, hnorm⟩ := hD.norm_le_symm hF.dim ε
  refine ⟨c₁, hc₁, ?_⟩
  filter_upwards [pair_ready hF ε, h 1 one_pos] with a ⟨ha, hne, h1⟩ h2 X hX e he hcrit s p hp j hj
  obtain ⟨k1, -, ⟨b, hb, k3⟩, -, -, k6⟩ := h1 X hX e he
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  have hw := hD.weight_pos ha X
  have hL := k6 inferInstance
  rw [hD.sig_eq] at hp
  have hp' : Cut.IsPair ε _ _ s p := hp
  obtain ⟨-, q1, q2⟩ := hp'.velocity_deriv hw hb k3 k1 (D.pos a X j)
  rw [← hL] at q1 q2
  have hz : ‖D.pos a X j - D.pos0 a j‖ ≤ 2 * D.r a := by
    rw [Data.pos, add_sub_cancel_left]
    linarith [hX.1 j, D.r_pos a]
  refine ⟨hp'.mass_pos (z := fun j : D.ret a => D.pos a X j) hw hb k3 k1 ⟨j, hj⟩, q1 (hcrit j hj), fun v => ⟨q2 v, (q2 v).trans_le ?_⟩⟩
  have hl := D.l_pos a
  have h3 := (((h2 X hX e he j hj).2.1 _ hz) ((hD.DzE ε).symm v)).2
  have h4 : ((⨆ i, √(ε.1 * D.α i)) ^ 2)⁻¹ * ‖v‖ ^ 2 ≤ ‖(hD.DzE ε).symm v‖ ^ 2 := by
    rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm v) 2
  have hε : 0 < ε.1 := ε.2
  calc _ ≤ ε.1 * (-(c₁ * D.l a * a⁻¹ ^ 2) * ‖(hD.DzE ε).symm v‖ ^ 2) := mul_le_mul_of_nonneg_left h3 hε.le
    _ = -(c₁ * ε.1 * D.l a * a⁻¹ ^ 2 * ‖(hD.DzE ε).symm v‖ ^ 2) := by ring
    _ ≤ -(c₁ * ε.1 * D.l a * a⁻¹ ^ 2 * (((⨆ i, √(ε.1 * D.α i)) ^ 2)⁻¹ * ‖v‖ ^ 2)) := by gcongr
    _ = _ := by ring

end SGF.Arr
