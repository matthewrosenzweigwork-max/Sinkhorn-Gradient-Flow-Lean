module

public import SinkhornGradientFlow.Slow.SiteRank
public import SinkhornGradientFlow.Independent.PairMoments
import SinkhornGradientFlow.Independent.CodeRank

/-! # Proposition C.11: moments of the curve `Y_ρ` and the lower bound for its Gram matrix (l. 17656–17665) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

variable {J e e' : ℕ} [NeZero J]

namespace Data

variable (D : Data J e e')

/-- integrals over the labels of a function of the pair times a power of `Y_ρ` -/
theorem integral_label_pow (ρ : ℝ) (c : Fin D.S.n × Fin D.S'.n → ℝ) (k : ℕ) :
    Integrable (fun w => c w.1 * D.Y ρ w ^ k) (labelMeasure D.B D.S D.S') ∧
      ∫ w, c w.1 * D.Y ρ w ^ k ∂labelMeasure D.B D.S D.S' = ∑ ij, D.wt ij * (c ij * CodePair.phi D.B ρ (nodeF D.h D.S D.S' ij) k) := by
  have m : Measurable fun w : D.Lb => c w.1 * D.Y ρ w ^ k := by
    refine measurable_from_prod_countable_right fun p => ?_
    unfold Y mixY
    fun_prop
  have h := CodePair.integral_label D.pair m fun p => (CodePair.integrable_phi D.B (ρ * nodeF D.h D.S D.S' p) √(1 - ρ ^ 2) k).const_mul (c p)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _
    (integral_const_mul (c (i, j)) fun g => (ρ * nodeF D.h D.S D.S' (i, j) + √(1 - ρ ^ 2) * g) ^ k)

theorem continuous_phi (B F : ℝ) (n : ℕ) : Continuous fun ρ => CodePair.phi B ρ F n := by
  simp only [CodePair.phi_expand]
  fun_prop

theorem dLast_at' (γ : Ix J e e') (ij H) : dLast γ (D.at' ij H) = hPart γ * D.siteVal (zPart γ) ij * H ^ (hPart γ - 1) := rfl

/-- the square of a combination of columns, as a double sum -/
theorem sq_columns (I : Finset (Ix J e e')) (b : Ix J e e' → ℝ) (ij H) : (∑ γ ∈ I, b γ * dLast γ (D.at' ij H)) ^ 2 =
    ∑ γ ∈ I, ∑ γ' ∈ I, b γ * b γ' * (hPart γ * D.siteVal (zPart γ) ij * (hPart γ' * D.siteVal (zPart γ') ij) * H ^ (hPart γ - 1 + (hPart γ' - 1))) := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
  rw [dLast_at', dLast_at', pow_add]
  ring

/-- the quadratic form of the Gram matrix along the curve -/
def gramForm (I : Finset (Ix J e e')) (ρ : ℝ) (b : Ix J e e' → ℝ) : ℝ :=
  ∑ γ ∈ I, ∑ γ' ∈ I, b γ * b γ' * ∑ ij, D.wt ij * (hPart γ * D.siteVal (zPart γ) ij * (hPart γ' * D.siteVal (zPart γ') ij) *
    CodePair.phi D.B ρ (nodeF D.h D.S D.S' ij) (hPart γ - 1 + (hPart γ' - 1)))

theorem integral_sq_columns (I : Finset (Ix J e e')) (ρ : ℝ) (b : Ix J e e' → ℝ) :
    Integrable (fun w => (∑ γ ∈ I, b γ * dLast γ (D.at' w.1 (D.Y ρ w))) ^ 2) (labelMeasure D.B D.S D.S') ∧
      ∫ w, (∑ γ ∈ I, b γ * dLast γ (D.at' w.1 (D.Y ρ w))) ^ 2 ∂labelMeasure D.B D.S D.S' = D.gramForm I ρ b := by
  have h : ∀ γ γ', _ := fun γ γ' : Ix J e e' => D.integral_label_pow ρ (fun ij => hPart γ * D.siteVal (zPart γ) ij * (hPart γ' * D.siteVal (zPart γ') ij)) (hPart γ - 1 + (hPart γ' - 1))
  simp only [sq_columns]
  refine ⟨integrable_finsetSum _ fun γ _ => integrable_finsetSum _ fun γ' _ => (h γ γ').1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun γ _ => integrable_finsetSum _ fun γ' _ => (h γ γ').1.const_mul _, gramForm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [integral_finsetSum _ fun γ' _ => (h γ γ').1.const_mul _]
  refine Finset.sum_congr rfl fun γ' _ => ?_
  rw [integral_const_mul, (h γ γ').2]

variable {D}

/-- selected monomials are independent at the sites, for families -/
theorem Selection.indep_family (s : D.Selection) {A : Type*} (I : Finset A) (g : A → Bx J e e' →₀ ℕ) (inj : Set.InjOn g I) (hg : ∀ γ ∈ I, g γ ∈ s.sel)
    (c : A → ℝ) (h : ∀ ij, ∑ γ ∈ I, c γ * D.siteVal (g γ) ij = 0) : ∀ γ ∈ I, c γ = 0 := by
  intro γ₀ hγ₀
  have h1 := s.indep.comp (fun γ : I => (⟨g γ, hg γ γ.2⟩ : s.sel)) fun x y hxy => Subtype.ext (inj x.2 y.2 (congrArg (fun z : s.sel => z.1) hxy))
  refine Fintype.linearIndependent_iff.1 h1 (fun γ => c γ) (funext fun ij => ?_) ⟨γ₀, hγ₀⟩
  rw [Finset.sum_apply, Pi.zero_apply, ← h ij, ← Finset.sum_coe_sort I]
  rfl

/-- **Lemma C.8 in the selected basis**: the columns with positive power of `H` are independent -/
theorem Selection.columns_zero (s : D.Selection) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (b : Ix J e e' → ℝ)
    (h : ∀ᵐ w ∂labelMeasure D.B D.S D.S', ∑ γ ∈ s.idxR, b γ * dLast γ (D.at' w.1 (D.Y ρ w)) = 0) : ∀ γ ∈ s.idxR, b γ = 0 := by
  classical
  have spec : ∀ γ ∈ s.idxR, zPart γ ∈ s.sel ∧ 1 ≤ hPart γ ∧ Finsupp.degree (zPart γ) + hPart γ ≤ 48 := fun γ hγ => by
    have h1 := s.mem_idxR.1 hγ
    exact ⟨h1.2.1, h1.2.2, degree_eq γ ▸ (mem_orders.1 h1.1).2⟩
  set P : Fin 48 → Fin D.S.n × Fin D.S'.n → ℝ := fun l => ∑ γ ∈ s.idxR with hPart γ = l + 1, b γ • D.siteVal (zPart γ) with hP
  have hPa : ∀ l ij, P l ij = ∑ γ ∈ s.idxR with hPart γ = l + 1, b γ * D.siteVal (zPart γ) ij := fun l ij => by
    simp only [hP, Finset.sum_apply]
    rfl
  have mem : ∀ l : Fin 48, P l ∈ siteSpace D.S D.S' (48 - (l + 1)) := fun l => by
    refine Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ ?_
    rw [Finset.mem_filter] at hγ
    refine Submodule.mem_map.2 ⟨MvPolynomial.monomial (zPart γ) 1, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 ?_, funext fun ij => ?_⟩
    · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      have h1 := (spec γ hγ.1).2.2
      rw [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype (zPart γ) (fun _ k => k) fun _ => rfl] at h1
      change (zPart γ).sum (fun _ k => k) ≤ _
      omega
    · exact Mom.eval_monomial_one (D.site ij) (zPart γ)
  have zero : ∀ᵐ w ∂labelMeasure D.B D.S D.S', ∑ l : Fin 48, ((l : ℝ) + 1) * mixY D.h D.S D.S' ρ w ^ (l : ℕ) * P l w.1 = 0 := by
    filter_upwards [h] with w hw
    rw [← hw, ← Finset.sum_fiberwise_of_maps_to (g := hPart) (t := Finset.univ.image fun l : Fin 48 => (l : ℕ) + 1) fun γ hγ => ?_]
    · rw [Finset.sum_image fun x _ y _ hxy => Fin.ext (Nat.succ_injective hxy)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hPa, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [dLast_at', (Finset.mem_filter.1 hγ).2, Nat.succ_sub_one, Nat.cast_succ, Y]
      ring
    · have h1 := spec γ hγ
      exact Finset.mem_image.2 ⟨⟨hPart γ - 1, by omega⟩, Finset.mem_univ _, by change hPart γ - 1 + 1 = _; omega⟩
  have P0 := CodeRank.rank D.pair hρ P mem zero
  intro γ₀ hγ₀
  have h0 := spec γ₀ hγ₀
  have hl : hPart γ₀ - 1 < 48 := by omega
  refine s.indep_family (s.idxR.filter fun γ => hPart γ = (⟨hPart γ₀ - 1, hl⟩ : Fin 48) + 1) zPart (fun γ hγ γ' hγ' e => ?_)
    (fun γ hγ => (spec γ (Finset.mem_filter.1 hγ).1).1) b (fun ij => ?_) γ₀ (Finset.mem_filter.2 ⟨hγ₀, by change _ = hPart γ₀ - 1 + 1; omega⟩)
  · rw [Finset.mem_coe, Finset.mem_filter] at hγ hγ'
    exact ix_ext e (hγ.2.trans hγ'.2.symm)
  · have := congrFun (congrFun P0 ⟨hPart γ₀ - 1, hl⟩) ij
    rw [hPa] at this
    exact this

/-- **l. 17656–17665**: `c_*` exists -/
theorem gram_lower (s : D.Selection) : ∃ cs, IsGramBound s cs := by
  classical
  set q : ℝ → (s.idxR → ℝ) → ℝ := fun ρ b => ∑ γ : s.idxR, ∑ γ' : s.idxR, b γ * b γ' * ∑ ij, D.wt ij *
    (hPart (γ : Ix J e e') * D.siteVal (zPart (γ : Ix J e e')) ij * (hPart (γ' : Ix J e e') * D.siteVal (zPart (γ' : Ix J e e')) ij) *
      CodePair.phi D.B ρ (nodeF D.h D.S D.S' ij) (hPart (γ : Ix J e e') - 1 + (hPart (γ' : Ix J e e') - 1))) with hq
  have hqe : ∀ ρ (b : Ix J e e' → ℝ), q ρ (fun γ => b γ) = D.gramForm s.idxR ρ b := fun ρ b => by
    rw [gramForm, ← Finset.sum_coe_sort s.idxR]
    exact Finset.sum_congr rfl fun γ _ => by rw [← Finset.sum_coe_sort s.idxR]
  have hqc : Continuous (Function.uncurry q) := by
    unfold Function.uncurry
    have := fun F n => (continuous_phi D.B F n).comp (continuous_fst (X := ℝ) (Y := s.idxR → ℝ))
    simp only [Function.comp_def] at this
    fun_prop
  have hqh : ∀ p r b, q p (r • b) = r ^ 2 * q p b := fun _ r b => by
    simp only [hq, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ' _ => by ring
  have hqp : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ b, b ≠ 0 → 0 < q ρ b := fun ρ hρ b hb => by
    have e1 : q ρ b = D.gramForm s.idxR ρ (ext0 s.idxR b) := by
      rw [← hqe]
      exact congrArg _ (funext fun γ => (ext0_coe _ _ _).symm)
    have h1 := D.integral_sq_columns s.idxR ρ (ext0 s.idxR b)
    rw [e1, ← h1.2]
    refine lt_of_le_of_ne (integral_nonneg fun w => sq_nonneg _) fun hz => hb (funext fun γ => ?_)
    have ae := (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg _) h1.1).1 hz.symm
    rw [← ext0_coe s.idxR b γ]
    refine s.columns_zero hρ _ ?_ γ γ.2
    filter_upwards [ae] with w hw
    exact pow_eq_zero_iff two_ne_zero |>.1 hw
  obtain ⟨c, c0, hc⟩ := exists_form_lower CompactIccSpace.isCompact_Icc hqc hqh hqp
  refine ⟨c / 2, half_pos c0, fun ρ hρ b => ?_⟩
  rw [(D.integral_sq_columns s.idxR ρ b).2, ← hqe, mul_div_cancel₀ c two_ne_zero, ← Finset.sum_coe_sort s.idxR]
  exact hc ρ hρ _

end Data

end SGF.SlowText
