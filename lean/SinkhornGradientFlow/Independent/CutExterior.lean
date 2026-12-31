module
public import SinkhornGradientFlow.Background.CutRowPair
import SinkhornGradientFlow.Background.CutCount
import SinkhornGradientFlow.Background.CutOmit

/-! # The exterior region of the truncated integrals

Manuscript, l. 6515-6532 (row N141): the lower bound of `ρ_R(Aw)` at every `w`, from one retained site near the projection of `Aw` on a slightly smaller
box, and the three inequalities which compare it with the other Gaussian. The constants do not depend on `B₀`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Nat
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- **l. 6515–6521**: the lower bound of `ρ_R(Aw)` at every `w` -/
theorem truncated_lower_bound (hF : Full D ϑ χ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ B₀ : ℝ, 0 < B₀ → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, (D.withB B₀).IsMotion a X →
    ∀ w : E d, c * a ^ d * Real.exp (-(1 / 2) * ∑ j, (max (D.α j * |w j| - (D.withB B₀).R a) 0 + C * a) ^ 2) ≤ (D.withB B₀).ρR a X (D.Az w) := by
  have hD := hF.ok
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW⟩ := hD.exists_node
  obtain ⟨cu, -, hcu, hu, -⟩ := hD.exists_u_bound
  obtain ⟨C₁, hC₁, hsite⟩ := Cut.exists_site_near (𝓛 := D.𝓛) hD.om_nonneg hD.cubature.sum_one W
  have : Nonempty (Fin N) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hD.cubature.sum_one
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min D.om
  have hcov := hD.covolume_pos
  have h0 := hD.cubature.pos k₀
  refine ⟨ZLattice.covolume D.𝓛 * D.om k₀ * cu * (2 * Real.pi) ^ (-(d : ℝ) / 2), 2 * C₁ + 1, by positivity, by positivity, fun B₀ hB => ?_⟩
  have hD' := hD.withB hB
  filter_upwards [hW, eventually_small (show 0 < min 1 (B₀ / C₁) from lt_min one_pos (div_pos hB hC₁))] with a ⟨ha, _, hr, hw, _⟩ ⟨_, hsm⟩ X hX w
  set R := (D.withB B₀).R a with hRdef
  have hR : C₁ * a ≤ R := by
    have h1 : a * C₁ ≤ B₀ := (le_div_iff₀ hC₁).1 (hsm.trans (min_le_right _ _))
    have h2 : a * a ≤ a := mul_le_of_le_one_left ha.le (hsm.trans (min_le_left _ _))
    rw [hRdef, Data.R]
    change C₁ * a ≤ B₀ / a
    rw [le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left h2 hC₁.le]
  have hS : 0 ≤ R - C₁ * a := by linarith
  -- the projection of `A w` on the smaller box
  set p : E d := WithLp.toLp 2 fun i => max (-(R - C₁ * a)) (min (D.α i * w i) (R - C₁ * a)) with hp
  obtain ⟨j, -, hj⟩ := hsite (D.wt (D.t a)) a hw ha p
  have hpi (i) : p i = max (-(R - C₁ * a)) (min (D.α i * w i) (R - C₁ * a)) := rfl
  have hji (i) : |D.pos0 a j i - p i| ≤ C₁ * a := by
    have h1 := (PiLp.norm_apply_le (Cut.pos D.𝓛 (D.wt (D.t a)) a j - p) i).trans hj
    simpa [Data.pos0_eq] using h1
  have hpR (i) : |p i| ≤ R - C₁ * a := by
    rw [hpi, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hret : j ∈ (D.withB B₀).ret a := fun i => by
    change |D.pos0 a j i| ≤ R
    have h1 := abs_add_le (D.pos0 a j i - p i) (p i)
    rw [sub_add_cancel] at h1
    linarith [hji i, hpR i]
  have hdist (i) : |D.pos a X j i - D.α i * w i| ≤ max (D.α i * |w i| - R) 0 + (2 * C₁ + 1) * a := by
    have h1 : |p i - D.α i * w i| ≤ max (D.α i * |w i| - R) 0 + C₁ * a := by
      have hα := (hD.α_mem i).1
      have h2 : D.α i * |w i| = |D.α i * w i| := by rw [abs_mul, abs_of_pos hα]
      rw [hpi, h2]
      set x := D.α i * w i
      have h3 := le_max_left (|x| - R) 0
      have h4 := le_max_right (|x| - R) 0
      have h5 := le_abs_self x
      have h6 := neg_abs_le x
      have hCa : 0 ≤ C₁ * a := (mul_pos hC₁ ha).le
      rw [abs_le]
      rcases le_total x (R - C₁ * a) with h7 | h7
      · rw [min_eq_left h7]
        rcases le_total (-(R - C₁ * a)) x with h8 | h8
        · rw [max_eq_right h8]; constructor <;> linarith
        · rw [max_eq_left h8]
          have : |x| = -x := abs_of_nonpos (by linarith)
          constructor <;> linarith
      · rw [min_eq_right h7, max_eq_right (by linarith : -(R - C₁ * a) ≤ R - C₁ * a)]
        have : |x| = x := abs_of_nonneg (by linarith)
        constructor <;> linarith
    have hXi : |X j i| ≤ a := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (X j) i).trans ((hX.1 j).trans hr)
    have e1 : D.pos a X j i - D.α i * w i = (D.pos0 a j i - p i) + X j i + (p i - D.α i * w i) := by
      have : D.pos a X j i = D.pos0 a j i + X j i := rfl
      rw [this]; ring
    rw [e1]
    have h2 := abs_add_le ((D.pos0 a j i - p i) + X j i) (p i - D.α i * w i)
    have h3 := abs_add_le (D.pos0 a j i - p i) (X j i)
    linarith [hji i]
  have hnorm : ‖D.Az w - D.pos a X j‖ ^ 2 ≤ ∑ i, (max (D.α i * |w i| - R) 0 + (2 * C₁ + 1) * a) ^ 2 := by
    rw [norm_sub_rev, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have : (D.pos a X j - D.Az w) i = D.pos a X j i - D.α i * w i := rfl
    rw [this, Real.norm_eq_abs]
    exact hdist i
  have hsum : (D.withB B₀).ρR a X (D.Az w) = ∑ i ∈ (hD'.finite_ret ha).toFinset, D.mass a i * (D.u (D.pos a X i) * g (D.Az w - D.pos a X i)) :=
    hD'.SR_eq_sum ha X _
  have hle : D.mass a j * (D.u (D.pos a X j) * g (D.Az w - D.pos a X j)) ≤ (D.withB B₀).ρR a X (D.Az w) := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun i => D.mass a i * (D.u (D.pos a X i) * g (D.Az w - D.pos a X i)))
      (fun i _ => mul_nonneg (hD.mass_pos ha i).le (mul_nonneg (hD.factor_pos _).le (g_pos _).le)) ((hD'.finite_ret ha).mem_toFinset.2 hret)
  refine le_trans ?_ hle
  have hg : (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2) * ∑ i, (max (D.α i * |w i| - R) 0 + (2 * C₁ + 1) * a) ^ 2) ≤ g (D.Az w - D.pos a X j) := by
    unfold g
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    linarith
  have hm : a ^ d * ZLattice.covolume D.𝓛 * D.om k₀ ≤ D.mass a j := by
    rw [Data.mass]; exact mul_le_mul_of_nonneg_left (hk₀ j.1) (by positivity)
  calc _ = a ^ d * ZLattice.covolume D.𝓛 * D.om k₀ * (cu * ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
        Real.exp (-(1 / 2) * ∑ i, (max (D.α i * |w i| - R) 0 + (2 * C₁ + 1) * a) ^ 2))) := by ring
    _ ≤ _ := mul_le_mul hm (mul_le_mul (hu _) hg (by positivity) (hD.factor_pos _).le)
      (mul_nonneg hcu.le (by positivity)) (hD.mass_pos ha j).le

/-- **l. 6522–6532**: the three inequalities; `C` in the second one is any constant, in the text the one of the lower bound -/
theorem exterior_inequalities (hF : Full D ϑ χ) {α' : ℝ} (hα : ∀ i, D.α i < α') (hα0 : 0 < α') (hα1 : α' < 1) :
    (∀ a : ℝ, 0 < a → ∀ z ∈ D.box a, ∀ (w : E d) (j : Fin d), max (D.α j * |w j| - D.R a) 0 ≤ (⨆ i, D.α i) * |w j - D.α j * z j| + 2 * D.r a) ∧
      (∀ C : ℝ, 0 < C → ∃ C' : ℝ, ∀ B₀ : ℝ, 0 < B₀ → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ z ∈ (D.withB B₀).box a, ∀ w : E d,
        ∑ j, (max (D.α j * |w j| - (D.withB B₀).R a) 0 + C * a) ^ 2 ≤ α' ^ 2 * ‖w - D.Az z‖ ^ 2 + C') ∧
      ∃ C : ℝ, ∀ B₀ : ℝ, 0 < B₀ → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, (D.withB B₀).IsMotion a X → ∀ z ∈ (D.withB B₀).box a, ∀ w : E d, ∀ i ≤ 2,
        ‖iteratedFDeriv ℝ i (fun z => g (w - D.Az z)) z‖ / (D.withB B₀).ρR a X (D.Az w) ≤
          C * a⁻¹ ^ d * (1 + ‖w - D.Az z‖ ^ 2) * Real.exp (-((1 - α' ^ 2) * ‖w - D.Az z‖ ^ 2 / 2)) := by
  have hD := hF.ok
  have : Nonempty (Fin d) := ⟨⟨0, hF.dim⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := D.α)
  set β := ⨆ i, D.α i with hβdef
  have hβ0 : 0 < β := hi₀ ▸ (hD.α_mem i₀).1
  have hβα : β < α' := hi₀ ▸ hα i₀
  have hle (i) : D.α i ≤ β := le_ciSup (Finite.bddAbove_range D.α) i
  have first : ∀ (B₀ : ℝ), 0 < B₀ → ∀ a : ℝ, 0 < a → ∀ z ∈ (D.withB B₀).box a, ∀ (w : E d) (j : Fin d),
      max (D.α j * |w j| - (D.withB B₀).R a) 0 ≤ β * |w j - D.α j * z j| + 2 * D.r a := by
    intro B₀ hB a ha z hz w j
    have hr := D.r_pos a
    have hR : 0 ≤ (D.withB B₀).R a := (div_pos hB ha).le
    set R := (D.withB B₀).R a
    have hα := (hD.α_mem j).1
    have hα2 := (hD.α_mem j).2
    have hzj : |z j| ≤ R + 2 * D.r a := hz j
    refine max_le ?_ (by have := abs_nonneg (w j - D.α j * z j); have := mul_nonneg hβ0.le this; linarith)
    have h1 : |w j| ≤ |w j - D.α j * z j| + D.α j * |z j| := by
      have h2 := abs_add_le (w j - D.α j * z j) (D.α j * z j)
      rwa [sub_add_cancel, abs_mul, abs_of_pos hα] at h2
    have h3 : D.α j * |w j| ≤ D.α j * |w j - D.α j * z j| + D.α j ^ 2 * |z j| := by
      calc _ ≤ D.α j * (|w j - D.α j * z j| + D.α j * |z j|) := mul_le_mul_of_nonneg_left h1 hα.le
        _ = _ := by ring
    have h4 : D.α j ^ 2 * |z j| ≤ 1 * R + D.α j ^ 2 * (2 * D.r a) := by
      calc _ ≤ D.α j ^ 2 * (R + 2 * D.r a) := mul_le_mul_of_nonneg_left hzj (sq_nonneg _)
        _ = D.α j ^ 2 * R + D.α j ^ 2 * (2 * D.r a) := by ring
        _ ≤ _ := by gcongr; exact pow_le_one₀ hα.le hα2.le
    have h5 : D.α j ^ 2 * (2 * D.r a) ≤ 2 * D.r a := mul_le_of_le_one_left (by positivity) (pow_le_one₀ hα.le hα2.le)
    have h6 : D.α j * |w j - D.α j * z j| ≤ β * |w j - D.α j * z j| := mul_le_mul_of_nonneg_right (hle j) (abs_nonneg _)
    linarith
  have second : ∀ C : ℝ, 0 < C → ∃ C' : ℝ, ∀ B₀ : ℝ, 0 < B₀ → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ z ∈ (D.withB B₀).box a, ∀ w : E d,
      ∑ j, (max (D.α j * |w j| - (D.withB B₀).R a) 0 + C * a) ^ 2 ≤ α' ^ 2 * ‖w - D.Az z‖ ^ 2 + C' := by
    intro C hC
    have hgap : 0 < α' ^ 2 - β ^ 2 := by nlinarith
    refine ⟨d * ((C + 2) ^ 2 * α' ^ 2 / (α' ^ 2 - β ^ 2)), fun B₀ hB => ?_⟩
    have hD' := hD.withB hB
    filter_upwards [hD.r_le_id, eventually_small one_pos] with a hr ⟨ha, ha1⟩ z hz w
    have h1 (j) : (max (D.α j * |w j| - (D.withB B₀).R a) 0 + C * a) ^ 2 ≤
        α' ^ 2 * |w j - D.α j * z j| ^ 2 + (C + 2) ^ 2 * α' ^ 2 / (α' ^ 2 - β ^ 2) := by
      set h := |w j - D.α j * z j| with hh
      set K := C + 2 with hK
      have h2 := first B₀ hB a ha z hz w j
      rw [← hh] at h2
      have h3 : max (D.α j * |w j| - (D.withB B₀).R a) 0 + C * a ≤ β * h + K := by
        have : C * a ≤ C := mul_le_of_le_one_right hC.le ha1
        linarith [hr.trans ha1]
      have h4 : 0 ≤ max (D.α j * |w j| - (D.withB B₀).R a) 0 + C * a := add_nonneg (le_max_right _ _) (mul_pos hC ha).le
      refine (pow_le_pow_left₀ h4 h3 2).trans ?_
      rw [← sub_nonneg]
      have e : α' ^ 2 * h ^ 2 + K ^ 2 * α' ^ 2 / (α' ^ 2 - β ^ 2) - (β * h + K) ^ 2 = ((α' ^ 2 - β ^ 2) * h - β * K) ^ 2 / (α' ^ 2 - β ^ 2) := by
        field_simp
        ring
      rw [e]; positivity
    refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, EuclideanSpace.norm_sq_eq]
    congr 1
  refine ⟨fun a ha z hz w j => first D.B₀ hD.B₀_pos a ha z hz w j, second, ?_⟩
  obtain ⟨c, C₁, hc, hC₁, hlow⟩ := truncated_lower_bound hF
  obtain ⟨C', h2⟩ := second C₁ hC₁
  set κ : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨16 * κ / c * Real.exp (C' / 2), fun B₀ hB => ?_⟩
  filter_upwards [hlow B₀ hB, h2 B₀ hB, self_mem_nhdsWithin] with a h3 h4 (ha : 0 < a) X hX z hz w i hi
  set h := w - D.Az z with hh
  have h5 := h3 X hX w
  have h6 := h4 z hz w
  have hnum : ‖iteratedFDeriv ℝ i (fun z => g (w - D.Az z)) z‖ ≤ 16 * κ * (1 + ‖h‖ ^ 2) * Real.exp (-‖h‖ ^ 2 / 2) := by
    have hA : ‖-dgL D.α‖ ≤ 1 := by
      rw [norm_neg]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
        norm_dg_le zero_le_one (fun i => by rw [abs_of_pos (hD.α_mem i).1]; exact (hD.α_mem i).2.le) x
    have hg : ContDiff ℝ ∞ (g : E d → ℝ) := by unfold g; exact contDiff_const.mul ((contDiff_norm_sq ℝ).neg.div_const 2).exp
    have hf : ContDiff ℝ ∞ fun y => g (w + y) := hg.comp (contDiff_const.add contDiff_id)
    have e : (fun z => g (w - D.Az z)) = (fun y => g (w + y)) ∘ (-dgL D.α) := by
      funext z; simp [Data.Az, sub_eq_add_neg]
    rw [e, (-dgL D.α).iteratedFDeriv_comp_right hf z (i := i) (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
    have e2 : w + (-dgL D.α) z = h := by rw [hh, sub_eq_add_neg]; rfl
    rw [e2]
    refine ((iteratedFDeriv ℝ i g h).norm_compContinuousLinearMap_le fun _ => -dgL D.α).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA)).trans ((Cut.norm_iteratedFDeriv_g_le i h).trans ?_)
    have hgauss : gauss h = Real.exp (-‖h‖ ^ 2 / 2) := by
      have h1 := g_eq_gauss h
      rw [g] at h1
      exact (mul_left_cancel₀ hκ0.ne' h1).symm
    rw [hgauss]
    have h1 : (2 : ℝ) ^ i * i ! ≤ 8 := by
      have h2 : (2 : ℝ) ^ i ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two hi
      have h3 : (i ! : ℝ) ≤ 2 := by exact_mod_cast Nat.factorial_le hi
      calc _ ≤ (2 : ℝ) ^ 2 * 2 := mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = 8 := by norm_num
    have h2 : (1 + ‖h‖) ^ i ≤ 2 * (1 + ‖h‖ ^ 2) := by
      refine (pow_le_pow_right₀ (by linarith [norm_nonneg h]) hi).trans ?_
      nlinarith [sq_nonneg (‖h‖ - 1)]
    calc 2 ^ i * (i ! : ℝ) * κ * ((1 + ‖h‖) ^ i * Real.exp (-‖h‖ ^ 2 / 2))
        ≤ 8 * κ * (2 * (1 + ‖h‖ ^ 2) * Real.exp (-‖h‖ ^ 2 / 2)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hκ0.le) (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = _ := by ring
  have hden : c * a ^ d * Real.exp (-(α' ^ 2 * ‖h‖ ^ 2 + C') / 2) ≤ (D.withB B₀).ρR a X (D.Az w) := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) h5
    linarith
  have hpos : 0 < c * a ^ d * Real.exp (-(α' ^ 2 * ‖h‖ ^ 2 + C') / 2) := by positivity
  rw [div_le_iff₀ (hpos.trans_le hden)]
  refine hnum.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hden (by positivity)))
  have e : Real.exp (-‖h‖ ^ 2 / 2) = Real.exp (C' / 2) * Real.exp (-((1 - α' ^ 2) * ‖h‖ ^ 2 / 2)) * Real.exp (-(α' ^ 2 * ‖h‖ ^ 2 + C') / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : a⁻¹ ^ d * a ^ d = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
  have hc' := hc.ne'
  rw [e]
  field_simp
  rw [one_div, e2]
end SGF.Arr
