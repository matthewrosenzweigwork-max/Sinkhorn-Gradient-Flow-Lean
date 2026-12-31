module

public import SinkhornGradientFlow.Slow.Poly
import SinkhornGradientFlow.Strict.BlockCurvature
import SinkhornGradientFlow.Independent.ExpansionEnergy
import SinkhornGradientFlow.Plans.ConditionalMeanSpec

/-! # Proposition C.11: the frozen first variation `J₀` of the two arrays, (ng:eq:old-J), l. 17672–17693 -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat ContDiff

noncomputable section

namespace SGF.SlowText

/-- the bounds for one array -/
theorem block_J {J e : ℕ} [NeZero J] {S : SiteArray J e} {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ} {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ}
    (hθ : 0 < θ₀) (h : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) (hf : IsFlat S t₁ p) :
    ∃ R > 0, ∃ C ≥ 0, ∀ t ∈ Ioo 0 t₁, ∀ (ε : Coeff) (q : PTwo (Blk J e)), ε.1 = t⁻¹ → q.meas = S.law →
      ∀ i, gradient (energyJ ε q (p t)) (S.x i) = 0 ∧ ∀ x, ‖x - S.x i‖ ≤ R →
        ‖iteratedFDeriv ℝ 3 (energyJ ε q (p t)) x‖ ≤ C * t ^ 31 ∧
        (∀ u, θ₀ / 2 * t ^ 31 * ‖u‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (energyJ ε q (p t)) x ![u, u] ∧
          iteratedFDeriv ℝ 2 (energyJ ε q (p t)) x ![u, u] ≤ C * t ^ 31 * ‖u‖ ^ 2 ∧
          |iteratedFDeriv ℝ 2 (energyJ ε q (p t)) x ![u, u] - θ₀ * t ^ 31 * ‖u‖ ^ 2| ≤ C * t ^ 31 * ‖x - S.x i‖ * ‖u‖ ^ 2) ∧
        θ₀ / 2 * t ^ 31 * ‖x - S.x i‖ ^ 2 ≤ ⟪gradient (energyJ ε q (p t)) x, x - S.x i⟫ ∧
        ‖gradient (energyJ ε q (p t)) x‖ ≤ C * t ^ 31 * ‖x - S.x i‖ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i, ‖S.x i‖ ≤ M := (Set.finite_range fun i => ‖S.x i‖).bddAbove.imp fun M hM i => hM ⟨i, rfl⟩
  obtain ⟨K, hK⟩ := hf (M + 1)
  obtain ⟨R, R0, hR⟩ := block_curvature hθ h hf
  have KC : K ≤ max 0 K + 3 * θ₀ / 2 := (le_max_right 0 K).trans (le_add_of_nonneg_right (by positivity))
  have K0 : (0 : ℝ) ≤ max 0 K := le_max_left _ _
  refine ⟨min 1 R, lt_min one_pos R0, max 0 K + 3 * θ₀ / 2, by positivity, fun t ht ε q hε hq i => ?_⟩
  have hp := h.hasGaussianMoment ht
  have ht31 : 0 < t ^ 31 := pow_pos ht.1 31
  obtain ⟨-, grad, hR⟩ := hR t ht ε q hε hq
  refine ⟨(hR i).1, fun x hx => ?_⟩
  set V := velocity ε q (p t) with hVdef
  have hV : ContDiff ℝ ∞ V := contDiffOn_univ.1 ((analyticOnNhd_velocity ε q hp).contDiffOn uniqueDiffOn_univ)
  have hV1 : Differentiable ℝ V := hV.differentiable (by simp)
  have hD : ContDiff ℝ ∞ (fderiv ℝ V) := hV.fderiv_right (by simp)
  have ball : ∀ y ∈ Metric.closedBall (S.x i) (min 1 R), ‖y‖ ≤ M + 1 := fun y hy => by
    have h1 := (mem_closedBall_iff_norm.1 hy).trans (min_le_left _ _)
    have := norm_add_le (y - S.x i) (S.x i)
    rw [sub_add_cancel] at this
    linarith [hM i]
  have hxb : x ∈ Metric.closedBall (S.x i) (min 1 R) := mem_closedBall_iff_norm.2 hx
  have hib : S.x i ∈ Metric.closedBall (S.x i) (min 1 R) := Metric.mem_closedBall_self (lt_min one_pos R0).le
  have hKt : K * t ^ 31 ≤ (max 0 K + 3 * θ₀ / 2) * t ^ 31 := mul_le_mul_of_nonneg_right KC ht31.le
  have h0 : V (S.x i) = 0 := ((h.stationary t ht ε q hε hq).1 i).1
  -- `DV` is Lipschitz and bounded
  have h2 : ‖fderiv ℝ V x - fderiv ℝ V (S.x i)‖ ≤ K * t ^ 31 * ‖x - S.x i‖ :=
    (convex_closedBall (S.x i) (min 1 R)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ => hD.differentiable (by simp) y) (fun y hy => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hK t ht ε q hε hq 2 le_rfl y (ball y hy)) hib hxb
  have h1 : ‖V x‖ ≤ K * t ^ 31 * ‖x - S.x i‖ := by
    have := (convex_closedBall (S.x i) (min 1 R)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := V) (fun y _ => hV1 y) (fun y hy => by
      rw [← norm_iteratedFDeriv_one]
      exact hK t ht ε q hε hq 1 one_le_two y (ball y hy)) hib hxb
    rwa [h0, sub_zero] at this
  have fd : fderiv ℝ (energyJ ε q (p t)) = InnerProductSpace.toDual ℝ (Blk J e) ∘ (-V) := funext fun y => by
    refine (hasFDerivAt_energyJ hp y).fderiv.trans ?_
    ext v
    simp [hVdef]
  refine ⟨?_, fun u => ⟨((hR i).2 x (hx.trans (min_le_right _ _)) u).1, ?_, ?_⟩, ?_, ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, fd, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, iteratedFDeriv_neg_apply, norm_neg]
    exact (hK t ht ε q hε hq 2 le_rfl x (ball x hxb)).trans hKt
  · refine ((hR i).2 x (hx.trans (min_le_right _ _)) u).2.trans ?_
    gcongr
    exact le_add_of_nonneg_left K0
  · rw [iteratedFDeriv_two_energyJ hp]
    have h3 : ⟪fderiv ℝ V x u, u⟫ = ⟪(fderiv ℝ V x - fderiv ℝ V (S.x i)) u, u⟫ - θ₀ * t ^ 31 * ‖u‖ ^ 2 := by
      rw [sub_apply, inner_sub_left, ((h.stationary t ht ε q hε hq).1 i).2 u, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    rw [← hVdef, h3, neg_sub, sub_sub_cancel_left, abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ K * t ^ 31 * ‖x - S.x i‖ * ‖u‖ * ‖u‖ := by gcongr; exact ContinuousLinearMap.le_of_opNorm_le _ h2 u
      _ = K * t ^ 31 * (‖x - S.x i‖ * ‖u‖ ^ 2) := by ring
      _ ≤ (max 0 K + 3 * θ₀ / 2) * t ^ 31 * (‖x - S.x i‖ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hKt (by positivity)
      _ = _ := by ring
  · set w := x - S.x i with hw
    set fl : ℝ → ℝ := fun s => ⟪-V (S.x i + s • w), w⟫ with hfl
    have dfl : ∀ s, HasDerivAt fl ⟪-(fderiv ℝ V (S.x i + s • w) w), w⟫ s := fun s => by
      have l : HasDerivAt (fun s : ℝ => S.x i + s • w) w s := by simpa using ((hasDerivAt_id s).smul_const w).const_add (S.x i)
      have h4 := ((hV1 _).hasFDerivAt.comp_hasDerivAt s l).fun_neg.inner ℝ (hasDerivAt_const s w)
      rw [inner_zero_right, zero_add] at h4
      exact h4
    obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope fl _ zero_lt_one (continuous_iff_continuousAt.2 fun s => (dfl s).continuousAt).continuousOn fun s _ => dfl s
    have e1 : fl 1 = ⟪gradient (energyJ ε q (p t)) x, w⟫ := by rw [grad, hfl]; simp only [one_smul]; rw [hw, add_sub_cancel]
    have e0 : fl 0 = 0 := by rw [hfl]; simp only [zero_smul, add_zero, h0, neg_zero, inner_zero_left]
    rw [e1, e0, sub_zero, sub_zero, div_one] at e
    rw [← e]
    have hb : ‖S.x i + s • w - S.x i‖ ≤ R := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans (hx.trans (min_le_right _ _))
    have := ((hR i).2 _ hb w).1
    rwa [iteratedFDeriv_two_energyJ hp, ← inner_neg_left] at this
  · rw [grad, norm_neg]
    exact h1.trans (mul_le_mul_of_nonneg_right hKt (norm_nonneg _))

section maps

variable {J e e' : ℕ}

/-- the two block projections -/
@[expose] def oneL : Jt J e e' →L[ℝ] Blk J e := LinearMap.toContinuousLinearMap { toFun := blockOne, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
@[expose] def twoL : Jt J e e' →L[ℝ] Blk J e' := LinearMap.toContinuousLinearMap { toFun := blockTwo, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem oneL_apply (x : Jt J e e') : oneL x = blockOne x := rfl
theorem twoL_apply (x : Jt J e e') : twoL x = blockTwo x := rfl

theorem norm_blocks_sq (x : Jt J e e') : ‖blocks x‖ ^ 2 = ‖blockOne x‖ ^ 2 + ‖blockTwo x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  rfl

theorem norm_blockOne_le (x : Jt J e e') : ‖blockOne x‖ ≤ ‖blocks x‖ :=
  pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (by rw [norm_blocks_sq]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem norm_blockTwo_le (x : Jt J e e') : ‖blockTwo x‖ ≤ ‖blocks x‖ :=
  pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (by rw [norm_blocks_sq]; exact le_add_of_nonneg_left (sq_nonneg _))

theorem norm_oneL_le : ‖(oneL : Jt J e e' →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact (norm_blockOne_le x).trans (norm_blocks_le x)

theorem norm_twoL_le : ‖(twoL : Jt J e e' →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact (norm_blockTwo_le x).trans (norm_blocks_le x)

theorem inner_joint (a : Blk J e) (b : Blk J e') (u : Jt J e e') : ⟪joint a b 0, u⟫ = ⟪a, blockOne u⟫ + ⟪b, blockTwo u⟫ := by
  rw [inner_eq, show lastCoord (joint a b (0 : ℝ)) = 0 from rfl, zero_mul, add_zero, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

/-- the gradient of a sum of functions of the two blocks -/
theorem gradient_blocks {f : Blk J e → ℝ} {g : Blk J e' → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Jt J e e') :
    HasGradientAt (fun y : Jt J e e' => f (blockOne y) + g (blockTwo y)) (joint (gradient f (blockOne x)) (gradient g (blockTwo x)) 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hf (blockOne x)).hasGradientAt.hasFDerivAt.comp x (oneL (J := J) (e := e) (e' := e')).hasFDerivAt).add
    ((hg (blockTwo x)).hasGradientAt.hasFDerivAt.comp x (twoL (J := J) (e := e) (e' := e')).hasFDerivAt)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  exact (inner_joint _ _ u).symm

theorem iteratedFDeriv_blocks {f : Blk J e → ℝ} {g : Blk J e' → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Jt J e e') (k : ℕ) :
    iteratedFDeriv ℝ k (fun y : Jt J e e' => f (blockOne y) + g (blockTwo y)) x =
      (iteratedFDeriv ℝ k f (blockOne x)).compContinuousLinearMap (fun _ => oneL) + (iteratedFDeriv ℝ k g (blockTwo x)).compContinuousLinearMap fun _ => twoL := by
  have h1 := (oneL (J := J) (e := e) (e' := e')).iteratedFDeriv_comp_right hf x (i := k) (by exact_mod_cast le_top)
  have h2 := (twoL (J := J) (e := e) (e' := e')).iteratedFDeriv_comp_right hg x (i := k) (by exact_mod_cast le_top)
  have e : (fun y : Jt J e e' => f (blockOne y) + g (blockTwo y)) = f ∘ oneL + g ∘ twoL := rfl
  rw [e, iteratedFDeriv_add_apply ((hf.comp oneL.contDiff).of_le (by exact_mod_cast le_top)).contDiffAt ((hg.comp twoL.contDiff).of_le (by exact_mod_cast le_top)).contDiffAt, h1, h2]
  rfl

end maps

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

namespace Data

theorem contDiff_J (D : Data J e e') {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) (ε : Coeff) :
    ContDiff ℝ ∞ (energyJ ε D.q₁ (D.p₁ t)) ∧ ContDiff ℝ ∞ (energyJ ε D.q₂ (D.p₂ t)) :=
  ⟨(energyJ_smooth_velocity ε D.q₁ (D.p₁ t) (D.block₁.hasGaussianMoment ht)).1, (energyJ_smooth_velocity ε D.q₂ (D.p₂ t) (D.block₂.hasGaussianMoment ht)).1⟩

theorem contDiff_J0 (D : Data J e e') {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) (ε : Coeff) : ContDiff ℝ ∞ (D.J0 ε t) :=
  ((D.contDiff_J ht ε).1.comp oneL.contDiff).add ((D.contDiff_J ht ε).2.comp twoL.contDiff)

theorem hasGradientAt_J0 (D : Data J e e') {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) (ε : Coeff) (x : Jt J e e') :
    HasGradientAt (D.J0 ε t) (joint (gradient (energyJ ε D.q₁ (D.p₁ t)) (blockOne x)) (gradient (energyJ ε D.q₂ (D.p₂ t)) (blockTwo x)) 0) x :=
  gradient_blocks ((D.contDiff_J ht ε).1.differentiable (by simp)) ((D.contDiff_J ht ε).2.differentiable (by simp)) x

theorem lastCoord_gradient_J0 (D : Data J e e') {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) (ε : Coeff) (x : Jt J e e') : lastCoord (gradient (D.J0 ε t) x) = 0 := by
  rw [(D.hasGradientAt_J0 ht ε x).gradient]
  rfl

/-- **l. 17673–17689 and 17976–17980, (ng:eq:old-J)**, and the bound for an individual label, l. 17970 -/
theorem old_J : ∃ r₀ c C t₀ : ℝ, 0 < r₀ ∧ 0 < c ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ ij,
    (∀ H, gradient (D.J0 ε t) (D.at' ij H) = 0) ∧ ∀ x : Jt J e e', ‖blocks x - D.site ij‖ ≤ r₀ →
      ContDiffAt ℝ 3 (D.J0 ε t) x ∧ ‖iteratedFDeriv ℝ 3 (D.J0 ε t) x‖ ≤ C * t ^ 31 ∧
      (∀ u, c * t ^ 31 * ‖blocks u‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (D.J0 ε t) x ![u, u] ∧
        iteratedFDeriv ℝ 2 (D.J0 ε t) x ![u, u] ≤ C * t ^ 31 * ‖blocks u‖ ^ 2 ∧
        |iteratedFDeriv ℝ 2 (D.J0 ε t) x ![u, u] - D.θ₀ * t ^ 31 * ‖blocks u‖ ^ 2| ≤
          C * t ^ 31 * ‖blocks x - D.site ij‖ * ‖blocks u‖ ^ 2) ∧
      c * t ^ 31 * ‖blocks x - D.site ij‖ ^ 2 ≤ ⟪blocks (gradient (D.J0 ε t) x), blocks x - D.site ij⟫ ∧
      ‖gradient (D.J0 ε t) x‖ ≤ C * t ^ 31 * ‖blocks x - D.site ij‖ := by
  obtain ⟨R₁, R₁0, C₁, C₁0, h₁⟩ := block_J D.theta_pos D.block₁ D.flat₁
  obtain ⟨R₂, R₂0, C₂, C₂0, h₂⟩ := block_J D.theta_pos D.block₂ D.flat₂
  have θ0 := D.theta_pos
  refine ⟨min R₁ R₂, D.θ₀ / 2, C₁ + C₂, D.t₁, lt_min R₁0 R₂0, half_pos θ0, D.time_pos, fun t ht _ ε hε ij => ?_⟩
  have g₁ := h₁ t ht ε D.q₁ hε D.source₁ ij.1
  have g₂ := h₂ t ht ε D.q₂ hε D.source₂ ij.2
  have t31 : 0 < t ^ 31 := pow_pos ht.1 31
  refine ⟨fun H => ?_, fun x hx => ?_⟩
  · rw [(D.hasGradientAt_J0 ht ε _).gradient, show blockOne (D.at' ij H) = D.S.x ij.1 from rfl, show blockTwo (D.at' ij H) = D.S'.x ij.2 from rfl, g₁.1, g₂.1]
    ext i
    rcases i with (i | i) | i <;> rfl
  set y : Jt J e e' := x - D.at' ij 0 with hy
  have yb : blocks y = blocks x - D.site ij := rfl
  rw [← yb] at hx ⊢
  have y1 : blockOne x - D.S.x ij.1 = blockOne y := rfl
  have y2 : blockTwo x - D.S'.x ij.2 = blockTwo y := rfl
  have n1 := norm_blockOne_le y
  have n2 := norm_blockTwo_le y
  have g₁ := g₁.2 (blockOne x) (by rw [y1]; exact n1.trans (hx.trans (min_le_left _ _)))
  have g₂ := g₂.2 (blockTwo x) (by rw [y2]; exact n2.trans (hx.trans (min_le_right _ _)))
  rw [y1] at g₁
  rw [y2] at g₂
  have it : ∀ k, iteratedFDeriv ℝ k (D.J0 ε t) x = (iteratedFDeriv ℝ k (energyJ ε D.q₁ (D.p₁ t)) (blockOne x)).compContinuousLinearMap (fun _ => oneL) +
      (iteratedFDeriv ℝ k (energyJ ε D.q₂ (D.p₂ t)) (blockTwo x)).compContinuousLinearMap fun _ => twoL :=
    iteratedFDeriv_blocks (D.contDiff_J ht ε).1 (D.contDiff_J ht ε).2 x
  have grad := (D.hasGradientAt_J0 ht ε x).gradient
  refine ⟨((contDiff_infty.1 (D.contDiff_J0 ht ε)) 3).contDiffAt, ?_, fun u => ?_, ?_, ?_⟩
  · rw [it 3, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans g₁.1)
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_oneL_le
    · refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans g₂.1)
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_twoL_le
  · have e2 : iteratedFDeriv ℝ 2 (D.J0 ε t) x ![u, u] = iteratedFDeriv ℝ 2 (energyJ ε D.q₁ (D.p₁ t)) (blockOne x) ![blockOne u, blockOne u] +
        iteratedFDeriv ℝ 2 (energyJ ε D.q₂ (D.p₂ t)) (blockTwo x) ![blockTwo u, blockTwo u] := by
      rw [it 2]
      have v1 : (fun i => oneL ((![u, u] : Fin 2 → Jt J e e') i)) = ![blockOne u, blockOne u] := by funext i; fin_cases i <;> rfl
      have v2 : (fun i => twoL ((![u, u] : Fin 2 → Jt J e e') i)) = ![blockTwo u, blockTwo u] := by funext i; fin_cases i <;> rfl
      rw [← v1, ← v2]
      rfl
    obtain ⟨a1, a2, a3⟩ := g₁.2.1 (blockOne u)
    obtain ⟨b1, b2, b3⟩ := g₂.2.1 (blockTwo u)
    rw [e2, norm_blocks_sq u]
    have u1 := sq_nonneg ‖blockOne u‖
    have u2 := sq_nonneg ‖blockTwo u‖
    refine ⟨by linarith, ?_, ?_⟩
    · have c1 := mul_nonneg (mul_nonneg C₁0 t31.le) u2
      have c2 := mul_nonneg (mul_nonneg C₂0 t31.le) u1
      linarith
    · have c1 : C₁ * t ^ 31 * ‖blockOne y‖ * ‖blockOne u‖ ^ 2 ≤ C₁ * t ^ 31 * ‖blocks y‖ * ‖blockOne u‖ ^ 2 := by gcongr
      have c2 : C₂ * t ^ 31 * ‖blockTwo y‖ * ‖blockTwo u‖ ^ 2 ≤ C₂ * t ^ 31 * ‖blocks y‖ * ‖blockTwo u‖ ^ 2 := by gcongr
      have c3 : 0 ≤ C₁ * t ^ 31 * ‖blocks y‖ * ‖blockTwo u‖ ^ 2 := by positivity
      have c4 : 0 ≤ C₂ * t ^ 31 * ‖blocks y‖ * ‖blockOne u‖ ^ 2 := by positivity
      rw [abs_le] at a3 b3 ⊢
      constructor <;> linarith [a3.1, a3.2, b3.1, b3.2]
  · have e3 : ⟪blocks (gradient (D.J0 ε t) x), blocks y⟫ = ⟪gradient (energyJ ε D.q₁ (D.p₁ t)) (blockOne x), blockOne y⟫ +
        ⟪gradient (energyJ ε D.q₂ (D.p₂ t)) (blockTwo x), blockTwo y⟫ := by
      rw [← inner_joint, ← grad, inner_eq, D.lastCoord_gradient_J0 ht, zero_mul, add_zero]
    rw [e3, norm_blocks_sq y]
    linarith [g₁.2.2.1, g₂.2.2.1]
  · have e4 : ‖gradient (D.J0 ε t) x‖ ≤ ‖gradient (energyJ ε D.q₁ (D.p₁ t)) (blockOne x)‖ + ‖gradient (energyJ ε D.q₂ (D.p₂ t)) (blockTwo x)‖ := by
      rw [grad]
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [norm_sq_eq, norm_blocks_sq]
      change ‖gradient (energyJ ε D.q₁ (D.p₁ t)) (blockOne x)‖ ^ 2 + ‖gradient (energyJ ε D.q₂ (D.p₂ t)) (blockTwo x)‖ ^ 2 + (0 : ℝ) ^ 2 ≤ _
      nlinarith [mul_nonneg (norm_nonneg (gradient (energyJ ε D.q₁ (D.p₁ t)) (blockOne x))) (norm_nonneg (gradient (energyJ ε D.q₂ (D.p₂ t)) (blockTwo x)))]
    refine e4.trans ?_
    have c1 : C₁ * t ^ 31 * ‖blockOne y‖ ≤ C₁ * t ^ 31 * ‖blocks y‖ := by gcongr
    have c2 : C₂ * t ^ 31 * ‖blockTwo y‖ ≤ C₂ * t ^ 31 * ‖blocks y‖ := by gcongr
    linarith [g₁.2.2.2, g₂.2.2.2]

end Data

end SGF.SlowText
