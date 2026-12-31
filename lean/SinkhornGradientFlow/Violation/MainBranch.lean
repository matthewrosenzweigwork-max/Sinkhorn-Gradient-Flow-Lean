module
public import SinkhornGradientFlow.Violation.BranchPoint
public import SinkhornGradientFlow.Violation.Packet

/-! # The increasing branch

Manuscript, Appendix B, lines 14082–14157: (sc:mainbranch), the inverse interval on the branch, and (sc:errors). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- the mass of a set counted by ranks -/
theorem real_eq_ranks (q : PTwo ℝ) {A : Set ℝ} (hA : MeasurableSet A) : q.meas.real A = volume.real {t ∈ Ioo 0 1 | q.meas.quantile t ∈ A} := by
  rw [Measure.real, Measure.real, ← (Measure.measurePreserving_quantile q.meas).measure_preimage hA.nullMeasurableSet, Measure.restrict_apply' measurableSet_Ioo]
  congr 2
  ext t; simp only [mem_inter_iff, mem_preimage, mem_setOf_eq]; tauto

namespace RankData

/-- the conclusions of l. 14092–14156 for one step: `x` is the position `x_*`, `J' = [a', b']` the inverse interval of `[a, b]` on the branch, `m = μ(u)`,
`L = L(u)` -/
structure Branch (S : RankData) (α c C R₀ : ℝ) (q ν : PTwo ℝ) (h u u' v' a b x a' b' : ℝ) : Prop where
  /-- l. 14092: `x_* ∈ X(E)` with a large variance -/
  mem : ∃ s ∈ trimmed S α u u' v', q.meas.quantile s = x
  sd : c * S.L u ≤ rowSd q S.P x
  /-- (sc:trimcompressed) -/
  near : ∀ s ∈ trimmed S α u u' v', |q.meas.quantile s - x| ≤ C * (R₀ + (S.L u)⁻¹) / S.L u
  /-- l. 14102: (sc:dense) at `x_*` -/
  dense : ∀ s, IsRank q.meas x s → S.DenseAt q C c x s
  /-- (sc:mainbranch), with l. 14103 and (sc:denseS) -/
  slope : ∀ z, |z - x| ≤ (S.L u)⁻¹ → c * S.L u ^ 2 ≤ deriv (mapT q ν h) z ∧ c * S.L u ≤ rowSd q S.P z ∧ |selfDisp q z| ≤ C
  /-- l. 14122–14127 -/
  le : a' ≤ b'
  half : x - (2 * S.L u)⁻¹ ≤ a' ∧ b' ≤ x + (2 * S.L u)⁻¹
  image : mapT q ν h a' = a ∧ mapT q ν h b' = b
  width : b' - a' ≤ (b - a) / (c * S.L u ^ 2)
  /-- l. 14129–14130 -/
  scales : ∀ t, IsRank q.meas (x + (S.L u)⁻¹) t ∨ IsRank q.meas (x - (S.L u)⁻¹) t → S.mu t ≤ C * S.mu u ∧ S.mu u ≤ C * S.mu t
  /-- l. 14132–14135 -/
  ends : c * S.L u ≤ mapH q ν h (x + (S.L u)⁻¹) - b ∧ c * S.L u ≤ a - mapH q ν h (x - (S.L u)⁻¹)
  /-- l. 14136–14140 -/
  other : q.meas.real {z | z < x - (S.L u)⁻¹ ∧ a ≤ mapT q ν h z} + q.meas.real {z | x + (S.L u)⁻¹ < z ∧ mapT q ν h z ≤ b} ≤
    C * S.mu u * Real.exp (-(c * S.L u ^ 2))
  /-- (sc:errors), first line: the ranks in `(u' + e, v' - e)` belong to `J'` -/
  lower : q.meas.real (Iio a') ≤ u' + C * S.mu u * Real.exp (-(c * S.L u ^ 2))
  upper : v' - C * S.mu u * Real.exp (-(c * S.L u ^ 2)) ≤ q.meas.real (Iic b')
  /-- (sc:errors), second and third line -/
  right : ∀ y, x + (S.L u)⁻¹ ≤ y → c * S.L u ≤ condMean unitCoeff q ν y - condMean unitCoeff q ν x
  left : ∀ y, y ≤ x - (S.L u)⁻¹ → c * S.L u ≤ condMean unitCoeff q ν x - condMean unitCoeff q ν y

/-- lines 14136–14140: the masses that return to the interval from outside of the branch, by (sc:spill) at the two cuts -/
theorem returns_le {S : RankData} {q ν : PTwo ℝ} {h x₁ x₂ a b D E₁ E₂ : ℝ} (h1 : h ∈ Ioc (0 : ℝ) 1) (hD : 0 ≤ D)
    (ha : D ≤ a - mapH q ν h x₁) (hb : D ≤ mapH q ν h x₂ - b)
    (H : ∀ x s, IsRank q.meas x s → volume.real {t ∈ Ioo 0 s | mapH q ν h x + h * D ≤ mapT q ν h (q.meas.quantile t)} +
        volume.real {t ∈ Ioo s 1 | mapT q ν h (q.meas.quantile t) ≤ mapH q ν h x - h * D} ≤ E₁ * S.mu s * E₂) :
    q.meas.real {z | z < x₁ ∧ a ≤ mapT q ν h z} + q.meas.real {z | x₂ < z ∧ mapT q ν h z ≤ b} ≤
      E₁ * S.mu (q.meas.real (Iio x₁)) * E₂ + E₁ * S.mu (q.meas.real (Iic x₂)) * E₂ := by
  have hhD : h * D ≤ D := mul_le_of_le_one_left hD h1.2
  have m := measurable_mapT q ν h
  refine add_le_add ?_ ?_
  · refine le_trans ?_ ((le_add_of_nonneg_right measureReal_nonneg).trans (H x₁ _ (isRank_Iio x₁)))
    set s := q.meas.real (Iio x₁)
    have hA : MeasurableSet {z | z < x₁ ∧ a ≤ mapT q ν h z} := (measurableSet_lt measurable_id measurable_const).inter (measurableSet_le measurable_const m)
    rw [real_eq_ranks q hA]
    have sub : {t ∈ Ioo (0 : ℝ) 1 | q.meas.quantile t ∈ {z | z < x₁ ∧ a ≤ mapT q ν h z}} ⊆
        {t ∈ Ioo 0 s | mapH q ν h x₁ + h * D ≤ mapT q ν h (q.meas.quantile t)} ∪ {s} := fun t ht => by
      obtain ⟨t01, t1, t2⟩ := ht
      rcases ((isRank_quantile t01).le_of_lt (isRank_Iio x₁) t1).eq_or_lt with e | hlt
      · exact .inr e
      · exact .inl ⟨⟨t01.1, hlt⟩, by linarith⟩
    have k0 : volume.real ({s} : Set ℝ) = 0 := by simp [Measure.real]
    calc _ ≤ volume.real ({t ∈ Ioo 0 s | mapH q ν h x₁ + h * D ≤ mapT q ν h (q.meas.quantile t)} ∪ {s}) :=
          measureReal_mono sub (measure_union_ne_top (volume_sep_ne_top _ _ _) (by simp))
      _ ≤ _ := (measureReal_union_le _ _).trans (by rw [k0, add_zero])
  · refine le_trans ?_ ((le_add_of_nonneg_left measureReal_nonneg).trans (H x₂ _ (isRank_Iic x₂)))
    set s := q.meas.real (Iic x₂)
    have hA : MeasurableSet {z | x₂ < z ∧ mapT q ν h z ≤ b} := (measurableSet_lt measurable_const measurable_id).inter (measurableSet_le m measurable_const)
    rw [real_eq_ranks q hA]
    refine measureReal_mono (fun t ht => ?_) (volume_sep_ne_top _ _ _)
    obtain ⟨t01, t1, t2⟩ := ht
    refine ⟨⟨not_le.1 fun hle => ?_, t01.2⟩, by linarith⟩
    exact absurd ((isRank_Iic x₂).quantile_le hle t01.1 t01.2) (not_le.2 t1)

/-- lines 14142–14150: the ranks of the inverse interval, up to the returning masses -/
theorem inverse_ranks_le (q ν : PTwo ℝ) (h : ℝ) {x₁ x₂ a b a' b' : ℝ} (h1 : x₁ ≤ a') (h2 : b' ≤ x₂) (h12 : a' ≤ b')
    (hm : StrictMonoOn (mapT q ν h) (Icc x₁ x₂)) (ha : mapT q ν h a' = a) (hb : mapT q ν h b' = b) :
    q.meas.real (Iio a') ≤ (out q ν h).real (Iio a) + q.meas.real {z | z < x₁ ∧ a ≤ mapT q ν h z} ∧
      (out q ν h).real (Iic b) - q.meas.real {z | x₂ < z ∧ mapT q ν h z ≤ b} ≤ q.meas.real (Iic b') := by
  have m := measurable_mapT q ν h
  rw [out, step_eq_map, map_measureReal_apply m measurableSet_Iio, map_measureReal_apply m measurableSet_Iic]
  constructor
  · refine le_trans (measureReal_mono fun z hz => ?_) (measureReal_union_le _ _)
    rcases lt_or_ge (mapT q ν h z) a with k | k
    · exact .inl k
    · refine .inr ⟨not_le.1 fun hle => ?_, k⟩
      have := hm ⟨hle, (hz.le.trans h12).trans h2⟩ ⟨h1, h12.trans h2⟩ hz
      rw [ha] at this
      exact absurd this (not_lt.2 k)
  · rw [sub_le_iff_le_add]
    refine le_trans (measureReal_mono fun z hz => ?_) (measureReal_union_le _ _)
    rcases le_or_gt z b' with k | k
    · exact .inl k
    · refine .inr ⟨not_le.1 fun hle => ?_, hz⟩
      have := hm ⟨h1.trans h12, h2⟩ ⟨(h1.trans h12).trans k.le, hle⟩ k
      rw [hb] at this
      exact absurd this (not_lt.2 hz)

/-- **lines 14082–14157, (sc:trimcompressed), (sc:mainbranch), (sc:errors)**: the constants `c`, `C` are fixed before `ρ₀`, l. 13469 -/
theorem main_branch : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ → ∃ ϑ c C ρ₀ : ℝ, 0 < ϑ ∧ 0 < c ∧ 1 ≤ C ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
    ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ ρ₀ → ∀ P₂ : ℕ, 5 ≤ P₂ → ∀ a₀ C₀ : ℝ, 0 < a₀ → ∀ᶠ S in big, ∀ q ν : PTwo ℝ, S.TestHigh R₀ P₂ q.meas →
      CloseCross S a₀ C₀ q ν → ∀ h ∈ Icc (1 / 2 : ℝ) 1, ∀ u u' v' a b : ℝ, Packet S ϑ (out q ν h) u u' v' a b → b - a ≤ R₀ * S.L u →
        ∃ x a' b' : ℝ, Branch S α c C R₀ q ν h u u' v' a b x a' b' := by
  obtain ⟨α₀, hα₀, H⟩ := branch_point
  obtain ⟨cs, Cs, hcs, hCs, hsp⟩ := spill
  refine ⟨α₀, hα₀, fun α hα hα' => ?_⟩
  obtain ⟨ϑ, θ, B, κ, ρ₁, hϑ, hθ, hB, hκ, hρ, hρ1, H⟩ := H α hα hα'
  obtain ⟨c₂, C₂, hc₂, hC₂, Hs⟩ := branch_slope hθ hκ
  set ce := cs * (c₂ / 4) ^ 2 with hce
  have ce0 : 0 < ce := by positivity
  set c := min (min θ κ) (min (c₂ / 4) ce) with hc
  have c0 : 0 < c := by positivity
  have cθ : c ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have cκ : c ≤ κ := (min_le_left _ _).trans (min_le_right _ _)
  have cc : c ≤ c₂ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have cce : c ≤ ce := (min_le_right _ _).trans (min_le_right _ _)
  set C := 1 + C₂ + B + 2 * (Cs * B) with hC
  have p1 : 0 < Cs * B := by positivity
  refine ⟨ϑ, c, C, min ρ₁ (c₂ / 8), hϑ, c0, by linarith, by positivity, (min_le_left _ _).trans hρ1, fun R₀ hR₀ hR P₂ hP a₀ C₀ ha => ?_⟩
  have hR2 : R₀ ≤ c₂ / 8 := hR.trans (min_le_right _ _)
  filter_upwards [big_valid, H R₀ hR₀ (hR.trans (min_le_left _ _)) P₂ hP a₀ C₀ ha, Hs a₀ C₀, hsp a₀ C₀ R₀ ha hR₀ P₂ hP, spread_high hR₀ (by omega : 2 ≤ P₂),
    eventually_L (eventually_ge_atTop (1 + 8 * (B + C₂) / c₂))] with S hS H Hs hsp hspr hL q ν hq hcl h hh u u' v' a b hp hab
  have hν := hcl.hasGaussianMoment hS
  have h0 : 0 < h := by linarith [hh.1]
  have hh1 : h ∈ Ioc (0 : ℝ) 1 := ⟨h0, hh.2⟩
  have l0 := hS.L_pos u
  have m0 := hS.mu_pos u
  obtain ⟨s₀, hs, hσ, hnear, hdense, hr, ha1, hb1, hsc⟩ := H q ν hq hcl h hh u u' v' a b hp hab
  set x := q.meas.quantile s₀ with hx
  set L := S.L u with hLdef
  have big : 1 + 8 * (B + C₂) / c₂ ≤ L := hL u
  have r1 : 0 < 8 * (B + C₂) / c₂ := by positivity
  have L1 : 1 ≤ L := by linarith
  have b1 : 8 * (B + C₂) ≤ c₂ * L := by
    have k : 8 * (B + C₂) / c₂ ≤ L := by linarith
    rw [div_le_iff₀ hc₂] at k; linarith
  have iL : 0 < L⁻¹ := by positivity
  have hL1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have e2 : (2 * L)⁻¹ = L⁻¹ / 2 := by rw [mul_inv]; ring
  have eL : c₂ * L ^ 2 * L⁻¹ = c₂ * L := by field_simp
  obtain ⟨hsl, hright, hleft⟩ := Hs q ν (hspr q.meas hq) hcl h hh x _ u (isRank_Iic x) (hdense _ (isRank_Iic x)) hr hσ
  have Tc := continuous_mapT q hν h
  set T := mapT q ν h with hT
  -- the increments on the branch
  have inc : ∀ y ∈ Icc (x - L⁻¹) (x + L⁻¹), ∀ z ∈ Icc (x - L⁻¹) (x + L⁻¹), y ≤ z → c₂ * L ^ 2 * (z - y) ≤ T z - T y := by
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc _ _) Tc.continuousOn
      (fun z _ => (hasDerivAt_mapT q hν h z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    have hz := interior_subset hz
    exact (hsl z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)).1
  have mono : StrictMonoOn T (Icc (x - L⁻¹) (x + L⁻¹)) := fun y hy z hz hyz => by
    have := inc y hy z hz hyz.le
    have : 0 < c₂ * L ^ 2 * (z - y) := mul_pos (by positivity) (by linarith)
    linarith
  have self (z : ℝ) (hz : |z - x| ≤ L⁻¹) : -C₂ ≤ h * selfDisp q z ∧ h * selfDisp q z ≤ C₂ := by
    have k := (hsl z hz).2.2
    have k1 : |h * selfDisp q z| ≤ C₂ := by
      rw [abs_mul, abs_of_pos h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans k
    exact abs_le.1 k1
  have eT (z : ℝ) : T z = mapH q ν h z + h * selfDisp q z := rfl
  have hx0 := self x (by rw [sub_self, abs_zero]; exact iL.le)
  have xm : x ∈ Icc (x - L⁻¹) (x + L⁻¹) := ⟨by linarith, by linarith⟩
  have xr : x + (2 * L)⁻¹ ∈ Icc (x - L⁻¹) (x + L⁻¹) := by rw [e2]; exact ⟨by linarith, by linarith⟩
  have xl : x - (2 * L)⁻¹ ∈ Icc (x - L⁻¹) (x + L⁻¹) := by rw [e2]; exact ⟨by linarith, by linarith⟩
  have hw : b - a ≤ c₂ / 8 * L := hab.trans (by gcongr)
  have eh : c₂ * L ^ 2 * (2 * L)⁻¹ = c₂ * L / 2 := by rw [e2]; linarith [eL]
  have t1 : b ≤ T (x + (2 * L)⁻¹) := by
    have k := inc x xm _ xr (by linarith [xr.1, (by positivity : 0 < (2 * L)⁻¹)])
    rw [add_sub_cancel_left, eh] at k
    linarith [eT x, hx0.1]
  have t2 : T (x - (2 * L)⁻¹) ≤ a := by
    have k := inc _ xl x xm (by linarith [(by positivity : 0 < (2 * L)⁻¹)])
    rw [sub_sub_cancel, eh] at k
    linarith [eT x, hx0.2]
  have hle : x - (2 * L)⁻¹ ≤ x + (2 * L)⁻¹ := by linarith [(by positivity : 0 < (2 * L)⁻¹)]
  obtain ⟨a', ha', ea⟩ := intermediate_value_Icc hle Tc.continuousOn (⟨t2, hp.le.trans t1⟩ : a ∈ Icc _ _)
  obtain ⟨b', hb', eb⟩ := intermediate_value_Icc hle Tc.continuousOn (⟨t2.trans hp.le, t1⟩ : b ∈ Icc _ _)
  have ha2 : a' ∈ Icc (x - L⁻¹) (x + L⁻¹) := ⟨xl.1.trans ha'.1, ha'.2.trans xr.2⟩
  have hb2 : b' ∈ Icc (x - L⁻¹) (x + L⁻¹) := ⟨xl.1.trans hb'.1, hb'.2.trans xr.2⟩
  have hab' : a' ≤ b' := (mono.le_iff_le ha2 hb2).1 (by rw [ea, eb]; exact hp.le)
  have xp : x + L⁻¹ ∈ Icc (x - L⁻¹) (x + L⁻¹) := ⟨by linarith, le_rfl⟩
  have xq : x - L⁻¹ ∈ Icc (x - L⁻¹) (x + L⁻¹) := ⟨le_rfl, by linarith⟩
  -- the values of `H` at the ends
  have end1 : c₂ / 4 * L ≤ mapH q ν h (x + L⁻¹) - b := by
    have k := inc _ hb2 _ xp hb2.2
    have k1 : c₂ * L ^ 2 * (2 * L)⁻¹ ≤ c₂ * L ^ 2 * (x + L⁻¹ - b') := by gcongr; have := hb'.2; rw [e2] at this ⊢; linarith
    rw [eh] at k1
    linarith [eT (x + L⁻¹), (self (x + L⁻¹) (by rw [add_sub_cancel_left, abs_of_pos iL])).2]
  have end2 : c₂ / 4 * L ≤ a - mapH q ν h (x - L⁻¹) := by
    have k := inc _ xq _ ha2 ha2.1
    have k1 : c₂ * L ^ 2 * (2 * L)⁻¹ ≤ c₂ * L ^ 2 * (a' - (x - L⁻¹)) := by gcongr; have := ha'.1; rw [e2] at this ⊢; linarith
    rw [eh] at k1
    linarith [eT (x - L⁻¹), (self (x - L⁻¹) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos iL])).1]
  have sc1 := hsc (x - L⁻¹) _ (isRank_Iio _) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos iL]; exact hL1)
  have sc2 := hsc (x + L⁻¹) _ (isRank_Iic _) (by rw [add_sub_cancel_left, abs_of_pos iL]; exact hL1)
  have ret : q.meas.real {z | z < x - L⁻¹ ∧ a ≤ T z} + q.meas.real {z | x + L⁻¹ < z ∧ T z ≤ b} ≤ C * S.mu u * Real.exp (-(c * L ^ 2)) := by
    refine (returns_le (S := S) (E₁ := Cs) (E₂ := Real.exp (-cs * (c₂ / 4 * L) ^ 2)) hh1 (by positivity) end2 end1 fun y s hy =>
      hsp q ν 1 (by norm_num) (.inr hq) hcl h hh1 y s _ hy (by positivity)).trans ?_
    have k1 : Real.exp (-cs * (c₂ / 4 * L) ^ 2) ≤ Real.exp (-(c * L ^ 2)) := by
      have k2 : c * L ^ 2 ≤ ce * L ^ 2 := by gcongr
      refine Real.exp_le_exp.2 ?_
      rw [show -cs * (c₂ / 4 * L) ^ 2 = -(ce * L ^ 2) by rw [hce]; ring]
      linarith
    have k3 : Cs * S.mu (q.meas.real (Iio (x - L⁻¹))) + Cs * S.mu (q.meas.real (Iic (x + L⁻¹))) ≤ C * S.mu u := by
      have a1 := mul_le_mul_of_nonneg_left sc1.1 hCs.le
      have a2 := mul_le_mul_of_nonneg_left sc2.1 hCs.le
      have a3 : 2 * (Cs * B) * S.mu u ≤ C * S.mu u := by gcongr; linarith
      linarith
    have k4 : 0 ≤ C * S.mu u := by positivity
    rw [← add_mul]
    exact mul_le_mul k3 k1 (Real.exp_pos _).le k4
  have n1 : 0 ≤ q.meas.real {z | z < x - L⁻¹ ∧ a ≤ T z} := measureReal_nonneg
  have n2 : 0 ≤ q.meas.real {z | x + L⁻¹ < z ∧ T z ≤ b} := measureReal_nonneg
  obtain ⟨rk1, rk2⟩ := inverse_ranks_le q ν h ha2.1 hb2.2 hab' mono ea eb
  have cL : c * L ≤ c₂ / 4 * L := by gcongr
  have cL2 : c * L ≤ c₂ * L := by gcongr; linarith
  have CB : B ≤ C := by linarith
  refine ⟨x, a', b', ⟨⟨s₀, hs, rfl⟩, le_trans (by gcongr) hσ, fun s hs' => (hnear s hs').trans (by gcongr), fun s hs' => ?_, fun z hz => ?_, hab', ⟨ha'.1, hb'.2⟩,
    ⟨ea, eb⟩, ?_, fun t ht => ?_, ⟨cL.trans end1, cL.trans end2⟩, ret, ?_, ?_, fun y hy => cL2.trans (hright y hy), fun y hy => cL2.trans (hleft y hy)⟩⟩
  · have k := hdense s hs'
    rw [DenseAt] at k ⊢
    refine (mul_le_mul_of_nonneg_right cκ (hS.mu_pos s).le).trans (k.trans (measureReal_mono (Icc_subset_Icc (by linarith) (by linarith))))
  · obtain ⟨k1, k2, k3⟩ := hsl z hz
    exact ⟨le_trans (by gcongr; linarith) k1, cL2.trans k2, k3.trans (by linarith)⟩
  · rw [le_div_iff₀ (by positivity)]
    have k := inc _ ha2 _ hb2 hab'
    rw [ea, eb] at k
    have k1 : (b' - a') * (c * L ^ 2) ≤ (b' - a') * (c₂ * L ^ 2) := mul_le_mul_of_nonneg_left (by gcongr; linarith) (by linarith)
    linarith
  · have k : S.mu t ≤ B * S.mu u ∧ S.mu u ≤ B * S.mu t := by
      rcases ht with ht | ht
      · exact hsc _ t ht (by rw [add_sub_cancel_left, abs_of_pos iL]; exact hL1)
      · exact hsc _ t ht (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos iL]; exact hL1)
    exact ⟨k.1.trans (by gcongr), k.2.trans (mul_le_mul_of_nonneg_right CB (hS.mu_pos t).le)⟩
  · linarith [hp.lower]
  · linarith [hp.upper]

end RankData
end SGF
