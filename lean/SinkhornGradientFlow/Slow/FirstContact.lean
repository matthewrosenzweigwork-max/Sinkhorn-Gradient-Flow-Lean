module

public import SinkhornGradientFlow.Slow.MakeRun
public import SinkhornGradientFlow.Slow.Initial

/-! # Proposition C.11: there is no first contact (l. 17573–17582 and the last clause of the proposition)

The region is left only through a time at which the bounds hold without a margin. -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the bounds that define the region, with a margin -/
@[expose] def Margin (Λ : D.Space) (s : D.Selection) (cs Ccut t : ℝ) (X : Λ.Ω → Jt J e e') : Prop :=
  (∀ᵐ w ∂Λ.P, ‖blocks (X w) - D.site (Λ.lab w).1‖ ≤ 1 / 2 * t ^ (17 / 4 : ℝ)) ∧ (∀ᵐ w ∂Λ.P, |lastCoord (X w)| ≤ 3 / 2 * D.L Ccut t) ∧
    eLpNorm (fun w => lastCoord (X w)) 400 Λ.P < ENNReal.ofReal (1 + D.top400) ∧
    ∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s (fun w => lastCoord (X w)) b w ^ 2 ∂Λ.P

/-- the region: strict bounds for the blocks and the last coordinate -/
@[expose] def Region (Λ : D.Space) (s : D.Selection) (cs Ccut t : ℝ) (X : Λ.Ω → Jt J e e') : Prop :=
  (eLpNorm (fun w => blocks (X w) - D.site (Λ.lab w).1) ⊤ Λ.P < ENNReal.ofReal (t ^ (17 / 4 : ℝ)) ∧
    eLpNorm (fun w => lastCoord (X w)) ⊤ Λ.P < ENNReal.ofReal (2 * D.L Ccut t)) ∧ IsLast Λ s cs Ccut t (fun w => lastCoord (X w))

theorem Space.aemeas_zeta (Λ : D.Space) {X : Λ.Ω → Jt J e e'} (hX : Measurable X) : AEStronglyMeasurable (fun w => blocks (X w) - D.site (Λ.lab w).1) Λ.P :=
  ((continuous_blocks.measurable.comp hX).aestronglyMeasurable).sub
    ((measurable_of_countable D.site).comp_aemeasurable (measurable_fst.comp_aemeasurable Λ.law.aemeasurable)).aestronglyMeasurable

/-- an almost sure bound with a margin gives a strict bound for the supremum norm -/
theorem top_lt {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup V] {f : Ω → V} (hf : AEStronglyMeasurable f P) {a b : ℝ}
    (h : ∀ᵐ w ∂P, ‖f w‖ ≤ a) (hab : a < b) (hb : 0 < b) : eLpNorm f ⊤ P < ENNReal.ofReal b :=
  ((eLpNorm_le_of_ae_bound hf h).trans (by simp)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hb).2 hab)

/-- the Gram bound passes to nearby positions -/
theorem gram_near (s : D.Selection) {cs : ℝ} (hcs : 0 < cs) (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (Λ : D.Space) (H H' : Λ.Ω → ℝ), Measurable H → Measurable H' →
    (∀ᵐ w ∂Λ.P, |H w| ≤ R) → (∀ᵐ w ∂Λ.P, |H' w| ≤ R) → (∀ᵐ w ∂Λ.P, |H' w - H w| ≤ δ) →
      (∀ b : s.idxR → ℝ, 3 / 2 * cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P) → ∀ b : s.idxR → ℝ, cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H' b w ^ 2 ∂Λ.P := by
  obtain ⟨C, C1, N, h⟩ := ballBounds_family s.idxR dLast (dLast_poly (J := J) (e := e) (e' := e'))
  set R' := D.Kz + |R| with hR'
  have R1 : 1 ≤ R' := (one_le_Kz (D := D)).trans (le_add_of_nonneg_right (abs_nonneg _))
  set A := C * R' ^ N with hA
  have A0 : 0 ≤ A := by positivity
  set n : ℝ := (s.idxR.card : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 28 * (n * (A * δ) ^ 2) ≤ 3 / 4 * cs := by
    refine ⟨min 1 (cs / (56 * (n + 1) * (A + 1) ^ 2)), by positivity, ?_⟩
    set δ := min 1 (cs / (56 * (n + 1) * (A + 1) ^ 2)) with hδ
    have d0 : 0 ≤ δ := by positivity
    have d1 : δ ^ 2 ≤ δ := by have := min_le_left 1 (cs / (56 * (n + 1) * (A + 1) ^ 2)); nlinarith
    have d2 : δ * (56 * (n + 1) * (A + 1) ^ 2) ≤ cs := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have d3 : n * A ^ 2 ≤ (n + 1) * (A + 1) ^ 2 := mul_le_mul (by linarith) (pow_le_pow_left₀ A0 (by linarith) 2) (sq_nonneg _) (by linarith)
    calc _ = 28 * (n * A ^ 2) * δ ^ 2 := by ring
      _ ≤ 28 * ((n + 1) * (A + 1) ^ 2) * δ := mul_le_mul (by linarith) d1 (sq_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  refine ⟨δ, δ0, fun Λ H H' mH mH' bH bH' near low b => ?_⟩
  obtain ⟨b, rfl⟩ := exists_ext s.idxR b
  have ny : ∀ ij u, |u| ≤ R → ‖D.at' ij u‖ ≤ R' := fun ij u hu => (norm_le_blocks_add _).trans (add_le_add (norm_site_le ij) (hu.trans (le_abs_self _)))
  have key := gram_transfer (P := Λ.P) s.idxR (Λ.col H') (Λ.col H) (fun _ => A * δ) (c := 3 / 4 * cs) (η := (A * δ) ^ 2) ?_ ?_ ?_ (integrable_const _) (by simp) ?_ hδ b
  · have e1 : ∀ K : Λ.Ω → ℝ, ∫ w, (∑ γ ∈ s.idxR, b γ * Λ.col K γ w) ^ 2 ∂Λ.P = ∫ w, Λ.colMap s K (fun γ => b γ) w ^ 2 ∂Λ.P := fun K => integral_congr_ae (.of_forall fun w => by
      dsimp only
      rw [Space.colMap, Finset.sum_coe_sort s.idxR fun γ => b γ * Λ.col K γ w])
    rw [Finset.sum_coe_sort s.idxR fun γ => b γ ^ 2, ← e1]
    have : 0 ≤ cs * ∑ γ ∈ s.idxR, b γ ^ 2 := mul_nonneg hcs.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · exact fun b => (Finset.aemeasurable_fun_sum _ fun γ _ => (Λ.aemeas_col mH' _).const_mul _).aestronglyMeasurable
  · intro b
    have m := (Finset.aemeasurable_fun_sum s.idxR fun γ _ => (Λ.aemeas_col mH γ).const_mul (b γ)).aestronglyMeasurable
    refine Integrable.of_bound (m.pow 2) ((∑ γ ∈ s.idxR, |b γ| * A) ^ 2) (bH.mono fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)) 2
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((h γ hγ).val R' R1 _ (ny _ _ hw)) (abs_nonneg _)
  · intro b
    have := low fun γ => b γ
    rw [Finset.sum_coe_sort s.idxR fun γ => b γ ^ 2] at this
    refine (le_of_eq (by ring)).trans (this.trans (le_of_eq (integral_congr_ae (.of_forall fun w => ?_))))
    dsimp only
    rw [Space.colMap, Finset.sum_coe_sort s.idxR fun γ => b γ * Λ.col H γ w]
  · filter_upwards [bH, bH', near] with w h1 h2 h3 γ hγ
    refine ((h γ hγ).lip R' R1 _ _ (ny _ _ h2) (ny _ _ h1)).trans (mul_le_mul_of_nonneg_left ?_ A0)
    refine (norm_le_blocks_add _).trans ?_
    have e1 : blocks (D.at' (Λ.lab w).1 (H' w) - D.at' (Λ.lab w).1 (H w)) = 0 := by rw [blocks_sub]; exact sub_self (D.site (Λ.lab w).1)
    rw [e1, norm_zero, zero_add]
    exact h3

/-- **there is no first contact**: if the bounds hold with a margin along every `Run`, then the region holds on `[0,T)` -/
theorem stays {s : D.Selection} {cs Ccut t : ℝ} (hcs : 0 < cs) (ht : t ∈ Ioo 0 D.t₁) (hL : 1 ≤ D.L Ccut t) (Λ : D.Space) {ε : Coeff} (hε : ε.1 = t⁻¹) {T : ℝ}
    {X err : ℝ → Λ.Ω → Jt J e e'} {q : ℝ → PTwo (Jt J e e')} (mX : Measurable (Function.uncurry X)) (me : Measurable (Function.uncurry err))
    (hq : ∀ u ∈ Ico 0 T, (q u).meas = Λ.P.map (X u) ∧ ∃ M : ℝ≥0, ∀ s ∈ Icc 0 u, eLpNorm (X s) ⊤ Λ.P ≤ M ∧ eLpNorm (err s) ⊤ Λ.P ≤ M)
    (heq : ∀ᵐ w ∂Λ.P, ∀ u ∈ Ico 0 T, IntervalIntegrable (fun s => velocity ε (q s) (D.p t) (X s w) + err s w) volume 0 u ∧
      X u w = X 0 w + ∫ s in (0 : ℝ)..u, (velocity ε (q s) (D.p t) (X s w) + err s w))
    (start : ∀ᵐ w ∂Λ.P, ‖blocks (X 0 w) - D.site (Λ.lab w).1‖ ≤ t ^ 26 ∧ |lastCoord (X 0 w) - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26)
    (herr : ∀ u ∈ Ico 0 T, (∀ r ∈ Icc 0 u, Region Λ s cs Ccut t (X r)) → ∀ᵐ w ∂Λ.P, ‖err u w‖ ≤ t ^ 50)
    (init : Region Λ s cs Ccut t (X 0))
    (margin : ∀ (T : ℝ) (R : Run s cs Ccut t Λ T), ∀ u ∈ Icc 0 T, Margin Λ s cs Ccut t (R.st u).X) : ∀ u ∈ Ico 0 T, Region Λ s cs Ccut t (X u) := by
  have mXs : ∀ s, Measurable (X s) := fun s => mX.comp measurable_prodMk_left
  have mH : ∀ r, Measurable fun w => lastCoord (X r w) := fun r => continuous_lastCoord.measurable.comp (mXs r)
  have t4 : 0 < t ^ (17 / 4 : ℝ) := Real.rpow_pos_of_pos ht.1 _
  -- up to a time at which the region held before, there is a margin
  have mar : ∀ u ∈ Ico 0 T, (∀ r ∈ Icc 0 u, Region Λ s cs Ccut t (X r)) → Margin Λ s cs Ccut t (X u) := fun u hu reg => by
    obtain ⟨R, hR⟩ := exists_run ht Λ hε mX me hq heq start hu fun r hr => ⟨ae_le_of_top (Λ.aemeas_zeta (mXs r)) t4.le (reg r hr).1.1.le, (reg r hr).2,
      herr r ⟨hr.1, hr.2.trans_lt hu.2⟩ fun r' hr' => reg r' ⟨hr'.1, hr'.2.trans hr.2⟩⟩
    rw [← hR u ⟨hu.1, le_rfl⟩]
    exact margin _ R _ ⟨mul_nonneg (pow_pos ht.1 48).le hu.1, le_rfl⟩
  obtain ⟨δ, δ0, gn⟩ := gram_near s hcs (2 * D.L Ccut t)
  -- a margin at one time gives the region at the times nearby
  have near : ∀ v ∈ Ico 0 T, ∃ K : ℝ, 0 ≤ K ∧ (∀ r ∈ Icc 0 v, ∀ r' ∈ Icc 0 v, K * |r' - r| ≤ min (1 / 4 * t ^ (17 / 4 : ℝ)) (min (1 / 4) δ) → Margin Λ s cs Ccut t (X r) →
      (eLpNorm (fun w => blocks (X r' w) - D.site (Λ.lab w).1) ⊤ Λ.P < ENNReal.ofReal (t ^ (17 / 4 : ℝ)) ∧
        eLpNorm (fun w => lastCoord (X r' w)) ⊤ Λ.P < ENNReal.ofReal (2 * D.L Ccut t)) ∧ (∀ᵐ w ∂Λ.P, |lastCoord (X r' w)| ≤ 2 * D.L Ccut t) ∧
        ∀ b : s.idxR → ℝ, cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s (fun w => lastCoord (X r' w)) b w ^ 2 ∂Λ.P) ∧
      ∀ r ∈ Icc 0 v, ∀ r' ∈ Icc 0 v, eLpNorm (fun w => lastCoord (X r' w)) 400 Λ.P ≤ eLpNorm (fun w => lastCoord (X r w)) 400 Λ.P + ENNReal.ofReal (K * |r' - r|) := fun v hv => by
    obtain ⟨K₀, hK₀⟩ := moves ε (D.gaussian_target ht) Λ.P mX me hq heq v hv
    have dist : ∀ r ∈ Icc 0 v, ∀ r' ∈ Icc 0 v, ∀ᵐ w ∂Λ.P, ‖X r' w - X r w‖ ≤ |K₀| * |r' - r| := fun r hr r' hr' =>
      ae_le_of_top ((mXs r').sub (mXs r)).aestronglyMeasurable (by positivity)
        ((hK₀ r' hr' r hr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))))
    refine ⟨|K₀|, abs_nonneg _, fun r hr r' hr' small mr => ?_, fun r hr r' hr' => ?_⟩
    · obtain ⟨m1, m2, -, m4⟩ := mr
      have s1 := small.trans (min_le_left _ _)
      have s2 := small.trans ((min_le_right _ _).trans (min_le_left _ _))
      have s3 := small.trans ((min_le_right _ _).trans (min_le_right _ _))
      have b1 : ∀ᵐ w ∂Λ.P, ‖blocks (X r' w) - D.site (Λ.lab w).1‖ ≤ 3 / 4 * t ^ (17 / 4 : ℝ) := by
        filter_upwards [m1, dist r hr r' hr'] with w h1 h2
        have h3 : ‖blocks (X r' w) - blocks (X r w)‖ ≤ ‖X r' w - X r w‖ := by rw [← blocks_sub]; exact norm_blocks_le _
        have h4 := norm_add_le (blocks (X r' w) - blocks (X r w)) (blocks (X r w) - D.site (Λ.lab w).1)
        rw [sub_add_sub_cancel] at h4
        linarith
      have b2 : ∀ᵐ w ∂Λ.P, |lastCoord (X r' w)| ≤ 3 / 2 * D.L Ccut t + 1 / 4 := by
        filter_upwards [m2, dist r hr r' hr'] with w h1 h2
        have h3 : |lastCoord (X r' w) - lastCoord (X r w)| ≤ ‖X r' w - X r w‖ := by rw [← lastCoord_sub]; exact abs_lastCoord_le _
        have h4 := abs_add_le (lastCoord (X r' w) - lastCoord (X r w)) (lastCoord (X r w))
        rw [sub_add_cancel] at h4
        linarith
      refine ⟨⟨top_lt (Λ.aemeas_zeta (mXs r')) b1 (by linarith) t4, top_lt (mH r').aestronglyMeasurable b2 (by linarith) (by linarith)⟩, b2.mono fun w hw => by linarith, ?_⟩
      refine gn Λ _ _ (mH r) (mH r') (m2.mono fun w hw => by linarith) (b2.mono fun w hw => by linarith) ?_ m4
      filter_upwards [dist r hr r' hr'] with w h2
      rw [← lastCoord_sub]
      exact (abs_lastCoord_le _).trans (h2.trans s3)
    · have h := eLpNorm_add_le (f := fun w => lastCoord (X r w)) (g := fun w => lastCoord (X r' w) - lastCoord (X r w)) (p := 400) (μ := Λ.P) (by norm_num)
      have e1 : ((fun w => lastCoord (X r w)) + fun w => lastCoord (X r' w) - lastCoord (X r w)) = fun w => lastCoord (X r' w) := funext fun w => add_sub_cancel _ _
      rw [e1] at h
      refine h.trans (add_le_add le_rfl ((eLpNorm_le_of_ae_bound (C := |K₀| * |r' - r|) ((mH r').sub (mH r)).aestronglyMeasurable ?_).trans (by simp)))
      filter_upwards [dist r hr r' hr'] with w h2
      exact (abs_lastCoord_le (X r' w - X r w)).trans h2
  have m0 : 0 < min (1 / 4 * t ^ (17 / 4 : ℝ)) (min (1 / 4) δ) := by positivity
  intro u hu
  refine time_induction (A := fun r => Region Λ s cs Ccut t (X r)) (b := u) init (fun v hv reg => ?_) (fun v hv reg => ?_) u ⟨hu.1, le_rfl⟩
  · -- to the right
    have hv' : v ∈ Ico 0 T := ⟨hv.1, hv.2.trans hu.2⟩
    have mv := mar v hv' reg
    obtain ⟨K, K0, n1, n2⟩ := near u hu
    have lim : Tendsto (fun r => K * |r - v|) (𝓝[>] v) (𝓝 0) := by
      have : Continuous fun r => K * |r - v| := by fun_prop
      have := (this.tendsto v).mono_left (nhdsWithin_le_nhds (s := Ioi v))
      simpa using this
    have gap : ∃ η : ℝ, 0 < η ∧ eLpNorm (fun w => lastCoord (X v w)) 400 Λ.P + ENNReal.ofReal η ≤ ENNReal.ofReal (1 + D.top400) := by
      obtain ⟨x, x0, hx⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 mv.2.2.1
      exact ⟨x, x0, by rw [ENNReal.ofReal_coe_nnreal]; exact hx.le⟩
    obtain ⟨η, η0, hη⟩ := gap
    filter_upwards [lim.eventually (gt_mem_nhds m0), lim.eventually (gt_mem_nhds η0), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv.2)] with r r1 r2 r3 r4
    have hvi : v ∈ Icc 0 u := ⟨hv.1, hv.2.le⟩
    have hri : r ∈ Icc 0 u := ⟨hv.1.trans (le_of_lt r3), le_of_lt r4⟩
    obtain ⟨a1, a2, a3⟩ := n1 v hvi r hri r1.le mv
    exact ⟨a1, ⟨mH r, a2, (n2 v hvi r hri).trans ((add_le_add le_rfl (ENNReal.ofReal_le_ofReal r2.le)).trans hη), a3⟩⟩
  · -- the limit from the left
    have hv' : v ∈ Ico 0 T := ⟨hv.1.le, hv.2.trans_lt hu.2⟩
    obtain ⟨K, K0, n1, n2⟩ := near v hv'
    have mr : ∀ r ∈ Ico 0 v, Margin Λ s cs Ccut t (X r) := fun r hr => mar r ⟨hr.1, hr.2.trans hv'.2⟩ fun r' hr' => reg r' ⟨hr'.1, hr'.2.trans_lt hr.2⟩
    have lim : Tendsto (fun r => K * |v - r|) (𝓝[<] v) (𝓝 0) := by
      have : Continuous fun r => K * |v - r| := by fun_prop
      have := (this.tendsto v).mono_left (nhdsWithin_le_nhds (s := Iio v))
      simpa using this
    have pos : ∀ᶠ r in 𝓝[<] v, r ∈ Ico 0 v := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hv.1)] with r h1 h2 using ⟨le_of_lt h2, h1⟩
    have hvi : v ∈ Icc 0 v := ⟨hv.1.le, le_rfl⟩
    obtain ⟨r, r1, r2⟩ := ((lim.eventually (gt_mem_nhds m0)).and pos).exists
    obtain ⟨a1, a2, a3⟩ := n1 r ⟨r2.1, r2.2.le⟩ v hvi r1.le (mr r r2)
    refine ⟨a1, ⟨mH v, a2, ?_, a3⟩⟩
    have lim' : Tendsto (fun r => ENNReal.ofReal (1 + D.top400) + ENNReal.ofReal (K * |v - r|)) (𝓝[<] v) (𝓝 (ENNReal.ofReal (1 + D.top400) + ENNReal.ofReal 0)) :=
      tendsto_const_nhds.add (ENNReal.tendsto_ofReal lim)
    rw [ENNReal.ofReal_zero, add_zero] at lim'
    refine ge_of_tendsto lim' (pos.mono fun r hr => ?_)
    exact (n2 r ⟨hr.1, hr.2.le⟩ v hvi).trans (add_le_add (mr r hr).2.2.1.le le_rfl)

end SGF.SlowText.Data
