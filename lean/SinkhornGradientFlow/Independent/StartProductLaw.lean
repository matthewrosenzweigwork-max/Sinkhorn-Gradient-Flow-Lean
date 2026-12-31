module

public import SinkhornGradientFlow.Independent.StartCdfG
public import SinkhornGradientFlow.Independent.StartTextDefs

/-! # Realizing the product law (lines 17515 to 17540)

Cells of mesh `δ/2` in `u` and one tail cell; inside each cell the pieces are cut by the distribution function. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- **l. 17515–17540**: a bounded even centred `W_*` such that `(W_*(U), U')` has the product law and `U'` is close to `U` -/
theorem product_realization (Wl : PTwo (EuclideanSpace ℝ ι)) (hf : Wl.meas.support.Finite) (hc : ∫ x, x ∂Wl.meas = 0) {K : ℝ}
    (hK : ∀ x ∈ Wl.meas.support, ‖x‖ ≤ K) {δ : ℝ} (hδ : 0 < δ) : ∃ Ws : ℝ → EuclideanSpace ℝ ι, Measurable Ws ∧
      (∀ u, Ws (-u) = Ws u) ∧ ∫ u, Ws u ∂gaussianReal 0 1 = 0 ∧ (∀ u, ‖Ws u‖ ≤ K) ∧ ∃ π : Measure (ℝ × ℝ),
        π.map Prod.fst = gaussianReal 0 1 ∧ π.map Prod.snd = gaussianReal 0 1 ∧
        π.map (fun z => (Ws z.1, z.2)) = Wl.meas.prod (gaussianReal 0 1) ∧ √(∫ z, (z.2 - z.1) ^ 2 ∂π) ≤ δ := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have meanW : ∫ x, x ∂Wl.meas = 0 := hc
  set μ := Wl.meas with hμ
  set Sp : Finset (EuclideanSpace ℝ ι) := hf.toFinset with hSp
  set m : ℕ := Sp.card with hm
  set e : Fin m ≃ Sp := Sp.equivFin.symm with he
  set W : ℕ → EuclideanSpace ℝ ι := fun i => if h : i < m then (e ⟨i, h⟩ : EuclideanSpace ℝ ι) else 0 with hW
  set p : ℕ → ℝ := fun i => if i < m then μ.real {W i} else 0 with hp
  have p0 : ∀ i, 0 ≤ p i := fun i => by
    simp only [hp]
    split_ifs
    exacts [measureReal_nonneg, le_rfl]
  have Wmem : ∀ i < m, W i ∈ Sp := fun i h => by
    simp only [hW]
    rw [dite_eq_left h]
    exact (e ⟨i, h⟩).2
  have WK : ∀ i < m, ‖W i‖ ≤ K := fun i h => hK _ (hf.mem_toFinset.1 (Wmem i h))
  -- the law as a finite sum of point masses
  have sumW : ∀ {F : Type} [AddCommMonoid F] (g : EuclideanSpace ℝ ι → F),
      ∑ i ∈ Finset.range m, g (W i) = ∑ x ∈ Sp, g x := by
    intro F _ g
    rw [Finset.sum_range]
    have a : ∀ i : Fin m, g (W i) = g (e i) := fun i => by
      have x : W i = (e i : EuclideanSpace ℝ ι) := by
        simp only [hW]
        rw [dite_eq_left i.2]
      rw [x]
    rw [Finset.sum_congr rfl fun i _ => a i, Equiv.sum_comp e fun x : Sp => g x]
    exact Finset.sum_coe_sort Sp g
  have law : μ = ∑ i ∈ Finset.range m, ENNReal.ofReal (p i) • Measure.dirac (W i) := by
    have full : μ.restrict (Sp : Set (EuclideanSpace ℝ ι)) = μ := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      have h : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
      refine h.mono fun x hx => ?_
      exact Finset.mem_coe.2 (hf.mem_toFinset.2 hx)
    have r : μ.restrict (Sp : Set (EuclideanSpace ℝ ι)) = ∑ x ∈ Sp, μ {x} • Measure.dirac x := by
      have u : (Sp : Set (EuclideanSpace ℝ ι)) = ⋃ x ∈ Sp, {x} := by
        ext y
        simp
      rw [u, Measure.restrict_biUnion_finset (fun a _ b _ ab => disjoint_singleton.2 ab)
        (fun x => measurableSet_singleton x), Measure.sum_fintype]
      rw [← Finset.sum_coe_sort Sp fun x => μ {x} • Measure.dirac x]
      exact Finset.sum_congr rfl fun x _ => Measure.restrict_singleton _ _
    conv_lhs => rw [← full, r, ← sumW fun x => μ {x} • Measure.dirac x]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Finset.mem_range.1 hi
    have x : p i = μ.real {W i} := ite_eq_left h
    rw [x, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  set s : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, p i with hs
  have s0 : s 0 = 0 := Finset.sum_range_zero _
  have smono : Monotone s := monotone_nat_of_le_succ fun j => by
    simp only [hs]
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (p0 j)
  have sm : s m = 1 := by
    have h := congrArg (fun ν : Measure (EuclideanSpace ℝ ι) => ν.real univ) law
    beta_reduce at h
    rw [probReal_univ, measureReal_def, Measure.coe_finsetSum, Finset.sum_apply, ENNReal.toReal_sum
      (fun i _ => by simp)] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h.symm
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.toReal_ofReal (p0 i)]
  -- the mesh
  set h : ℝ := δ / 2 with hh
  have h0 : 0 < h := half_pos hδ
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have tail : ∀ᶠ N : ℕ in atTop, ∫ x in {x : ℝ | (N : ℝ) * h ≤ |x|}, x ^ 2 ∂gaussianReal 0 1 ≤ δ ^ 2 / 8 := by
    have t : Tendsto (fun N : ℕ => ∫ x, {x : ℝ | (N : ℝ) * h ≤ |x|}.indicator (fun x => x ^ 2) x ∂gaussianReal 0 1)
        atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂gaussianReal 0 1)) := by
      have ms : ∀ N : ℕ, MeasurableSet {x : ℝ | (N : ℝ) * h ≤ |x|} := fun N =>
        measurableSet_le measurable_const measurable_abs
      refine tendsto_integral_of_dominated_convergence (fun x => x ^ 2)
        (fun N => (i2.indicator (ms N)).aestronglyMeasurable) i2 (fun N => .of_forall fun x => ?_)
        (.of_forall fun x => ?_)
      · refine (norm_indicator_le_norm_self _ _).trans (le_of_eq ?_)
        exact Real.norm_of_nonneg (sq_nonneg x)
      · refine tendsto_const_nhds.congr' ?_
        have ev : ∀ᶠ N : ℕ in atTop, |x| < (N : ℝ) * h :=
          (tendsto_natCast_atTop_atTop.atTop_mul_const h0).eventually_gt_atTop |x|
        exact ev.mono fun N hN => (indicator_of_notMem (show x ∉ {x : ℝ | (N : ℝ) * h ≤ |x|} from
          not_le.2 hN) _).symm
    rw [integral_zero] at t
    refine (t.eventually_le_const (by positivity : (0 : ℝ) < δ ^ 2 / 8)).mono fun N hN => ?_
    rwa [integral_indicator (measurableSet_le measurable_const measurable_abs)] at hN
  obtain ⟨N, hN⟩ := tail.exists
  set α : ℕ → ℝ := fun k => if k ≤ N then cdfG (k * h) else 1 with hα
  have αlt : ∀ k ≤ N, α k < α (k + 1) := fun k hk => by
    have a : α k = cdfG (k * h) := ite_eq_left hk
    rcases hk.eq_or_lt with c | c
    · have b : α (k + 1) = 1 := ite_eq_right (by omega)
      rw [a, b]
      exact cdfG_lt_one _
    · have b : α (k + 1) = cdfG ((k + 1 : ℕ) * h) := ite_eq_left (by omega)
      rw [a, b]
      refine strictMono_cdfG (mul_lt_mul_of_pos_right ?_ h0)
      exact_mod_cast k.lt_succ_self
  have αmono : Monotone α := monotone_nat_of_le_succ fun k => by
    rcases le_or_gt k N with c | c
    · exact (αlt k c).le
    · have a : α k = 1 := ite_eq_right (by omega)
      have b : α (k + 1) = 1 := ite_eq_right (by omega)
      rw [a, b]
  have α0 : α 0 = 1 / 2 := by
    have a : α 0 = cdfG ((0 : ℕ) * h) := ite_eq_left (Nat.zero_le _)
    rw [a, Nat.cast_zero, zero_mul, cdfG_zero]
  have αN : α (N + 1) = 1 := ite_eq_right (by omega)
  have αge : ∀ k, 1 / 2 ≤ α k := fun k => α0 ▸ αmono (Nat.zero_le _)
  have αle : ∀ k, α k ≤ 1 := fun k => by
    simp only [hα]
    split_ifs
    exacts [(cdfG_lt_one _).le, le_rfl]
  set β : ℕ → ℕ → ℝ := fun k j => α k + s j * (α (k + 1) - α k) with hβ
  have width : ∀ k, 0 ≤ α (k + 1) - α k := fun k => sub_nonneg.2 (αmono k.le_succ)
  have βmono : ∀ k, Monotone (β k) := fun k a b ab =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (smono ab) (width k))
  have β0 : ∀ k, β k 0 = α k := fun k => by
    change α k + s 0 * _ = α k
    rw [s0, zero_mul, add_zero]
  have βm : ∀ k, β k m = α (k + 1) := fun k => by
    change α k + s m * _ = α (k + 1)
    rw [sm, one_mul, add_sub_cancel]
  have sub : ∀ k, ∀ j < m, Ico (β k j) (β k (j + 1)) ⊆ Ico (α k) (α (k + 1)) := fun k j hj => by
    refine Ico_subset_Ico ?_ ?_
    · rw [← β0 k]
      exact βmono k (Nat.zero_le _)
    · rw [← βm k]
      exact βmono k hj
  -- the variable
  set Eset : ℕ × ℕ → Set ℝ := fun q => (fun u => cdfG |u|) ⁻¹' Ico (β q.1 q.2) (β q.1 (q.2 + 1)) with hE
  have mE : ∀ q, MeasurableSet (Eset q) := fun q =>
    (continuous_cdfG.comp continuous_abs).measurable measurableSet_Ico
  set idx : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range m with hidx
  set Ws : ℝ → EuclideanSpace ℝ ι := fun u => ∑ q ∈ idx, (Eset q).indicator (fun _ => W q.2) u with hWs
  have disj : ∀ q ∈ idx, ∀ q' ∈ idx, ∀ u, u ∈ Eset q → u ∈ Eset q' → q = q' := by
    intro q hq q' hq' u hu hu'
    have j := Finset.mem_range.1 (Finset.mem_product.1 hq).2
    have j' := Finset.mem_range.1 (Finset.mem_product.1 hq').2
    have k : q.1 = q'.1 := by
      by_contra ne
      exact Set.disjoint_left.1 (αmono.pairwise_disjoint_on_Ico_succ ne) (sub _ _ j hu) (sub _ _ j' hu')
    have l : q.2 = q'.2 := by
      by_contra ne
      rw [← hE] at *
      have b' : u ∈ (fun u => cdfG |u|) ⁻¹' Ico (β q.1 q'.2) (β q.1 (q'.2 + 1)) := k ▸ hu'
      exact Set.disjoint_left.1 ((βmono q.1).pairwise_disjoint_on_Ico_succ ne) hu b'
    exact Prod.ext k l
  have val : ∀ q ∈ idx, ∀ u ∈ Eset q, Ws u = W q.2 := by
    intro q hq u hu
    have e1 : Ws u = (Eset q).indicator (fun _ => W q.2) u :=
      Finset.sum_eq_single q (fun q' hq' ne => indicator_of_notMem (fun hu' => ne (disj q' hq' q hq u hu' hu)) _)
        (fun c => absurd hq c)
    rw [e1, indicator_of_mem hu]
  have cover : ∀ u, ∃ q ∈ idx, u ∈ Eset q := by
    intro u
    have t : cdfG |u| ∈ Ico (α 0) (α (N + 1)) := by
      rw [α0, αN, ← cdfG_zero]
      exact ⟨strictMono_cdfG.monotone (abs_nonneg u), cdfG_lt_one _⟩
    obtain ⟨k, hk, mk⟩ := exists_Ico_of_monotone t
    have t' : cdfG |u| ∈ Ico (β k 0) (β k m) := by
      rwa [β0, βm]
    obtain ⟨j, hj, mj⟩ := exists_Ico_of_monotone t'
    exact ⟨(k, j), Finset.mem_product.2 ⟨Finset.mem_range.2 hk, Finset.mem_range.2 hj⟩, mj⟩
  have mWs : Measurable Ws := by
    rw [hWs]
    exact Finset.measurable_fun_sum _ fun q _ => measurable_const.indicator (mE q)
  have WsK : ∀ u, ‖Ws u‖ ≤ K := fun u => by
    obtain ⟨q, hq, hu⟩ := cover u
    rw [val q hq u hu]
    exact WK _ (Finset.mem_range.1 (Finset.mem_product.1 hq).2)
  -- the cells
  set cells : Finset (ℕ × Bool) := Finset.range (N + 1) ×ˢ Finset.univ with hcells
  set D : ℕ × Bool → Set ℝ := fun c => sideSet c.2 (α c.1) (α (c.1 + 1)) with hD
  have mD : ∀ c, MeasurableSet (D c) := fun c => measurableSet_sideSet _ _ _
  have massD : ∀ c, (gaussianReal 0 1).real (D c) = α (c.1 + 1) - α c.1 := fun c =>
    gauss_real_sideSet c.2 (αge _) (αmono c.1.le_succ) (αle _)
  have cellk : ∀ c ∈ cells, c.1 ≤ N := fun c hc =>
    Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_product.1 hc).1)
  have Dpos : ∀ c ∈ cells, (gaussianReal 0 1) (D c) ≠ 0 := fun c hc h => by
    have a := massD c
    rw [measureReal_def, h, ENNReal.toReal_zero] at a
    have := αlt _ (cellk c hc)
    linarith
  have Dtop : ∀ c, (gaussianReal 0 1) (D c) ≠ ⊤ := fun c => measure_ne_top _ _
  have Ddisj : (cells : Set (ℕ × Bool)).PairwiseDisjoint D := by
    intro c _ c' _ ne
    refine Set.disjoint_left.2 fun u hu hu' => ne ?_
    have a := mem_sideSet_abs hu
    have b := mem_sideSet_abs hu'
    have k : c.1 = c'.1 := by
      by_contra x
      exact Set.disjoint_left.1 (αmono.pairwise_disjoint_on_Ico_succ x) a b
    have sg : ∀ (b : Bool) (s t : ℝ), u ∈ sideSet b s t → (b = true ↔ 0 ≤ u) := fun b s t h => by
      cases b
      · change u < 0 ∧ _ at h
        simp [h.1]
      · change 0 ≤ u ∧ _ at h
        simp [h.1]
    have x := sg _ _ _ hu
    have y := sg _ _ _ hu'
    exact Prod.ext k (Bool.eq_iff_iff.2 (x.trans y.symm))
  have Dcover : ⋃ c ∈ cells, D c = univ := by
    refine eq_univ_of_forall fun u => ?_
    have t : cdfG |u| ∈ Ico (α 0) (α (N + 1)) := by
      rw [α0, αN, ← cdfG_zero]
      exact ⟨strictMono_cdfG.monotone (abs_nonneg u), cdfG_lt_one _⟩
    obtain ⟨k, hk, mk⟩ := exists_Ico_of_monotone t
    have mem : ∀ b : Bool, (k, b) ∈ cells := fun b =>
      Finset.mem_product.2 ⟨Finset.mem_range.2 hk, Finset.mem_univ _⟩
    rw [mem_iUnion₂]
    rcases le_or_gt 0 u with c | c
    · rw [abs_of_nonneg c] at mk
      exact ⟨(k, true), mem _, c, mk⟩
    · rw [abs_of_neg c] at mk
      exact ⟨(k, false), mem _, c, mk⟩
  have γsum : ∑ c ∈ cells, (gaussianReal 0 1).restrict (D c) = gaussianReal 0 1 := by
    have h1 := Measure.restrict_biUnion_finset (μ := gaussianReal 0 1) Ddisj mD
    rw [Dcover, Measure.restrict_univ, Measure.sum_fintype] at h1
    conv_rhs => rw [h1]
    exact (Finset.sum_coe_sort cells fun c => (gaussianReal 0 1).restrict (D c)).symm
  -- the law of `Ws` on a cell
  have cellLaw : ∀ c ∈ cells, ((gaussianReal 0 1).restrict (D c)).map Ws = (gaussianReal 0 1) (D c) • μ := by
    intro c hc
    set ν := (gaussianReal 0 1).restrict (D c) with hν
    have k := cellk c hc
    have piece : ∀ j < m, ν (Eset (c.1, j)) = ENNReal.ofReal (p j) * (gaussianReal 0 1) (D c) := by
      intro j hj
      have inter : Eset (c.1, j) ∩ D c = sideSet c.2 (β c.1 j) (β c.1 (j + 1)) := by
        have sb := sub c.1 j hj
        ext u
        change (cdfG |u| ∈ Ico (β c.1 j) (β c.1 (j + 1)) ∧ u ∈ sideSet c.2 (α c.1) (α (c.1 + 1))) ↔ _
        rcases c.2 with _ | _
        · change (_ ∧ (u < 0 ∧ cdfG (-u) ∈ _)) ↔ (u < 0 ∧ cdfG (-u) ∈ _)
          constructor
          · rintro ⟨a, b, -⟩
            rw [abs_of_neg b] at a
            exact ⟨b, a⟩
          · rintro ⟨b, a⟩
            refine ⟨by rwa [abs_of_neg b], b, sb a⟩
        · change (_ ∧ (0 ≤ u ∧ cdfG u ∈ _)) ↔ (0 ≤ u ∧ cdfG u ∈ _)
          constructor
          · rintro ⟨a, b, -⟩
            rw [abs_of_nonneg b] at a
            exact ⟨b, a⟩
          · rintro ⟨b, a⟩
            refine ⟨by rwa [abs_of_nonneg b], b, sb a⟩
      have lo : α c.1 ≤ β c.1 j := by
        rw [← β0 c.1]
        exact βmono _ (Nat.zero_le _)
      have hi : β c.1 (j + 1) ≤ α (c.1 + 1) := by
        rw [← βm c.1]
        exact βmono _ hj
      have q := gauss_real_sideSet c.2 ((αge _).trans lo) (βmono c.1 j.le_succ) (hi.trans (αle _))
      have w : β c.1 (j + 1) - β c.1 j = p j * (α (c.1 + 1) - α c.1) := by
        change (α c.1 + s (j + 1) * _) - (α c.1 + s j * _) = _
        have a : s (j + 1) = s j + p j := Finset.sum_range_succ _ _
        rw [a]
        ring
      rw [hν, Measure.restrict_apply (mE _), inter, ← ENNReal.ofReal_toReal (measure_ne_top _ (sideSet _ _ _))]
      rw [← measureReal_def, q, w, ENNReal.ofReal_mul (p0 _), ← massD, measureReal_def,
        ENNReal.ofReal_toReal (Dtop c)]
    have inD : ∀ᵐ u ∂ν, u ∈ D c := ae_restrict_mem (mD c)
    refine Measure.ext fun A mA => ?_
    rw [Measure.map_apply mWs mA, Measure.smul_apply, smul_eq_mul]
    conv_rhs => rw [law]
    rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.mul_sum]
    have split : ν (Ws ⁻¹' A) = ∑ j ∈ Finset.range m, ν (Eset (c.1, j) ∩ Ws ⁻¹' A) := by
      have pd : (Finset.range m : Set ℕ).PairwiseDisjoint fun j => Eset (c.1, j) ∩ Ws ⁻¹' A := by
        intro a ha b hb ne
        refine Set.disjoint_left.2 fun u hu hu' => ne ?_
        have mem : ∀ j ∈ Finset.range m, (c.1, j) ∈ idx := fun j hj =>
          Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le k), hj⟩
        exact (Prod.mk.inj (disj _ (mem a ha) _ (mem b hb) u hu.1 hu'.1)).2
      rw [← measure_biUnion_finset pd fun j _ => (mE _).inter (mWs mA)]
      refine measure_congr ?_
      refine (inD.mono fun u hu => ?_).set_eq
      refine ⟨fun hA => ?_, fun h => ?_⟩
      · have a := mem_sideSet_abs hu
        rw [← β0 c.1, ← βm c.1] at a
        obtain ⟨j, hj, mj⟩ := exists_Ico_of_monotone a
        exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, mj, hA⟩
      · obtain ⟨j, -, x⟩ := mem_iUnion₂.1 h
        exact x.2
    rw [split]
    refine Finset.sum_congr rfl fun j hj => ?_
    have jm := Finset.mem_range.1 hj
    have mem : (c.1, j) ∈ idx := Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le k), hj⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ mA]
    by_cases hA : W j ∈ A
    · have e1 : Eset (c.1, j) ∩ Ws ⁻¹' A = Eset (c.1, j) := inter_eq_left.2 fun u hu => by
        change Ws u ∈ A
        rw [val _ mem u hu]
        exact hA
      rw [e1, piece j jm, indicator_of_mem hA, Pi.one_apply, mul_one, mul_comm]
    · have e1 : Eset (c.1, j) ∩ Ws ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun u hu => by
        have x : Ws u ∈ A := hu.2
        rw [val _ mem u hu.1] at x
        exact hA x
      rw [e1, measure_empty, indicator_of_notMem hA, mul_zero, mul_zero]
  -- the coupling
  set π : Measure (ℝ × ℝ) := ∑ c ∈ cells, ((gaussianReal 0 1) (D c))⁻¹ •
    ((gaussianReal 0 1).restrict (D c)).prod ((gaussianReal 0 1).restrict (D c)) with hπ
  have mmap : ∀ {X : Type} [MeasurableSpace X] (f : ℝ × ℝ → X), Measurable f →
      π.map f = ∑ c ∈ cells, ((gaussianReal 0 1) (D c))⁻¹ •
        (((gaussianReal 0 1).restrict (D c)).prod ((gaussianReal 0 1).restrict (D c))).map f := by
    intro X _ f mf
    refine Measure.ext fun A mA => ?_
    rw [Measure.map_apply mf mA, hπ, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_finsetSum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Measure.smul_apply, Measure.smul_apply, Measure.map_apply mf mA]
  have cancel : ∀ c ∈ cells, ∀ {X : Type} [MeasurableSpace X] (ν : Measure X),
      ((gaussianReal 0 1) (D c))⁻¹ • ((gaussianReal 0 1) (D c) • ν) = ν := fun c hc _ _ ν => by
      rw [smul_smul, ENNReal.inv_mul_cancel (Dpos c hc) (Dtop c), one_smul]
  have fstπ : π.map Prod.fst = gaussianReal 0 1 := by
    rw [mmap _ measurable_fst]
    conv_rhs => rw [← γsum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Measure.map_fst_prod, Measure.restrict_apply_univ, cancel c hc]
  have sndπ : π.map Prod.snd = gaussianReal 0 1 := by
    rw [mmap _ measurable_snd]
    conv_rhs => rw [← γsum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Measure.map_snd_prod, Measure.restrict_apply_univ, cancel c hc]
  have prodπ : π.map (fun z => (Ws z.1, z.2)) = μ.prod (gaussianReal 0 1) := by
    have mf : Measurable fun z : ℝ × ℝ => (Ws z.1, z.2) := (mWs.comp measurable_fst).prodMk measurable_snd
    rw [mmap _ mf]
    have each : ∀ c ∈ cells, ((gaussianReal 0 1) (D c))⁻¹ •
        (((gaussianReal 0 1).restrict (D c)).prod ((gaussianReal 0 1).restrict (D c))).map (fun z => (Ws z.1, z.2))
          = μ.prod ((gaussianReal 0 1).restrict (D c)) := by
      intro c hc
      have a : (fun z : ℝ × ℝ => (Ws z.1, z.2)) = Prod.map Ws id := rfl
      rw [a, ← Measure.map_prod_map _ _ mWs measurable_id, Measure.map_id, cellLaw c hc, Measure.prod_smul_left,
        cancel c hc]
    rw [Finset.sum_congr rfl each]
    conv_rhs => rw [← γsum]
    refine Measure.ext fun A mA => ?_
    rw [Measure.coe_finsetSum, Finset.sum_apply, Measure.prod_apply mA]
    simp only [Measure.prod_apply mA, Measure.coe_finsetSum, Finset.sum_apply]
    rw [lintegral_finsetSum _ fun c _ => measurable_measure_prodMk_left mA]
  -- centring
  have iWs : Integrable Ws (gaussianReal 0 1) :=
    (integrable_const K).mono' mWs.aestronglyMeasurable (.of_forall WsK)
  have cen : ∫ u, Ws u ∂gaussianReal 0 1 = 0 := by
    conv_lhs => rw [← γsum]
    rw [integral_finsetSum_measure fun c _ => iWs.restrict]
    refine Finset.sum_eq_zero fun c hc => ?_
    have i := integral_map (μ := (gaussianReal 0 1).restrict (D c)) mWs.aemeasurable (f := fun y => y)
      measurable_id.aestronglyMeasurable
    rw [← i, cellLaw c hc, integral_smul_measure, meanW, smul_zero]
  -- the distance
  have dist : ∫ z, (z.2 - z.1) ^ 2 ∂π ≤ δ ^ 2 := by
    set ν : ℕ × Bool → Measure (ℝ × ℝ) := fun c =>
      ((gaussianReal 0 1).restrict (D c)).prod ((gaussianReal 0 1).restrict (D c)) with hνd
    have iq : ∀ c, Integrable (fun z : ℝ × ℝ => z.1 ^ 2) (ν c) ∧ Integrable (fun z : ℝ × ℝ => z.2 ^ 2) (ν c) :=
      fun c => ⟨Integrable.comp_fst i2.restrict _, Integrable.comp_snd i2.restrict _⟩
    have idf : ∀ c, Integrable (fun z : ℝ × ℝ => (z.2 - z.1) ^ 2) (ν c) := fun c => by
      refine (((iq c).1.const_mul 2).add ((iq c).2.const_mul 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (z.2 - z.1) ^ 2 ≤ 2 * z.1 ^ 2 + 2 * z.2 ^ 2
      nlinarith [sq_nonneg (z.1 + z.2)]
    have ae2 : ∀ c, ∀ᵐ z ∂ν c, z.1 ∈ D c ∧ z.2 ∈ D c := fun c => by
      have a : ∀ᵐ z ∂ν c, z.1 ∈ D c := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (mD c))
      have b : ∀ᵐ z ∂ν c, z.2 ∈ D c := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (mD c))
      exact a.and b
    have one : ∀ c ∈ cells, ((gaussianReal 0 1).real (D c))⁻¹ * ∫ z, (z.2 - z.1) ^ 2 ∂ν c
        ≤ h ^ 2 * (gaussianReal 0 1).real (D c)
          + (if c.1 = N then 4 * ∫ x in D c, x ^ 2 ∂gaussianReal 0 1 else 0) := by
      intro c hc
      have mass : 0 < (gaussianReal 0 1).real (D c) := by
        rw [massD]
        exact sub_pos.2 (αlt _ (cellk c hc))
      have uni : (ν c).real univ = (gaussianReal 0 1).real (D c) ^ 2 := by
        rw [hνd]
        dsimp only
        rw [← univ_prod_univ, measureReal_prod_prod, measureReal_restrict_apply_univ, sq]
      have iq0 : 0 ≤ ∫ x in D c, x ^ 2 ∂gaussianReal 0 1 := integral_nonneg fun _ => sq_nonneg _
      rw [inv_mul_le_iff₀ mass]
      split_ifs with hk
      · have b : ∫ z, (z.2 - z.1) ^ 2 ∂ν c ≤ ∫ z, (2 * z.1 ^ 2 + 2 * z.2 ^ 2) ∂ν c :=
          integral_mono (idf c) (((iq c).1.const_mul 2).add ((iq c).2.const_mul 2)) fun z => by
            change (z.2 - z.1) ^ 2 ≤ 2 * z.1 ^ 2 + 2 * z.2 ^ 2
            nlinarith [sq_nonneg (z.1 + z.2)]
        have v : ∫ z, (2 * z.1 ^ 2 + 2 * z.2 ^ 2) ∂ν c
            = (gaussianReal 0 1).real (D c) * (4 * ∫ x in D c, x ^ 2 ∂gaussianReal 0 1) := by
          rw [integral_add ((iq c).1.const_mul 2) ((iq c).2.const_mul 2), integral_const_mul, integral_const_mul]
          have f1 : ∫ z, z.1 ^ 2 ∂ν c = (gaussianReal 0 1).real (D c) * ∫ x in D c, x ^ 2 ∂gaussianReal 0 1 := by
            rw [hνd]
            dsimp only
            rw [integral_fun_fst (fun x => x ^ 2), measureReal_restrict_apply_univ, smul_eq_mul]
          have f2 : ∫ z, z.2 ^ 2 ∂ν c = (gaussianReal 0 1).real (D c) * ∫ x in D c, x ^ 2 ∂gaussianReal 0 1 := by
            rw [hνd]
            dsimp only
            rw [integral_fun_snd (fun x => x ^ 2), measureReal_restrict_apply_univ, smul_eq_mul]
          rw [f1, f2]
          ring
        have nn : 0 ≤ (gaussianReal 0 1).real (D c) * (h ^ 2 * (gaussianReal 0 1).real (D c)) := by positivity
        rw [mul_add]
        linarith
      · have hk' : c.1 < N := lt_of_le_of_ne (cellk c hc) hk
        have inint : ∀ x ∈ D c, (c.1 : ℝ) * h ≤ |x| ∧ |x| ≤ ((c.1 : ℝ) + 1) * h := by
          intro x hx
          have a := mem_sideSet_abs hx
          have l : α c.1 = cdfG (c.1 * h) := ite_eq_left (cellk c hc)
          have r : α (c.1 + 1) = cdfG ((c.1 + 1 : ℕ) * h) := ite_eq_left hk'
          rw [l, r, Nat.cast_add, Nat.cast_one] at a
          exact ⟨strictMono_cdfG.le_iff_le.1 a.1, (strictMono_cdfG.lt_iff_lt.1 a.2).le⟩
        have sign : ∀ x ∈ D c, (c.2 = true → 0 ≤ x) ∧ (c.2 = false → x < 0) := by
          intro x hx
          change x ∈ sideSet c.2 _ _ at hx
          rcases hb : c.2 with _ | _
          · rw [hb] at hx
            exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => hx.1⟩
          · rw [hb] at hx
            exact ⟨fun _ => hx.1, fun h => absurd h.symm Bool.false_ne_true⟩
        have b : ∫ z, (z.2 - z.1) ^ 2 ∂ν c ≤ ∫ _, h ^ 2 ∂ν c := by
          refine integral_mono_ae (idf c) (integrable_const _) ((ae2 c).mono fun z hz => ?_)
          change (z.2 - z.1) ^ 2 ≤ h ^ 2
          have a := inint _ hz.1
          have b := inint _ hz.2
          refine sq_le_sq' ?_ ?_ <;>
          · rcases hb : c.2 with _ | _
            · have x := (sign _ hz.1).2 hb
              have y := (sign _ hz.2).2 hb
              rw [abs_of_neg x] at a
              rw [abs_of_neg y] at b
              linarith
            · have x := (sign _ hz.1).1 hb
              have y := (sign _ hz.2).1 hb
              rw [abs_of_nonneg x] at a
              rw [abs_of_nonneg y] at b
              linarith
        rw [integral_const, uni, smul_eq_mul] at b
        refine b.trans (le_of_eq ?_)
        ring
    have total : ∫ z, (z.2 - z.1) ^ 2 ∂π = ∑ c ∈ cells, ((gaussianReal 0 1).real (D c))⁻¹ * ∫ z, (z.2 - z.1) ^ 2 ∂ν c := by
      rw [hπ, integral_finsetSum_measure fun c hc => (idf c).smul_measure (ENNReal.inv_ne_top.2 (Dpos c hc))]
      exact Finset.sum_congr rfl fun c _ => by
        rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
    rw [total]
    refine (Finset.sum_le_sum one).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have mass : ∑ c ∈ cells, (gaussianReal 0 1).real (D c) = 1 := by
      have a : (∑ c ∈ cells, (gaussianReal 0 1).restrict (D c)).real univ = 1 := by
        rw [γsum, probReal_univ]
      rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
        ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)] at a
      refine (Finset.sum_congr rfl fun c _ => ?_).trans a
      rw [Measure.restrict_apply_univ, measureReal_def]
    have last : ∑ c ∈ cells, (if c.1 = N then 4 * ∫ x in D c, x ^ 2 ∂gaussianReal 0 1 else 0) ≤ δ ^ 2 / 2 := by
      have e1 : ∑ c ∈ cells, (if c.1 = N then 4 * ∫ x in D c, x ^ 2 ∂gaussianReal 0 1 else 0)
          = 4 * ((∫ x in D (N, true), x ^ 2 ∂gaussianReal 0 1) + ∫ x in D (N, false), x ^ 2 ∂gaussianReal 0 1) := by
        rw [hcells, Finset.sum_product, Finset.sum_range_succ]
        have z : ∑ k ∈ Finset.range N, ∑ b : Bool,
            (if (k, b).1 = N then 4 * ∫ x in D (k, b), x ^ 2 ∂gaussianReal 0 1 else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun b _ => ite_eq_right (Finset.mem_range.1 hk).ne
        rw [z, zero_add, Fintype.sum_bool]
        simp only [if_true]
        ring
      have sub2 : D (N, true) ∪ D (N, false) ⊆ {x : ℝ | (N : ℝ) * h ≤ |x|} := by
        intro x hx
        have a : cdfG |x| ∈ Ico (α N) (α (N + 1)) := by
          rcases hx with hx | hx
          exacts [mem_sideSet_abs hx, mem_sideSet_abs hx]
        have l : α N = cdfG (N * h) := ite_eq_left le_rfl
        rw [l] at a
        exact strictMono_cdfG.le_iff_le.1 a.1
      have dj : Disjoint (D (N, true)) (D (N, false)) :=
        Set.disjoint_left.2 fun x (a : 0 ≤ x ∧ _) (b : x < 0 ∧ _) => absurd a.1 (not_le.2 b.1)
      rw [e1, ← setIntegral_union dj (mD _) i2.integrableOn i2.integrableOn]
      have mono := setIntegral_mono_set (s := D (N, true) ∪ D (N, false)) (t := {x : ℝ | (N : ℝ) * h ≤ |x|})
        (i2.integrableOn) (.of_forall fun x => sq_nonneg x) (.of_forall sub2)
      linarith
    rw [mass, mul_one]
    have : h ^ 2 = δ ^ 2 / 4 := by
      rw [hh]
      ring
    nlinarith [sq_nonneg δ]
  refine ⟨Ws, mWs, fun u => ?_, cen, WsK, π, fstπ, sndπ, prodπ, ?_⟩
  · rw [hWs]
    simp only [hE, indicator, mem_preimage, abs_neg]
  · rw [Real.sqrt_le_left hδ.le]
    exact dist

end SGF.StartText
