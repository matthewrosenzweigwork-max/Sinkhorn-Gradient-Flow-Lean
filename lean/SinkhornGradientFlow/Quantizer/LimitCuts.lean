module
public import SinkhornGradientFlow.Quantizer.Lloyd

/-! # Limits of optimal partitions

Manuscript, lines 12691–12716: optimal partitions converge if the endpoints do, by compactness and uniqueness. The
target may vary, if the errors of the cells converge. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

theorem IsPartition.mem_Icc {a b : EReal} {N : ℕ} {x : ℕ → EReal} (h : IsPartition a b N x) {j : ℕ} (hj : j ≤ N) : a ≤ x j ∧ x j ≤ b := by
  constructor
  · induction j with
    | zero => exact h.1.ge
    | succ j ih => exact (ih (by omega)).trans (h.2.2 j hj)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h' (i : ℕ) (hi : i ≤ k) : x j ≤ x (j + i) := by
      induction i with
      | zero => exact le_rfl
      | succ i ih => exact (ih (by omega)).trans (h.2.2 (j + i) (by omega))
    exact (h' k le_rfl).trans h.2.1.le

/-- limits of optimal partitions, for a target that may vary -/
theorem tendsto_cuts_of_cellError {ι : Type*} {l : Filter ι} {p' : ι → Measure ℝ} {p : Measure ℝ}
    (hE : ∀ (g : Filter ι), g ≤ l → ∀ (u v : ι → EReal) (u₀ v₀ : EReal), Tendsto u g (𝓝 u₀) → Tendsto v g (𝓝 v₀) → (∀ᶠ i in g, u i ≤ v i) → u₀ ≤ v₀ →
      Tendsto (fun i => cellError (p' i) (u i) (v i)) g (𝓝 (cellError p u₀ v₀)))
    {a' b' : ι → EReal} {a b : EReal} (ha : Tendsto a' l (𝓝 a)) (hb : Tendsto b' l (𝓝 b)) (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {X : ι → ℕ → EReal} (hX : ∀ᶠ i in l, IsOptimalPartition (p' i) (a' i) (b' i) N (X i)) {x : ℕ → EReal}
    (huniq : ∀ y, IsOptimalPartition p a b N y → ∀ j ≤ N, y j = x j) : ∀ j ≤ N, Tendsto (fun i => X i j) l (𝓝 (x j)) := by
  intro j hj
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
  obtain ⟨Y, -, hY⟩ := isCompact_univ.ultrafilter_le_nhds (g.map X) (by simp)
  have hY1 : Tendsto X g (𝓝 Y) := hY
  have hY2 (k : ℕ) : Tendsto (fun i => X i k) g (𝓝 (Y k)) := ((continuous_apply k).tendsto Y).comp hY1
  have hX' : ∀ᶠ i in (g : Filter ι), IsOptimalPartition (p' i) (a' i) (b' i) N (X i) := hg hX
  have ha' := ha.mono_left hg
  have hb' := hb.mono_left hg
  have hlt : ∀ᶠ i in (g : Filter ι), a' i < b' i := by
    obtain ⟨c, h1, h2⟩ := exists_between hab
    filter_upwards [ha'.eventually (gt_mem_nhds h1), hb'.eventually (lt_mem_nhds h2)] with i k1 k2 using k1.trans k2
  have hPY : IsPartition a b N Y := by
    refine ⟨tendsto_nhds_unique (hY2 0) (ha'.congr' (hX'.mono fun i hi => hi.1.1.symm)),
      tendsto_nhds_unique (hY2 N) (hb'.congr' (hX'.mono fun i hi => hi.1.2.1.symm)), fun k hk => ?_⟩
    exact le_of_tendsto_of_tendsto (hY2 k) (hY2 (k + 1)) (hX'.mono fun i hi => hi.1.2.2 k hk)
  rw [← huniq Y ⟨hPY, fun y hy => ?_⟩ j hj]
  · exact hY2 j
  -- competitors on the nearby intervals
  let c (i : ι) (k : ℕ) : EReal := if k = 0 then a' i else if k = N then b' i else max (a' i) (min (y k) (b' i))
  have hc (k : ℕ) (hk : k ≤ N) : Tendsto (fun i => c i k) g (𝓝 (y k)) := by
    by_cases h0 : k = 0
    · subst h0; simpa only [c, ite_true, hy.1] using ha'
    by_cases h1 : k = N
    · subst h1; simpa only [c, ite_eq_right h0, ite_true, hy.2.1] using hb'
    · simp only [c, ite_eq_right h0, ite_eq_right h1]
      have := (ha'.max ((tendsto_const_nhds (x := y k)).min hb'))
      rwa [min_eq_left (hy.mem_Icc hk).2, max_eq_right (hy.mem_Icc hk).1] at this
  have hcP : ∀ᶠ i in (g : Filter ι), IsPartition (a' i) (b' i) N (c i) := by
    filter_upwards [hlt] with i hi
    refine ⟨by simp [c], by simp [c, Nat.one_le_iff_ne_zero.1 hN], fun k hk => ?_⟩
    have hk1 : k + 1 ≠ 0 := by omega
    have hkN : k ≠ N := by omega
    simp only [c, ite_eq_right hk1, ite_eq_right hkN]
    by_cases h0 : k = 0 <;> by_cases h1 : k + 1 = N <;> simp only [h0, h1, ite_true, ite_false]
    · subst h0; simpa [h1] using hi.le
    · subst h0; simp only [zero_add] at h1 ⊢; rw [ite_eq_right h1]; exact le_max_left _ _
    · exact max_le hi.le (min_le_right _ _)
    · exact max_le_max le_rfl (min_le_min (hy.2.2 k hk) le_rfl)
  have lim (z : ι → ℕ → EReal) (w : ℕ → EReal) (hz : ∀ k ≤ N, Tendsto (fun i => z i k) g (𝓝 (w k)))
      (hz' : ∀ᶠ i in (g : Filter ι), ∀ k < N, z i k ≤ z i (k + 1)) (hw : ∀ k < N, w k ≤ w (k + 1)) :
      Tendsto (fun i => ∑ k ∈ Finset.range N, cellError (p' i) (z i k) (z i (k + 1))) g (𝓝 (∑ k ∈ Finset.range N, cellError p (w k) (w (k + 1)))) := by
    refine tendsto_finsetSum _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact hE g hg _ _ _ _ (hz k hk.le) (hz (k + 1) hk) (hz'.mono fun i hi => hi k hk) (hw k hk)
  refine le_of_tendsto_of_tendsto (lim X Y (fun k _ => hY2 k) (hX'.mono fun i hi => hi.1.2.2) hPY.2.2)
    (lim c y hc (hcP.mono fun i hi => hi.2.2) hy.2.2) ?_
  filter_upwards [hX', hcP] with i h1 h2 using h1.2 _ h2

variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U)
include hp

/-- limits of optimal partitions for one target -/
theorem HasPotential.tendsto_cuts (hU : StrictConvexOn ℝ univ U) {ι : Type*} {l : Filter ι} {a' b' : ι → EReal} {a b : EReal}
    (ha : Tendsto a' l (𝓝 a)) (hb : Tendsto b' l (𝓝 b)) (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {X : ι → ℕ → EReal} (hX : ∀ᶠ i in l, IsOptimalPartition p.meas (a' i) (b' i) N (X i)) {x : ℕ → EReal}
    (hx : IsOptimalPartition p.meas a b N x) : ∀ j ≤ N, Tendsto (fun i => X i j) l (𝓝 (x j)) := by
  refine tendsto_cuts_of_cellError (p' := fun _ => p.meas) (fun g _ u v u₀ v₀ hu hv huv h => ?_) ha hb hab hN hX
    fun y hy => hp.lloyd_unique hU (hp.optimal_isLloyd hab hy) (hp.optimal_isLloyd hab hx)
  exact (hp.continuousOn_cellError (u₀, v₀) h).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu.prodMk_nhds hv, huv⟩)

end SGF
