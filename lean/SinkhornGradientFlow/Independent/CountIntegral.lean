module
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-! # Integrals against two measures whose distribution functions differ by at most one

For N247, `tilted_tail` (manuscript l. 11576–11589): the integration by parts against `F_τ` -/

public section
open MeasureTheory Set
open scoped ENNReal
namespace SGF.BridgeText

/-- the difference of the two measures lies in `[0, 1]` on every upper set -/
theorem upperSet_diff {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : ∀ r, 0 ≤ ν.real (Iic r) - μ.real (Iic r) ∧ ν.real (Iic r) - μ.real (Iic r) ≤ 1)
    (T : ν.real univ = μ.real univ + 1) {U : Set ℝ} (hU : IsUpperSet U) :
    MeasurableSet U ∧ 0 ≤ ν.real U - μ.real U ∧ ν.real U - μ.real U ≤ 1 := by
  have Ioi' (a : ℝ) : 0 ≤ ν.real (Ioi a) - μ.real (Ioi a) ∧ ν.real (Ioi a) - μ.real (Ioi a) ≤ 1 := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_compl measurableSet_Iic, T]
    have := F a
    constructor <;> linarith
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp
  by_cases bb : BddBelow U
  swap
  · have : U = univ := eq_univ_of_forall fun x => by
      obtain ⟨y, hy, lt⟩ := not_bddBelow_iff.1 bb x
      exact hU lt.le hy
    subst this
    refine ⟨.univ, ?_, ?_⟩ <;> rw [T] <;> linarith
  set a := sInf U with ha
  have sub : Ioi a ⊆ U := fun x hx => by
    obtain ⟨y, hy, lt⟩ := exists_lt_of_csInf_lt ne hx
    exact hU lt.le hy
  have sup : U ⊆ Ici a := fun x hx => csInf_le bb hx
  by_cases m : a ∈ U
  swap
  · have : U = Ioi a := Subset.antisymm (fun x hx => lt_of_le_of_ne (sup hx) fun e => m (e ▸ hx)) sub
    rw [this]
    exact ⟨measurableSet_Ioi, Ioi' a⟩
  have : U = Ici a := Subset.antisymm sup fun x hx => hU hx m
  rw [this]
  refine ⟨measurableSet_Ici, ?_⟩
  have anti : Antitone fun n : ℕ => Ioi (a - 1 / (n + 1)) := fun i j ij => Ioi_subset_Ioi (by
    have : (1 : ℝ) / (j + 1) ≤ 1 / (i + 1) := Nat.one_div_le_one_div ij
    linarith)
  have inter : ⋂ n : ℕ, Ioi (a - 1 / (n + 1)) = Ici a := by
    ext x
    simp only [mem_iInter, mem_Ioi, mem_Ici]
    constructor
    · intro h
      by_contra c
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 c))
      have := h n
      linarith
    · intro h n
      have : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
      linarith
  have lim (κ : Measure ℝ) [IsFiniteMeasure κ] :
      Filter.Tendsto (fun n : ℕ => κ.real (Ioi (a - 1 / (n + 1)))) Filter.atTop (nhds (κ.real (Ici a))) := by
    have h := tendsto_measure_iInter_atTop (μ := κ) (fun n : ℕ => (measurableSet_Ioi (a := a - 1 / ((n : ℝ) + 1))).nullMeasurableSet)
      anti ⟨0, measure_ne_top _ _⟩
    rw [inter] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have h := (lim ν).sub (lim μ)
  exact ⟨ge_of_tendsto' h fun n => (Ioi' _).1, le_of_tendsto' h fun n => (Ioi' _).2⟩

/-- a bounded monotone function -/
theorem monotone_diff {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : ∀ r, 0 ≤ ν.real (Iic r) - μ.real (Iic r) ∧ ν.real (Iic r) - μ.real (Iic r) ≤ 1)
    (T : ν.real univ = μ.real univ + 1) {g : ℝ → ℝ} (hg : Monotone g) {m M : ℝ} (lo : ∀ x, m ≤ g x)
    (hi : ∀ x, g x ≤ M) :
    Integrable g μ ∧ Integrable g ν ∧ m ≤ (∫ x, g x ∂ν) - (∫ x, g x ∂μ) ∧ (∫ x, g x ∂ν) - (∫ x, g x ∂μ) ≤ M := by
  have mM : m ≤ M := (lo 0).trans (hi 0)
  have int (κ : Measure ℝ) [IsFiniteMeasure κ] : Integrable g κ := by
    refine Integrable.of_bound hg.measurable.aestronglyMeasurable (max |m| |M|) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le m).trans (lo x)),
      (hi x).trans ((le_abs_self M).trans (le_max_right _ _))⟩
  set h : ℝ → ℝ := fun x => g x - m with hh
  have upper (t : ℝ) : IsUpperSet {x | t < h x} := fun x y xy (hx : t < g x - m) =>
    show t < g y - m from hx.trans_le (sub_le_sub_right (hg xy) m)
  set f : Measure ℝ → ℝ → ℝ := fun κ t => κ.real {x | t < h x} with hf
  have empty (κ : Measure ℝ) (t : ℝ) (ht : M - m < t) : f κ t = 0 := by
    have : {x | t < h x} = ∅ := eq_empty_of_forall_notMem fun x (hx : t < g x - m) => by
      have := hi x
      linarith
    simp only [hf, this, measureReal_empty]
  have layer (κ : Measure ℝ) [IsFiniteMeasure κ] :
      (∫ x, g x ∂κ) = (∫ t in Ioc 0 (M - m), f κ t) + m * κ.real univ ∧ IntegrableOn (f κ) (Ioc 0 (M - m)) := by
    have ih : Integrable h κ := (int κ).sub (integrable_const m)
    have nn : 0 ≤ᵐ[κ] h := .of_forall fun x => sub_nonneg.2 (lo x)
    have lc := ih.integral_eq_integral_meas_lt nn
    have cut : ∫ t in Ioi 0, f κ t = ∫ t in Ioc 0 (M - m), f κ t := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self fun t ht => ?_
      exact empty κ t (lt_of_not_ge fun c => ht.2 ⟨ht.1, c⟩)
    have e : ∫ x, h x ∂κ = (∫ x, g x ∂κ) - m * κ.real univ := by
      rw [hh, integral_sub (int κ) (integrable_const m), integral_const, smul_eq_mul, mul_comm]
    have anti : Antitone (f κ) := fun a b ab =>
      measureReal_mono (fun x (hx : b < h x) => show a < h x from ab.trans_lt hx)
    refine ⟨?_, ?_⟩
    · change ∫ x, h x ∂κ = ∫ t in Ioi 0, f κ t at lc
      rw [cut, e] at lc
      linarith
    · refine IntegrableOn.of_bound measure_Ioc_lt_top anti.measurable.aestronglyMeasurable (κ.real univ)
        (.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
  obtain ⟨eμ, iμ⟩ := layer μ
  obtain ⟨eν, iν⟩ := layer ν
  have d : (∫ x, g x ∂ν) - (∫ x, g x ∂μ) = (∫ t in Ioc 0 (M - m), (f ν t - f μ t)) + m := by
    rw [integral_sub iν iμ, eμ, eν, T]
    ring
  have b (t : ℝ) : 0 ≤ f ν t - f μ t ∧ f ν t - f μ t ≤ 1 := (upperSet_diff F T (upper t)).2
  have lower : 0 ≤ ∫ t in Ioc 0 (M - m), (f ν t - f μ t) := integral_nonneg fun t => (b t).1
  have upp : ∫ t in Ioc 0 (M - m), (f ν t - f μ t) ≤ M - m := by
    refine (integral_mono (iν.sub iμ) (integrable_const (1 : ℝ)) fun t => (b t).2).trans_eq ?_
    rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (sub_nonneg.2 mM), smul_eq_mul,
      mul_one, sub_zero]
  exact ⟨int μ, int ν, by linarith, by linarith⟩

/-- **l. 11576-11589**: the integration by parts, for the extension of `D` by its endpoint values -/
theorem clamp_diff {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : ∀ r, 0 ≤ ν.real (Iic r) - μ.real (Iic r) ∧ ν.real (Iic r) - μ.real (Iic r) ≤ 1)
    (T : ν.real univ = μ.real univ + 1) {D : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (bv : BoundedVariationOn D (Icc (-R) R)) :
    Integrable (fun x => D (max (-R) (min R x))) μ ∧ Integrable (fun x => D (max (-R) (min R x))) ν ∧
      |(∫ x, D (max (-R) (min R x)) ∂ν) - (∫ x, D (max (-R) (min R x)) ∂μ)| ≤
        2 * (eVariationOn D (Icc (-R) R)).toReal + |D 0| := by
  set S : Set ℝ := Icc (-R) R with hS
  set c : ℝ → ℝ := fun x => max (-R) (min R x) with hc
  set V := (eVariationOn D S).toReal with hV
  have mR : -R ≤ R := by linarith
  have left : -R ∈ S := ⟨le_rfl, mR⟩
  have right : R ∈ S := ⟨mR, le_rfl⟩
  have zero : (0 : ℝ) ∈ S := ⟨by linarith, hR⟩
  have cS (x : ℝ) : c x ∈ S := ⟨le_max_left _ _, max_le mR (min_le_left _ _)⟩
  have cm : Monotone c := fun a b ab => max_le_max le_rfl (min_le_min le_rfl ab)
  have lb := bv.locallyBoundedVariationOn
  set p : ℝ → ℝ := variationOnFromTo D S (-R) with hp
  set P : ℝ → ℝ := fun x => p (c x) with hP
  set Q : ℝ → ℝ := fun x => p (c x) - D (c x) with hQ
  have pm : MonotoneOn p S := variationOnFromTo.monotoneOn lb left
  have qm : MonotoneOn (p - D) S := variationOnFromTo.sub_self_monotoneOn lb left
  have Pm : Monotone P := fun a b ab => pm (cS a) (cS b) (cm ab)
  have Qm : Monotone Q := fun a b ab => qm (cS a) (cS b) (cm ab)
  have p0 : p (-R) = 0 := variationOnFromTo.self D S (-R)
  have p1 : p R = V := by
    rw [hp, variationOnFromTo.eq_of_le D S mR, inter_self]
  have Pb (x : ℝ) : 0 ≤ P x ∧ P x ≤ V :=
    ⟨p0 ▸ pm left (cS x) (cS x).1, p1 ▸ pm (cS x) right (cS x).2⟩
  have Qb (x : ℝ) : -D (-R) ≤ Q x ∧ Q x ≤ V - D R := by
    refine ⟨?_, ?_⟩
    · have h : p (-R) - D (-R) ≤ p (c x) - D (c x) := qm left (cS x) (cS x).1
      rw [p0, zero_sub] at h
      exact h
    · have h : p (c x) - D (c x) ≤ p R - D R := qm (cS x) right (cS x).2
      rw [p1] at h
      exact h
  obtain ⟨Pμ, Pν, P1, P2⟩ := monotone_diff F T Pm (fun x => (Pb x).1) (fun x => (Pb x).2)
  obtain ⟨Qμ, Qν, Q1, Q2⟩ := monotone_diff F T Qm (fun x => (Qb x).1) (fun x => (Qb x).2)
  have e : (fun x => D (c x)) = fun x => P x - Q x := by
    funext x
    simp only [hP, hQ]
    ring
  change Integrable (fun x => D (c x)) μ ∧ Integrable (fun x => D (c x)) ν ∧
    |(∫ x, D (c x) ∂ν) - (∫ x, D (c x) ∂μ)| ≤ 2 * V + |D 0|
  rw [e]
  refine ⟨Pμ.sub Qμ, Pν.sub Qν, ?_⟩
  rw [integral_sub Pν Qν, integral_sub Pμ Qμ]
  have d (x : ℝ) (hx : x ∈ S) : |D x| ≤ |D 0| + V := by
    have h := bv.dist_le hx zero
    rw [Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub (D x) (D 0)
    linarith
  have a := abs_le.1 (d R right)
  have b := abs_le.1 (d (-R) left)
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

end SGF.BridgeText
