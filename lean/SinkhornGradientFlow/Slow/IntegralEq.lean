module

public import SinkhornGradientFlow.Slow.Constraint
public import SinkhornGradientFlow.Slow.TimeMeas
public import SinkhornGradientFlow.Slow.Increments
public import SinkhornGradientFlow.Slow.ByParts
public import SinkhornGradientFlow.Slow.LabelDecay
public import SinkhornGradientFlow.Slow.Vertical
public import SinkhornGradientFlow.Slow.ProjectedIdentity

/-! # Proposition C.11: the integral equation for the last coordinate (l. 18056–18084) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

section run

variable {s : D.Selection} {cs Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T)

theorem Run.measH : Measurable (Function.uncurry fun u w => (R.st u).H w) := continuous_lastCoord.measurable.comp R.measX

theorem Run.measLast : Measurable (Function.uncurry fun u w => lastCoord ((R.st u).V w)) := continuous_lastCoord.measurable.comp R.measV

theorem Run.integral_one_add_v {b c K : ℝ} (hbc : b ≤ c) (hc : c ≤ b + 1) (h : ∫ u in b..c, (R.st u).v ^ 2 ≤ K) : ∫ u in b..c, (1 + (R.st u).v) ≤ 2 + |K| := by
  have i1 := intervalIntegrable_const (μ := volume) (a := b) (b := c) (c := (2 : ℝ))
  have h1 : ∫ u in b..c, (1 + (R.st u).v) ≤ ∫ u in b..c, (2 + (R.st u).v ^ 2) :=
    intervalIntegral.integral_mono_on hbc (intervalIntegrable_const.add (R.integrable_v b c)) (i1.add (R.integrable_v_sq b c)) fun u _ => by nlinarith [sq_nonneg ((R.st u).v - 1)]
  rw [intervalIntegral.integral_add i1 (R.integrable_v_sq b c), intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith [le_abs_self K]

/-- **l. 18056**: for almost every label the last coordinate moves by at most the integral of the speed bound -/
theorem Run.path {b c q I : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ T) (q0 : 0 ≤ q) (hV : ∀ u ∈ Icc b c, ∀ᵐ w ∂Λ.P, |lastCoord ((R.st u).V w)| ≤ q * (1 + (R.st u).v))
    (hI : ∫ u in b..c, (1 + (R.st u).v) ≤ I) : ∀ᵐ w ∂Λ.P, (∀ x ∈ Icc b c, ∀ y ∈ Icc x c, |(R.st y).H w - (R.st x).H w| ≤ ∫ u in x..y, q * (1 + (R.st u).v)) ∧
      ∀ u ∈ Icc b c, |(R.st u).H w| ≤ 2 * EndText.cutL Ccut t + q * I := by
  have iv : ∀ x y, IntervalIntegrable (fun u => q * (1 + (R.st u).v)) volume x y := fun x y => (intervalIntegrable_const.add (R.integrable_v x y)).const_mul q
  have hS : MeasurableSet {p : ℝ × Λ.Ω | |lastCoord ((R.st p.1).V p.2)| ≤ q * (1 + (R.st p.1).v)} :=
    measurableSet_le R.measLast.abs (((R.measurable_v.comp measurable_fst).const_add 1).const_mul q)
  filter_upwards [ae_swap_of hS hV, R.last_eqn hb hbc hc, (R.st b).last.sup] with w h1 h2 h3
  have key : ∀ x ∈ Icc b c, ∀ y ∈ Icc x c, |(R.st y).H w - (R.st x).H w| ≤ ∫ u in x..y, q * (1 + (R.st u).v) := fun x hx y hy => by
    have i1 : IntervalIntegrable (fun u => lastCoord ((R.st u).V w)) volume b x := h2.1.mono_set (by rw [uIcc_of_le hbc, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
    have i2 : IntervalIntegrable (fun u => lastCoord ((R.st u).V w)) volume b y := h2.1.mono_set (by rw [uIcc_of_le hbc, uIcc_of_le (hx.1.trans hy.1)]; exact Icc_subset_Icc_right hy.2)
    rw [h2.2 x hx, h2.2 y ⟨hx.1.trans hy.1, hy.2⟩, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left i2 i1]
    exact intervalIntegral.norm_integral_le_of_norm_le (f := fun u => lastCoord ((R.st u).V w)) hy.1 (h1.mono fun u hu hi => hu ⟨hx.1.trans hi.1.le, hi.2.trans hy.2⟩) (iv x y)
  refine ⟨key, fun u hu => ?_⟩
  have h4 := key b ⟨le_rfl, hbc⟩ u hu
  have h5 : ∫ v in b..u, q * (1 + (R.st v).v) ≤ q * I := by
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hI) q0
    exact intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 (.of_forall fun v => add_nonneg zero_le_one (R.st v).v_nonneg) (intervalIntegrable_const.add (R.integrable_v b c))
  have h6 : |(R.st b).H w| ≤ 2 * EndText.cutL Ccut t := h3
  calc |(R.st u).H w| = |(R.st b).H w + ((R.st u).H w - (R.st b).H w)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h6 (h4.trans h5))

end run

/-- the integrated identity at one label, from the bound for the remainder and the bounds of the parts -/
theorem assemble {ι : Type*} [Fintype ι] {L f B : ℝ → ℝ} {r y : ι → ℝ → ℝ} {b c P Q : ℝ} (hbc : b ≤ c) (mL : Measurable L) (mf : Measurable f) (iL : IntervalIntegrable L volume b c)
    (iB : IntervalIntegrable B volume b c) (hB : ∫ u in b..c, B u ≤ Q) (parts : ∀ γ, IntervalIntegrable (fun u => r γ u * y γ u) volume b c ∧ |∫ u in b..c, r γ u * y γ u| ≤ P)
    (h : ∀ᵐ u, u ∈ Icc b c → |L u - f u - ∑ γ, r γ u * y γ u| ≤ B u) :
    IntervalIntegrable f volume b c ∧ ∃ N R : ℝ, (∫ u in b..c, L u) - ∫ u in b..c, f u = N + R ∧ |N| ≤ Fintype.card ι * P ∧ |R| ≤ Q := by
  have iC : IntervalIntegrable (fun u => ∑ γ, r γ u * y γ u) volume b c := by
    have := IntervalIntegrable.sum (μ := volume) (a := b) (b := c) Finset.univ (f := fun γ u => r γ u * y γ u) fun γ _ => (parts γ).1
    simpa only [Finset.sum_fn] using this
  have ir : IntervalIntegrable (fun u => L u - f u - ∑ γ, r γ u * y γ u) volume b c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbc] at iB iC ⊢
    exact iB.mono' ((mL.sub mf).aestronglyMeasurable.sub iC.aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Ioc).2 (h.mono fun u hu hi => hu ⟨hi.1.le, hi.2⟩))
  have ef : f = fun u => L u - ∑ γ, r γ u * y γ u - (L u - f u - ∑ γ, r γ u * y γ u) := by
    funext u; ring
  refine ⟨by rw [ef]; exact (iL.sub iC).sub ir, ∫ u in b..c, ∑ γ, r γ u * y γ u, ∫ u in b..c, (L u - f u - ∑ γ, r γ u * y γ u), ?_, ?_, ?_⟩
  · conv_lhs => rw [ef]
    rw [intervalIntegral.integral_sub (iL.sub iC) ir, intervalIntegral.integral_sub iL iC]
    ring
  · rw [intervalIntegral.integral_finsetSum fun γ _ => (parts γ).1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun γ _ => (parts γ).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  · exact (intervalIntegral.norm_integral_le_of_norm_le (f := fun u => L u - f u - ∑ γ, r γ u * y γ u) hbc (h.mono fun u hu hi => hu ⟨hi.1.le, hi.2⟩) iB).trans hB

theorem integral_algebra {n K k q T I G N R : ℝ} (hN : |N| ≤ n * (q * T * (2 * K + k * (q * I)))) (hR : |R| ≤ G * (q * T) * I) :
    |N + R| ≤ (n * (q * (2 * K + k * (q * I))) + G * q * I) * T :=
  (abs_add_le _ _).trans ((add_le_add hN hR).trans (le_of_eq (by ring)))

/-- the estimate with explicit constants: `q` bounds the speed, `p` the columns -/
theorem Run.integral_eq {s : D.Selection} {cs : ℝ} (hcs : IsGramBound s cs) {Ccut t : ℝ} {Λ : D.Space} {T : ℝ} (R : Run s cs Ccut t Λ T) {b c q I p τ Cl : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ T)
    (q0 : 0 ≤ q) (τ0 : 0 ≤ τ) (L0 : 0 ≤ EndText.cutL Ccut t) (I0 : 0 ≤ I) (Cl1 : 1 ≤ Cl)
    (hl : ∀ (Λ : D.Space) (H H' : Λ.Ω → ℝ) (w : Λ.Ω) (B : ℝ), |H w| ≤ B → |H' w| ≤ B → ∀ α : Ix J e e', Finsupp.degree α ≤ 49 →
      |Λ.col H α w| ≤ Cl * (1 + B) ^ 48 ∧ |Λ.col H α w - Λ.col H' α w| ≤ Cl * (1 + B) ^ 48 * |H w - H' w|)
    (hp : p = Cl * (1 + (2 * EndText.cutL Ccut t + q * I)) ^ 48) (hI : ∫ u in b..c, (1 + (R.st u).v) ≤ I)
    (hV : ∀ u ∈ Icc b c, ∀ᵐ w ∂Λ.P, |lastCoord ((R.st u).V w)| ≤ q * (1 + (R.st u).v))
    (hE : ∀ u ∈ Icc b c, ∀ᵐ w ∂Λ.P, |(R.st u).err w| ≤ q * τ * (1 + (R.st u).v)) (hm : ∀ u ∈ Icc b c, ∀ γ, |Λ.m s (R.st u).H γ| ≤ q * τ) :
    ∀ᵐ w ∂Λ.P, ∀ y ∈ Icc b c, IntervalIntegrable (fun u => Λ.f s (R.st u).H w) volume b y ∧ |(R.st y).H w - (R.st b).H w - ∫ u in b..y, Λ.f s (R.st u).H w| ≤
      (Fintype.card s.idxR * (q * (2 * (Fintype.card s.idxR * (cs⁻¹ * p)) +
        Fintype.card s.idxR * (Fintype.card s.idxR * (Fintype.card s.idxR * (2 * p ^ 2 * cs⁻¹)) * cs⁻¹ * p + cs⁻¹ * p) * (q * I))) +
        (1 + Fintype.card s.idxR * (Fintype.card s.idxR * p * cs⁻¹ * p)) * q * I) * τ := by
  classical
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have c0 : 0 < cs := hcs.1
  have c1 := inv_nonneg.2 c0.le
  have P := R.path hb hbc hc q0 hV hI
  have mL : ∀ u, MemLp (R.st u).H 400 Λ.P := fun u => (R.st u).last.memLp
  have hG : ∀ u, ∀ b : s.idxR → ℝ, cs * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s (R.st u).H b w ^ 2 ∂Λ.P := fun u => (R.st u).last.gram
  have iv : ∀ x y, IntervalIntegrable (fun u => q * (1 + (R.st u).v)) volume x y := fun x y => (intervalIntegrable_const.add (R.integrable_v x y)).const_mul q
  have v0 : ∀ u, 0 ≤ q * (1 + (R.st u).v) := fun u => mul_nonneg q0 (add_nonneg zero_le_one (R.st u).v_nonneg)
  have cols : ∀ w, ((∀ x ∈ Icc b c, ∀ y ∈ Icc x c, |(R.st y).H w - (R.st x).H w| ≤ ∫ u in x..y, q * (1 + (R.st u).v)) ∧ ∀ u ∈ Icc b c, |(R.st u).H w| ≤ 2 * EndText.cutL Ccut t + q * I) →
      ∀ x ∈ Icc b c, ∀ y ∈ Icc x c, ∀ γ : s.idxR, |Λ.col (R.st y).H γ w| ≤ p ∧ |Λ.col (R.st x).H γ w| ≤ p ∧
        |Λ.col (R.st y).H γ w - Λ.col (R.st x).H γ w| ≤ p * ∫ u in x..y, q * (1 + (R.st u).v) := fun w hw x hx y hy γ => by
    have b1 := hw.2 x hx
    have b2 := hw.2 y ⟨hx.1.trans hy.1, hy.2⟩
    have a1 := hl Λ _ _ w _ b2 b1 γ (degree_of_idxR s γ)
    have a2 := hl Λ _ _ w _ b1 b2 γ (degree_of_idxR s γ)
    rw [← hp] at a1 a2
    exact ⟨a1.1, a2.1, a1.2.trans (mul_le_mul_of_nonneg_left (hw.1 x hx y hy) p0)⟩
  set y : ℝ → s.idxR → ℝ := fun u => Λ.colAdj s (R.st u).H fun w => lastCoord ((R.st u).V w) with hy
  have my : ∀ γ, Measurable fun u => y u γ := Λ.meas_colAdj s R.measH R.measLast
  set z : ℝ → s.idxR → ℝ := fun u => (Λ.gram s (R.st u).H)⁻¹.mulVec (y u) with hz
  have mz : ∀ γ, Measurable fun u => z u γ := Λ.meas_solve s R.measH my
  set g : ℝ := 1 + Fintype.card s.idxR * (Fintype.card s.idxR * p * cs⁻¹ * p) with hg
  have res : ∀ u ∈ Icc b c, ∀ᵐ w ∂Λ.P, |lastCoord ((R.st u).V w) - Λ.f s (R.st u).H w - Λ.colMap s (R.st u).H (z u) w| ≤ g * (q * τ) * (1 + (R.st u).v) := fun u hu => by
    have q1 : 0 ≤ q * τ * (1 + (R.st u).v) := mul_nonneg (mul_nonneg q0 τ0) (add_nonneg zero_le_one (R.st u).v_nonneg)
    filter_upwards [projected_identity s hcs (R.st u), hE u hu, Λ.abs_proj_le s (mL u) c0 (hG u) p0 q1 (P.mono fun w hw γ => (cols w hw u hu u ⟨le_rfl, hu.2⟩ γ).1) (hE u hu)] with w h1 h2 h3
    have e1 : lastCoord ((R.st u).V w) - Λ.f s (R.st u).H w - Λ.colMap s (R.st u).H (z u) w = (R.st u).err w - Λ.proj s (R.st u).H (R.st u).err w := by
      rw [hz, hy]; linear_combination h1
    rw [e1, hg]
    refine (abs_sub _ _).trans ((add_le_add h2 h3).trans (le_of_eq (by ring)))
  have sw := Λ.swap_proj s R.measH mL R.measLast mz ((R.measurable_v.const_add 1).const_mul (g * (q * τ))) res
  filter_upwards [P, sw, R.last_eqn hb hbc hc] with w hw h1 h2
  set k : ℝ := Fintype.card s.idxR * (Fintype.card s.idxR * (Fintype.card s.idxR * (2 * p ^ 2 * cs⁻¹)) * cs⁻¹ * p + cs⁻¹ * p) with hk
  have k0 : 0 ≤ k := by positivity
  have row : ∀ x ∈ Icc b c, ∀ y ∈ Icc x c, ∀ γ : s.idxR, |Λ.row s (R.st y).H γ w| ≤ Fintype.card s.idxR * (cs⁻¹ * p) ∧
      |Λ.row s (R.st y).H γ w - Λ.row s (R.st x).H γ w| ≤ ∫ u in x..y, k * (q * (1 + (R.st u).v)) := fun x hx y hy γ => by
    rw [intervalIntegral.integral_const_mul]
    exact Λ.row_lip s (mL y) (mL x) c0 (hG y) (hG x) p0 (intervalIntegral.integral_nonneg hy.1 fun u _ => v0 u) (P.mono fun w hw => cols w hw x hx y hy) γ w (cols w hw x hx y hy)
  intro x hx
  have hI' : ∫ u in b..x, (1 + (R.st u).v) ≤ I :=
    (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 (.of_forall fun v => add_nonneg zero_le_one (R.st v).v_nonneg) (intervalIntegrable_const.add (R.integrable_v b c))).trans hI
  have parts : ∀ γ : s.idxR, IntervalIntegrable (fun u => Λ.row s (R.st u).H γ w * y u γ) volume b x ∧
      |∫ u in b..x, Λ.row s (R.st u).H γ w * y u γ| ≤ q * τ * (2 * (Fintype.card s.idxR * (cs⁻¹ * p)) + ∫ v in b..x, k * (q * (1 + (R.st v).v))) := fun γ =>
    by_parts (N := fun u => Λ.row s (R.st u).H γ w) (m := fun u => Λ.m s (R.st u).H γ) hx.1 ((iv b x).const_mul k) (fun u => mul_nonneg k0 (v0 u)) (R.constraint hb hx.1 (hx.2.trans hc) γ).1
      (fun u hu => eq_add_of_sub_eq' (R.constraint hb hu.1 ((hu.2.trans hx.2).trans hc) γ).2) (fun u hu => hm u ⟨hu.1, hu.2.trans hx.2⟩ γ)
      (fun u hu => (row u ⟨hu.1, hu.2.trans hx.2⟩ u ⟨le_rfl, hu.2.trans hx.2⟩ γ).1) fun x' hx' y hy => (row x' ⟨hx'.1, hx'.2.trans hx.2⟩ y ⟨hy.1, hy.2.trans hx.2⟩ γ).2
  have eC : ∀ u, Λ.colMap s (R.st u).H (z u) w = ∑ γ, Λ.row s (R.st u).H γ w * y u γ := fun u => Λ.colMap_solve s _ _ _
  simp only [eC] at h1
  have b1 : ∫ v in b..x, k * (q * (1 + (R.st v).v)) ≤ k * (q * I) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI' q0) k0
  have iG : IntervalIntegrable (fun u => g * (q * τ) * (1 + (R.st u).v)) volume b x := (intervalIntegrable_const.add (R.integrable_v b x)).const_mul _
  have bG : ∫ u in b..x, g * (q * τ) * (1 + (R.st u).v) ≤ g * (q * τ) * I := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI' (by positivity)
  have iL : IntervalIntegrable (fun u => lastCoord ((R.st u).V w)) volume b x := h2.1.mono_set (by rw [uIcc_of_le hbc, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  obtain ⟨i1, N, W, e1, b2, b3⟩ := assemble (L := fun u => lastCoord ((R.st u).V w)) (f := fun u => Λ.f s (R.st u).H w) (r := fun γ u => Λ.row s (R.st u).H γ w) (y := fun γ u => y u γ) hx.1
    (R.measLast.comp measurable_prodMk_right) (Λ.meas_f s R.measH mL w) iL iG bG (fun γ => ⟨(parts γ).1, (parts γ).2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl b1) (mul_nonneg q0 τ0))⟩)
    (h1.mono fun u hu hi => hu ⟨hi.1, hi.2.trans hx.2⟩)
  refine ⟨i1, ?_⟩
  rw [h2.2 x hx, add_sub_cancel_left, e1]
  exact integral_algebra b2 b3

theorem poly_pl {Ccut : ℝ} {p q : ℝ → ℝ} (hp : Pl Ccut p) (hq : Pl Ccut q) (n c I : ℝ) :
    Pl Ccut fun t => n * (q t * (2 * (n * (c * p t)) + n * (n * (n * (2 * p t ^ 2 * c)) * c * p t + c * p t) * (q t * I))) + (1 + n * (n * p t * c * p t)) * q t * I := by
  repeat' first | assumption | exact Pl.const _ | apply Pl.mul | apply Pl.add

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- the integral equation for all times of an interval of length at most one -/
theorem integral_equation_all : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T), ∀ b c, 0 ≤ b → b ≤ c → c ≤ T → c ≤ b + 1 → ∀ᵐ w ∂Λ.P, ∀ y ∈ Icc b c,
      IntervalIntegrable (fun u => Λ.f s (R.st u).H w) volume b y ∧
      |(R.st y).H w - (R.st b).H w - ∫ u in b..y, Λ.f s (R.st u).H w| ≤ cP Ccut t C * t ^ (1 / 2 : ℝ) := by
  obtain ⟨Cc, h0⟩ := speed s hcs
  obtain ⟨Cc', h0'⟩ := block_confined s hcs
  refine ⟨max Cc (max Cc' 1), fun Ccut hC => ?_⟩
  have C0 : 0 < Ccut := one_pos.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans hC))
  obtain ⟨K₀, K, t₁, t10, h1⟩ := h0 Ccut ((le_max_left _ _).trans hC)
  obtain ⟨C₂, t₂, t20, h2⟩ := h0' Ccut ((le_max_left _ _).trans ((le_max_right _ _).trans hC))
  have pa : ∀ C, Pl Ccut fun t => |cP Ccut t C| := fun C => (Pl.self C).mono fun t _ => (abs_abs _).le
  obtain ⟨C₂', -, hP⟩ : Pl Ccut fun t => 1 + |cP Ccut t C₂| := (Pl.const _).add (pa C₂)
  obtain ⟨C₃, t₃, t30, h3⟩ := vertical s hcs Ccut K₀ C₂'
  obtain ⟨C₄, -, h4⟩ := common_factor [C₃]
  obtain ⟨Cl, Cl1, hl⟩ := exists_col_lip D
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, ∀ t, p t = Cl * (1 + (2 * EndText.cutL Ccut t + cP Ccut t C₄ * (2 + |K|))) ^ 48 := ⟨_, fun _ => rfl⟩
  have hp1 : Pl Ccut p := by
    rw [funext hp]; pl
  obtain ⟨C, -, hF⟩ := poly_pl hp1 (Pl.self C₄) (Fintype.card s.idxR) cs⁻¹ (2 + |K|)
  obtain ⟨t₄, t40, t41, h5⟩ := cut_large C0 0
  refine ⟨C, min (min t₁ t₂) (min t₃ t₄), lt_min (lt_min t10 t20) (lt_min t30 t40), fun t ht ht₁ Λ T R b c hb hbc hc hc1 => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at ht
  obtain ⟨t0, ⟨g1, g2⟩, g3, g4⟩ := ht
  have hL := h5 t ⟨t0, g4⟩
  have t1 : t ≤ 1 := (g4.trans_le t41).le
  obtain ⟨q1, hq⟩ := h4 Ccut t hL
  have hq := (hq C₃ (List.mem_singleton.2 rfl)).1
  have τ0 : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg t0.le _
  have t9 : 0 ≤ t ^ (9 / 2 : ℝ) := Real.rpow_nonneg t0.le _
  obtain ⟨r1, r2⟩ := h1 t ⟨t0, g1⟩ ht₁ Λ T R
  have vert := fun u (hu : u ∈ Icc b c) => h3 t ⟨t0, g3⟩ ht₁ Λ (R.st u) (r1 u ⟨hb.trans hu.1, hu.2.trans hc⟩) (by
    filter_upwards [(h2 t ⟨t0, g2⟩ ht₁ Λ T R).2 u ⟨hb.trans hu.1, hu.2.trans hc⟩] with w hw
    refine hw.trans ?_
    have a1 : t ^ 26 ≤ t ^ (9 / 2 : ℝ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge t0 t1 (by norm_num)
    have a2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hP t hL)) t9
    have a3 := mul_le_mul_of_nonneg_right (le_abs_self (cP Ccut t C₂)) t9
    dsimp only at a2
    linarith)
  have w0 : ∀ u, 0 ≤ 1 + (R.st u).v := fun u => add_nonneg zero_le_one (R.st u).v_nonneg
  have key := R.integral_eq hcs (q := cP Ccut t C₄) (I := 2 + |K|) hb hbc hc (by linarith) τ0 hL (by positivity) Cl1 hl (hp t) (R.integral_one_add_v hbc hc1 (r2 b c hb hbc hc hc1))
    (fun u hu => (vert u hu).2.2.1.mono fun w hw => hw.trans (mul_le_mul_of_nonneg_right hq (w0 u)))
    (fun u hu => (vert u hu).1.mono fun w hw => hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq τ0) (w0 u)))
    fun u hu γ => ((vert u hu).2.2.2 γ).trans (mul_le_mul_of_nonneg_right hq τ0)
  exact key.mono fun w hw y hy => ⟨(hw y hy).1, (hw y hy).2.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hF t hL)) τ0)⟩

/-- **l. 18056–18084, (ng:eq:integral)** -/
theorem integral_equation : ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (T : ℝ)
    (R : Run s cs Ccut t Λ T), ∀ b c, 0 ≤ b → b ≤ c → c ≤ T → c ≤ b + 1 → ∀ᵐ w ∂Λ.P,
      IntervalIntegrable (fun u => Λ.f s (R.st u).H w) volume b c ∧
      |(R.st c).H w - (R.st b).H w - ∫ u in b..c, Λ.f s (R.st u).H w| ≤ cP Ccut t C * t ^ (1 / 2 : ℝ) := by
  obtain ⟨Cc, h0⟩ := integral_equation_all s hcs
  refine ⟨Cc, fun Ccut hC => ?_⟩
  obtain ⟨C, t₀, t00, h1⟩ := h0 Ccut hC
  exact ⟨C, t₀, t00, fun t ht ht₁ Λ T R b c hb hbc hc hc1 => (h1 t ht ht₁ Λ T R b c hb hbc hc hc1).mono fun w hw => hw c ⟨hbc, le_rfl⟩⟩

end SGF.SlowText.Data
