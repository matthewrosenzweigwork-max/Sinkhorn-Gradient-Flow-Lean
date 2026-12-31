module

public import Mathlib

/-! # Lemma `ng:lem:transfer-rows` (line 15378), the comparison at one label (lines 15452 to 15510)

Two laws with densities `ρ₁`, `ρ₂` on one probability space, two positions of the target and two points. The tilted
means are Hölder continuous of exponent one half in the distance of the data. -/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace SGF.Transfer

/-- Cauchy–Schwarz with explicit bounds -/
lemma integral_mul_le_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ} {A B : ℝ}
    (A0 : 0 < A) (B0 : 0 < B) (ab : Integrable (fun x => a x * b x) μ) (ha : Integrable (fun x => a x ^ 2) μ)
    (hb : Integrable (fun x => b x ^ 2) μ) (Ia : ∫ x, a x ^ 2 ∂μ ≤ A ^ 2) (Ib : ∫ x, b x ^ 2 ∂μ ≤ B ^ 2) :
    ∫ x, a x * b x ∂μ ≤ A * B := by
  have h : ∀ x, a x * b x ≤ (B / A) / 2 * a x ^ 2 + (A / B) / 2 * b x ^ 2 := by
    intro x
    have s := sq_nonneg (B * a x - A * b x)
    have e : (B / A) / 2 * a x ^ 2 + (A / B) / 2 * b x ^ 2 - a x * b x = (B * a x - A * b x) ^ 2 / (2 * A * B) := by
      field_simp
      ring
    have : 0 ≤ (B * a x - A * b x) ^ 2 / (2 * A * B) := by positivity
    linarith
  have i2 : Integrable (fun x => (B / A) / 2 * a x ^ 2 + (A / B) / 2 * b x ^ 2) μ :=
    (ha.const_mul _).add (hb.const_mul _)
  refine (integral_mono ab i2 h).trans ?_
  rw [integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left Ia (show (0 : ℝ) ≤ (B / A) / 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left Ib (show (0 : ℝ) ≤ (A / B) / 2 by positivity)
  refine (add_le_add h1 h2).trans_eq ?_
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the data of one side: a density and a position of the target with an exponential moment -/
structure Side (P : Measure Ω) (V : Type) [NormedAddCommGroup V] [MeasurableSpace V] (Lam A : ℝ) where
  ρ : Ω → ℝ
  Y : Ω → V
  mρ : Measurable ρ
  mY : Measurable Y
  nonneg : ∀ v, 0 ≤ ρ v
  int : Integrable ρ P
  mass : ∫ v, ρ v ∂P = 1
  expInt : Integrable (fun v => Real.exp (Lam * ‖Y v‖) * ρ v) P
  expLe : ∫ v, Real.exp (Lam * ‖Y v‖) * ρ v ∂P ≤ A

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Lam A : ℝ}

namespace Side

variable (s : Side P V Lam A)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- what is dominated by the exponential is integrable against the density -/
lemma dom {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {h : Ω → G} (mh : AEStronglyMeasurable h P)
    {l : ℝ} (hl : l ≤ Lam) (bd : ∀ v, ‖h v‖ ≤ Real.exp (l * ‖s.Y v‖)) :
    Integrable (fun v => s.ρ v • h v) P ∧ ‖∫ v, s.ρ v • h v ∂P‖ ≤ A ∧
      Integrable (fun v => s.ρ v * ‖h v‖) P ∧ ∫ v, s.ρ v * ‖h v‖ ∂P ≤ A := by
  have le : ∀ v, s.ρ v * ‖h v‖ ≤ Real.exp (Lam * ‖s.Y v‖) * s.ρ v := by
    intro v
    rw [mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ((bd v).trans (Real.exp_le_exp.2 ?_)) (s.nonneg v)
    exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)
  have i1 : Integrable (fun v => s.ρ v * ‖h v‖) P := by
    refine s.expInt.mono' (s.mρ.aestronglyMeasurable.mul mh.norm) (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (s.nonneg v) (norm_nonneg _))]
    exact le v
  have l1 : ∫ v, s.ρ v * ‖h v‖ ∂P ≤ A := (integral_mono i1 s.expInt le).trans s.expLe
  have n : ∀ v, ‖s.ρ v • h v‖ = s.ρ v * ‖h v‖ := fun v => by rw [norm_smul, Real.norm_of_nonneg (s.nonneg v)]
  have i2 : Integrable (fun v => s.ρ v • h v) P :=
    i1.mono' (s.mρ.aestronglyMeasurable.smul mh) (.of_forall fun v => (n v).le)
  exact ⟨i2, (norm_integral_le_integral_norm _).trans ((integral_congr_ae (.of_forall n)).le.trans l1), i1, l1⟩

end Side

variable [IsProbabilityMeasure P]

/-- the weight `e^{(x - x₀)·Y}` -/
def g (w : V) (Y : Ω → V) (v : Ω) : ℝ := Real.exp ⟪w, Y v⟫

omit [MeasurableSpace Ω] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [IsProbabilityMeasure P] in
lemma g_le {w : V} {R : ℝ} (hw : ‖w‖ ≤ R) (Y : Ω → V) (v : Ω) : g w Y v ≤ Real.exp (R * ‖Y v‖) :=
  Real.exp_le_exp.2 ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _)))

lemma measurable_g (w : V) {Y : Ω → V} (mY : Measurable Y) : Measurable (g w Y) := by
  unfold g
  fun_prop

omit [IsProbabilityMeasure P] in
/-- **the masses are bounded below**, by Jensen's inequality -/
lemma mass_ge (s : Side P V Lam A) {w : V} {R : ℝ} (R0 : 0 ≤ R) (hw : ‖w‖ ≤ R) (hL : R + 2 ≤ Lam) :
    Real.exp (-(R * A)) ≤ ∫ v, s.ρ v * g w s.Y v ∂P := by
  have mY := s.mY
  have m1 : AEStronglyMeasurable (fun v => ‖s.Y v‖) P := mY.norm.aestronglyMeasurable
  have h1 : (1 : ℝ) ≤ Lam := by linarith
  have nb : ∀ v, ‖‖s.Y v‖‖ ≤ Real.exp (1 * ‖s.Y v‖) := fun v => by
    rw [norm_norm, one_mul]
    linarith [Real.add_one_le_exp ‖s.Y v‖]
  obtain ⟨-, -, in1, ln1⟩ := s.dom m1 h1 nb
  simp only [norm_norm] at in1 ln1
  have mi : AEStronglyMeasurable (fun v => ⟪w, s.Y v⟫) P := (measurable_const.inner mY).aestronglyMeasurable
  have ii : Integrable (fun v => s.ρ v * ⟪w, s.Y v⟫) P := by
    refine (in1.const_mul R).mono' (s.mρ.aestronglyMeasurable.mul mi) (.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (s.nonneg v), mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _))) (s.nonneg v)
  set a0 := ∫ v, s.ρ v * ⟪w, s.Y v⟫ ∂P with ha0
  have low : -(R * A) ≤ a0 := by
    have h : |a0| ≤ R * A := by
      rw [ha0, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (in1.const_mul R) (.of_forall fun v => ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (s.nonneg v), mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hw (norm_nonneg _))) (s.nonneg v)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ln1 R0
    exact (abs_le.1 h).1
  have gi := (s.dom (measurable_g w mY).aestronglyMeasurable (l := R) (by linarith) fun v => by
    rw [Real.norm_of_nonneg (show 0 ≤ g w s.Y v from (Real.exp_pos _).le)]
    exact g_le hw _ _).1
  simp only [smul_eq_mul] at gi
  have le : ∀ v, s.ρ v * (Real.exp a0 * (1 - a0)) + Real.exp a0 * (s.ρ v * ⟪w, s.Y v⟫) ≤ s.ρ v * g w s.Y v := by
    intro v
    have e : Real.exp a0 * (1 + (⟪w, s.Y v⟫ - a0)) ≤ g w s.Y v := by
      have h := Real.add_one_le_exp (⟪w, s.Y v⟫ - a0)
      have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos a0).le
      rw [← Real.exp_add, add_sub_cancel] at h'
      rw [add_comm 1]
      exact h'
    have := mul_le_mul_of_nonneg_left e (s.nonneg v)
    linear_combination this
  have i2 : Integrable (fun v => s.ρ v * (Real.exp a0 * (1 - a0)) + Real.exp a0 * (s.ρ v * ⟪w, s.Y v⟫)) P :=
    (s.int.mul_const _).add (ii.const_mul _)
  have i := integral_mono i2 gi le
  rw [integral_add (s.int.mul_const _) (ii.const_mul _), integral_mul_const, integral_const_mul, s.mass,
    ← ha0] at i
  refine (Real.exp_le_exp.2 low).trans (le_of_eq_of_le ?_ i)
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [IsProbabilityMeasure P] in
/-- **two tilted integrals** of functions dominated by the exponential and close to each other -/
lemma diff_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (s1 s2 : Side P V Lam A) {h1 h2 : Ω → G}
    (m1 : AEStronglyMeasurable h1 P) (m2 : AEStronglyMeasurable h2 P) {l D H Cl : ℝ} (A0 : 0 < A) (D0 : 0 < D)
    (H0 : 0 < H) (l0 : 0 ≤ l) (hl : 2 * l ≤ Lam) (Cl0 : 0 ≤ Cl)
    (b1 : ∀ v, ‖h1 v‖ ≤ Real.exp (l * ‖s1.Y v‖)) (b2 : ∀ v, ‖h2 v‖ ≤ Real.exp (l * ‖s2.Y v‖))
    {δ : Ω → ℝ} (mδ : AEStronglyMeasurable δ P)
    (close : ∀ v, ‖h1 v - h2 v‖ ≤ Cl * δ v * (Real.exp (l * ‖s1.Y v‖) + Real.exp (l * ‖s2.Y v‖)))
    (iδ : Integrable (fun v => δ v ^ 2 * s1.ρ v) P) (Iδ : ∫ v, δ v ^ 2 * s1.ρ v ∂P ≤ D ^ 2)
    (iH : Integrable (fun v => (√(s1.ρ v) - √(s2.ρ v)) ^ 2) P)
    (IH : ∫ v, (√(s1.ρ v) - √(s2.ρ v)) ^ 2 ∂P ≤ H ^ 2) :
    ‖∫ v, s1.ρ v • h1 v ∂P - ∫ v, s2.ρ v • h2 v ∂P‖ ≤ Cl * D * (2 * √A) + 4 * √A * H := by
  have l1 : l ≤ Lam := by linarith
  set μ : Ω → ℝ := fun v => min (s1.ρ v) (s2.ρ v) with hμ
  have μ0 : ∀ v, 0 ≤ μ v := fun v => le_min (s1.nonneg v) (s2.nonneg v)
  have mμ : Measurable μ := s1.mρ.min s2.mρ
  set F1 : Ω → ℝ := fun v => Real.exp (l * ‖s1.Y v‖) with hF1
  set F2 : Ω → ℝ := fun v => Real.exp (l * ‖s2.Y v‖) with hF2
  have mF1 : Measurable F1 := by
    have := s1.mY
    fun_prop
  have mF2 : Measurable F2 := by
    have := s2.mY
    fun_prop
  -- the squares of the exponentials
  have sq : ∀ s : Side P V Lam A, Integrable (fun v => s.ρ v * Real.exp (l * ‖s.Y v‖) ^ 2) P ∧
      ∫ v, s.ρ v * Real.exp (l * ‖s.Y v‖) ^ 2 ∂P ≤ A := by
    intro s
    have mY := s.mY
    have mm : AEStronglyMeasurable (fun v => Real.exp (l * ‖s.Y v‖) ^ 2) P :=
      (by fun_prop : Measurable fun v => Real.exp (l * ‖s.Y v‖) ^ 2).aestronglyMeasurable
    have bd : ∀ v, ‖Real.exp (l * ‖s.Y v‖) ^ 2‖ = Real.exp (2 * l * ‖s.Y v‖) := fun v => by
      rw [Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le _), ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    obtain ⟨-, -, i, le⟩ := s.dom mm hl fun v => (bd v).le
    have e : ∀ v, s.ρ v * ‖Real.exp (l * ‖s.Y v‖) ^ 2‖ = s.ρ v * Real.exp (l * ‖s.Y v‖) ^ 2 := fun v => by
      rw [Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]
    exact ⟨i.congr (.of_forall e), (integral_congr_ae (.of_forall e)).symm.le.trans le⟩
  have i1 := (s1.dom m1 l1 b1)
  have i2 := (s2.dom m2 l1 b2)
  -- the common part
  have common : Integrable (fun v => μ v * ‖h1 v - h2 v‖) P ∧ ∫ v, μ v * ‖h1 v - h2 v‖ ∂P ≤ Cl * D * (2 * √A) := by
    have i0 : Integrable (fun v => μ v * ‖h1 v - h2 v‖) P := by
      refine (i1.2.2.1.add i2.2.2.1).mono' (mμ.aestronglyMeasurable.mul (m1.sub m2).norm) (.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (μ0 v) (norm_nonneg _))]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (μ0 v)).trans ?_
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    refine ⟨i0, ?_⟩
    set a : Ω → ℝ := fun v => δ v * √(μ v) with ha
    set b : Ω → ℝ := fun v => (F1 v + F2 v) * √(μ v) with hb
    have asq : ∀ v, a v ^ 2 = δ v ^ 2 * μ v := fun v => by rw [ha, mul_pow, Real.sq_sqrt (μ0 v)]
    have bsq : ∀ v, b v ^ 2 = (F1 v + F2 v) ^ 2 * μ v := fun v => by rw [hb, mul_pow, Real.sq_sqrt (μ0 v)]
    have ab : ∀ v, a v * b v = μ v * (δ v * (F1 v + F2 v)) := fun v => by
      have h := Real.mul_self_sqrt (μ0 v)
      rw [ha, hb]
      linear_combination (δ v * (F1 v + F2 v)) * h
    have ia : Integrable (fun v => a v ^ 2) P := by
      refine iδ.mono' ((mδ.mul mμ.sqrt.aestronglyMeasurable).pow 2) (.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (pow_two_nonneg _), asq]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_two_nonneg _)
    have Ia : ∫ v, a v ^ 2 ∂P ≤ D ^ 2 := by
      refine (integral_mono ia iδ fun v => ?_).trans Iδ
      rw [asq]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_two_nonneg _)
    have maj : ∀ v, b v ^ 2 ≤ 2 * (s1.ρ v * F1 v ^ 2) + 2 * (s2.ρ v * F2 v ^ 2) := by
      intro v
      rw [bsq]
      have h : (F1 v + F2 v) ^ 2 ≤ 2 * F1 v ^ 2 + 2 * F2 v ^ 2 := by nlinarith only [sq_nonneg (F1 v - F2 v)]
      refine (mul_le_mul_of_nonneg_right h (μ0 v)).trans ?_
      have h1' := mul_le_mul_of_nonneg_left (min_le_left (s1.ρ v) (s2.ρ v)) (pow_two_nonneg (F1 v))
      have h2' := mul_le_mul_of_nonneg_left (min_le_right (s1.ρ v) (s2.ρ v)) (pow_two_nonneg (F2 v))
      change _ ≤ _ at h1'
      nlinarith only [h1', h2']
    have imaj : Integrable (fun v => 2 * (s1.ρ v * F1 v ^ 2) + 2 * (s2.ρ v * F2 v ^ 2)) P :=
      ((sq s1).1.const_mul 2).add ((sq s2).1.const_mul 2)
    have ib : Integrable (fun v => b v ^ 2) P := by
      refine imaj.mono' (((mF1.add mF2).aestronglyMeasurable.mul mμ.sqrt.aestronglyMeasurable).pow 2)
        (.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (pow_two_nonneg _)]
      exact maj v
    have Ib : ∫ v, b v ^ 2 ∂P ≤ (2 * √A) ^ 2 := by
      refine (integral_mono ib imaj maj).trans ?_
      rw [integral_add ((sq s1).1.const_mul 2) ((sq s2).1.const_mul 2), integral_const_mul, integral_const_mul,
        mul_pow, Real.sq_sqrt A0.le]
      linarith [(sq s1).2, (sq s2).2]
    have iab : Integrable (fun v => a v * b v) P := by
      refine (ia.add ib).mono' ((mδ.mul mμ.sqrt.aestronglyMeasurable).mul
        ((mF1.add mF2).aestronglyMeasurable.mul mμ.sqrt.aestronglyMeasurable)) (.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
      constructor <;> nlinarith only [sq_nonneg (a v - b v), sq_nonneg (a v + b v)]
    have cs := integral_mul_le_of_sq D0 (mul_pos two_pos (Real.sqrt_pos.2 A0)) iab ia ib Ia Ib
    have pt : ∀ v, μ v * ‖h1 v - h2 v‖ ≤ Cl * (a v * b v) := by
      intro v
      rw [ab]
      refine (mul_le_mul_of_nonneg_left (close v) (μ0 v)).trans_eq ?_
      change μ v * (Cl * δ v * (F1 v + F2 v)) = _
      ring
    refine (integral_mono i0 (iab.const_mul Cl) pt).trans ?_
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left cs Cl0
  -- the excess of one density over the common part
  have excess : ∀ (s s' : Side P V Lam A) (h : Ω → G), AEStronglyMeasurable h P →
      (∀ v, ‖h v‖ ≤ Real.exp (l * ‖s.Y v‖)) → (∀ v, μ v ≤ s.ρ v) →
      (∀ v, s.ρ v - μ v ≤ 2 * √(s.ρ v) * |√(s1.ρ v) - √(s2.ρ v)|) →
      Integrable (fun v => (s.ρ v - μ v) * ‖h v‖) P ∧ ∫ v, (s.ρ v - μ v) * ‖h v‖ ∂P ≤ 2 * √A * H := by
    intro s s' h mh bh le ex
    have i := s.dom mh l1 bh
    have i0 : Integrable (fun v => (s.ρ v - μ v) * ‖h v‖) P := by
      refine i.2.2.1.mono' ((s.mρ.aestronglyMeasurable.sub mμ.aestronglyMeasurable).mul mh.norm)
        (.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 (le v)) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (μ0 v)) (norm_nonneg _)
    refine ⟨i0, ?_⟩
    set a : Ω → ℝ := fun v => √(s.ρ v) * ‖h v‖ with ha
    set b : Ω → ℝ := fun v => |√(s1.ρ v) - √(s2.ρ v)| with hb
    have ma : AEStronglyMeasurable a P := s.mρ.sqrt.aestronglyMeasurable.mul mh.norm
    have mb : AEStronglyMeasurable b P := by
      have h1' := s1.mρ
      have h2' := s2.mρ
      exact (by fun_prop : Measurable b).aestronglyMeasurable
    have asq : ∀ v, a v ^ 2 ≤ s.ρ v * Real.exp (l * ‖s.Y v‖) ^ 2 := fun v => by
      rw [ha, mul_pow, Real.sq_sqrt (s.nonneg v)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bh v) 2) (s.nonneg v)
    have ia : Integrable (fun v => a v ^ 2) P := by
      refine (sq s).1.mono' (ma.pow 2) (.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (pow_two_nonneg _)]
      exact asq v
    have Ia : ∫ v, a v ^ 2 ∂P ≤ (√A) ^ 2 := by
      rw [Real.sq_sqrt A0.le]
      exact (integral_mono ia (sq s).1 asq).trans (sq s).2
    have ib : Integrable (fun v => b v ^ 2) P := iH.congr (.of_forall fun v => (sq_abs _).symm)
    have Ib : ∫ v, b v ^ 2 ∂P ≤ H ^ 2 := (integral_congr_ae (.of_forall fun v => sq_abs _)).le.trans IH
    have iab : Integrable (fun v => a v * b v) P := by
      refine (ia.add ib).mono' (ma.mul mb) (.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
      constructor <;> nlinarith only [sq_nonneg (a v - b v), sq_nonneg (a v + b v)]
    have cs := integral_mul_le_of_sq (Real.sqrt_pos.2 A0) H0 iab ia ib Ia Ib
    have pt : ∀ v, (s.ρ v - μ v) * ‖h v‖ ≤ 2 * (a v * b v) := by
      intro v
      refine (mul_le_mul_of_nonneg_right (ex v) (norm_nonneg _)).trans_eq ?_
      rw [ha, hb]
      ring
    refine (integral_mono i0 (iab.const_mul 2) pt).trans ?_
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left cs zero_le_two
  -- `ρ - min ≤ 2 √ρ |√ρ₁ - √ρ₂|`
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a - min a b ≤ 2 * √a * |√a - √b| := by
    intro a b a0 b0
    rcases le_total a b with h | h
    · rw [min_eq_left h, sub_self]
      positivity
    · rw [min_eq_right h]
      have s := Real.sqrt_le_sqrt h
      have e : a - b = (√a + √b) * (√a - √b) := by
        have h1' := Real.sq_sqrt a0
        have h2' := Real.sq_sqrt b0
        linear_combination h2' - h1'
      rw [abs_of_nonneg (sub_nonneg.2 s), e]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 s)
  have e1 := excess s1 s2 h1 m1 b1 (fun v => min_le_left _ _) fun v => key _ _ (s1.nonneg v) (s2.nonneg v)
  have e2 := excess s2 s1 h2 m2 b2 (fun v => min_le_right _ _) fun v => by
    have h := key _ _ (s2.nonneg v) (s1.nonneg v)
    rwa [min_comm, abs_sub_comm] at h
  rw [← integral_sub i1.1 i2.1]
  have pt : ∀ v, ‖s1.ρ v • h1 v - s2.ρ v • h2 v‖ ≤ μ v * ‖h1 v - h2 v‖
      + (s1.ρ v - μ v) * ‖h1 v‖ + (s2.ρ v - μ v) * ‖h2 v‖ := by
    intro v
    have e : s1.ρ v • h1 v - s2.ρ v • h2 v
        = μ v • (h1 v - h2 v) + (s1.ρ v - μ v) • h1 v - (s2.ρ v - μ v) • h2 v := by
      rw [smul_sub, sub_smul, sub_smul]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_smul, Real.norm_of_nonneg (μ0 v)]
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (min_le_right _ _))]
  have i2 : Integrable (fun v => μ v * ‖h1 v - h2 v‖ + (s1.ρ v - μ v) * ‖h1 v‖) P := common.1.add e1.1
  have i3 : Integrable (fun v => μ v * ‖h1 v - h2 v‖ + (s1.ρ v - μ v) * ‖h1 v‖
      + (s2.ρ v - μ v) * ‖h2 v‖) P := i2.add e2.1
  refine (norm_integral_le_of_norm_le i3 (.of_forall pt)).trans ?_
  rw [integral_add i2 e2.1, integral_add common.1 e1.1]
  linarith [common.2, e1.2, e2.2]

end SGF.Transfer
