module

public import SinkhornGradientFlow.Slow.GramSolve

/-! # Proposition C.11: the coefficients of the projected equation as functions of time (used for l. 18050–18084) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

/-- a relation at each time for almost every label holds for almost every label at almost every time -/
theorem ae_swap_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {S : Set (ℝ × Ω)} (hS : MeasurableSet S) {b c : ℝ}
    (h : ∀ u ∈ Icc b c, ∀ᵐ w ∂P, (u, w) ∈ S) : ∀ᵐ w ∂P, ∀ᵐ u, u ∈ Icc b c → (u, w) ∈ S := by
  have h1 : ∀ᵐ u ∂(volume.restrict (Icc b c)), ∀ᵐ w ∂P, (u, w) ∈ S := (ae_restrict_mem measurableSet_Icc).mono fun u hu => h u hu
  exact ((Measure.ae_ae_comm hS).1 h1).mono fun w hw => (ae_restrict_iff' measurableSet_Icc).1 hw

theorem measurable_inv_entry {ι T : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace T] {M : T → Matrix ι ι ℝ} (h : ∀ i j, Measurable fun u => M u i j) (i j : ι) :
    Measurable fun u => (M u)⁻¹ i j := by
  have hm : Measurable fun u => (fun i j => M u i j : ι → ι → ℝ) := Measurable.of_eval fun i => Measurable.of_eval fun j => h i j
  have c0 : Continuous fun m : ι → ι → ℝ => (Matrix.of m : Matrix ι ι ℝ) := continuous_id
  have c1 : Continuous fun m : ι → ι → ℝ => (Matrix.of m).det := c0.matrix_det
  have c2 : Continuous fun m : ι → ι → ℝ => (Matrix.of m).adjugate i j := c0.matrix_adjugate.matrix_elem i j
  have e1 : (fun u => (M u)⁻¹ i j) = fun u => ((Matrix.of fun i j => M u i j).det)⁻¹ * (Matrix.of fun i j => M u i j).adjugate i j := by
    funext u
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']; rfl
  rw [e1]
  exact (c1.measurable.comp hm).inv.mul (c2.measurable.comp hm)

namespace Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'} (Λ : D.Space) (s : D.Selection) {H G : ℝ → Λ.Ω → ℝ}

theorem Space.meas_mom (mH : Measurable (Function.uncurry H)) (mG : Measurable (Function.uncurry G)) (c : (Fin D.S.n × Fin D.S'.n) → ℝ) (k : ℕ) :
    Measurable fun u => ∫ w, c (Λ.lab w).1 * H u w ^ k * G u w ∂Λ.P := by
  obtain ⟨l, ml, el⟩ := Λ.law.aemeasurable
  have h1 : Measurable fun p : ℝ × Λ.Ω => c (l p.2).1 * H p.1 p.2 ^ k * G p.1 p.2 :=
    (((measurable_of_countable c).comp (measurable_fst.comp (ml.comp measurable_snd))).mul (mH.pow_const k)).mul mG
  have h2 : Measurable fun u => ∫ w, c (l w).1 * H u w ^ k * G u w ∂Λ.P :=
    (h1.stronglyMeasurable.integral_prod_right' (f := fun p : ℝ × Λ.Ω => c (l p.2).1 * H p.1 p.2 ^ k * G p.1 p.2)).measurable
  convert h2 using 2
  exact integral_congr_ae (el.mono fun w hw => by dsimp only; rw [hw])

theorem Space.meas_colAdj (mH : Measurable (Function.uncurry H)) (mG : Measurable (Function.uncurry G)) (γ : s.idxR) : Measurable fun u => Λ.colAdj s (H u) (G u) γ :=
  Λ.meas_mom mH mG (fun ij => hPart (γ : Ix J e e') * D.siteVal (zPart (γ : Ix J e e')) ij) _

theorem Space.meas_cross (mH : Measurable (Function.uncurry H)) (α β : Ix J e e') : Measurable fun u => ∫ w, Λ.col (H u) α w * Λ.col (H u) β w ∂Λ.P := by
  have h := Λ.meas_mom mH (G := fun _ _ => 1) measurable_const
    (fun ij => hPart α * D.siteVal (zPart α) ij * (hPart β * D.siteVal (zPart β) ij)) (hPart α - 1 + (hPart β - 1))
  simp only [mul_one] at h
  simp only [Λ.col_mul_col]
  exact h

theorem Space.meas_dAt (mH : Measurable (Function.uncurry H)) (α : Ix J e e') : Measurable fun u => Λ.dAt (H u) α := by
  have h := Λ.meas_mom mH (G := fun _ _ => 1) measurable_const (D.siteVal (zPart α)) (hPart α)
  simp only [mul_one] at h
  simp only [Space.dAt, Λ.monomialAt_pos]
  exact h.sub_const _

/-- the coefficient of the column `α` in `U(H)` -/
@[expose] def Space.coefU (H : Λ.Ω → ℝ) (α : Ix J e e') : ℝ := (2 * D.dF α - Λ.dAt H α) / fact α

theorem Space.meas_coefU (mH : Measurable (Function.uncurry H)) (α : Ix J e e') : Measurable fun u => Λ.coefU (H u) α :=
  ((Λ.meas_dAt mH α).const_sub _).div_const _

theorem Space.meas_colAdj_U (mH : Measurable (Function.uncurry H)) (hH : ∀ u, MemLp (H u) 400 Λ.P) (γ : s.idxR) : Measurable fun u => Λ.colAdj s (H u) (Λ.U (H u)) γ := by
  have e1 : ∀ u, Λ.colAdj s (H u) (Λ.U (H u)) γ = ∑ α ∈ orders J e e' 49 49, Λ.coefU (H u) α * ∫ w, Λ.col (H u) γ w * Λ.col (H u) α w ∂Λ.P := fun u => by
    simp only [← integral_const_mul]
    rw [Space.colAdj, ← integral_finsetSum _ fun α hα => (Λ.integrable_col_mul_col (hH u) (degree_of_idxR s γ) (mem_orders.1 hα).2).const_mul _]
    refine integral_congr_ae (.of_forall fun w => ?_)
    dsimp only
    rw [Space.U, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [Space.coefU]; ring
  simp only [e1]
  exact Finset.measurable_fun_sum _ fun α _ => (Λ.meas_coefU mH α).mul (Λ.meas_cross mH _ _)

open Classical in
theorem Space.meas_solve (mH : Measurable (Function.uncurry H)) {y : ℝ → s.idxR → ℝ} (hy : ∀ γ, Measurable fun u => y u γ) (γ : s.idxR) :
    Measurable fun u => (Λ.gram s (H u))⁻¹.mulVec (y u) γ := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_fun_sum _ fun γ' _ => (measurable_inv_entry (fun i j => Λ.meas_cross mH _ _) γ γ').mul (hy γ')

/-- a column at a fixed label is measurable in time -/
theorem Space.meas_col (mH : Measurable (Function.uncurry H)) (α : Ix J e e') (w : Λ.Ω) : Measurable fun u => Λ.col (H u) α w := by
  simp only [Λ.col_eq]
  exact ((mH.comp measurable_prodMk_right).pow_const _).const_mul _

theorem Space.f_eq (H : Λ.Ω → ℝ) (w : Λ.Ω) : Λ.f s H w = ∑ α ∈ orders J e e' 49 49, Λ.coefU H α * Λ.col H α w - ∑ γ, Λ.xi s H γ * Λ.col H γ w := rfl

theorem Space.meas_xi (mH : Measurable (Function.uncurry H)) (hH : ∀ u, MemLp (H u) 400 Λ.P) (γ : s.idxR) : Measurable fun u => Λ.xi s (H u) γ :=
  Λ.meas_solve s mH (Λ.meas_colAdj_U s mH hH) γ

theorem Space.meas_f (mH : Measurable (Function.uncurry H)) (hH : ∀ u, MemLp (H u) 400 Λ.P) (w : Λ.Ω) : Measurable fun u => Λ.f s (H u) w := by
  simp only [Space.f_eq]
  exact (Finset.measurable_fun_sum _ fun α _ => (Λ.meas_coefU mH α).mul (Λ.meas_col mH α w)).sub
    (Finset.measurable_fun_sum _ fun γ _ => (Λ.meas_xi s mH hH γ).mul (Λ.meas_col mH γ w))

/-- the columns agree with functions that are measurable in time and label -/
theorem Space.exists_col (mH : Measurable (Function.uncurry H)) : ∃ x : Ix J e e' → ℝ × Λ.Ω → ℝ, (∀ α, Measurable (x α)) ∧ ∀ᵐ w ∂Λ.P, ∀ u α, Λ.col (H u) α w = x α (u, w) := by
  obtain ⟨l, ml, el⟩ := Λ.law.aemeasurable
  refine ⟨fun α p => hPart α * D.siteVal (zPart α) (l p.2).1 * H p.1 p.2 ^ (hPart α - 1), fun α =>
    (((measurable_of_countable (D.siteVal (zPart α))).comp (measurable_fst.comp (ml.comp measurable_snd))).const_mul _).mul (mH.pow_const _), ?_⟩
  exact el.mono fun w hw u α => by rw [Λ.col_eq, hw]

omit [NeZero J] in
theorem measurable_comb {Ω : Type*} [MeasurableSpace Ω] {A : Type*} (I : Finset A) {a : A → ℝ → ℝ} {x : A → ℝ × Ω → ℝ} (ha : ∀ i, Measurable (a i)) (hx : ∀ i, Measurable (x i)) :
    Measurable fun p : ℝ × Ω => ∑ i ∈ I, a i p.1 * x i p :=
  Finset.measurable_fun_sum _ fun i _ => ((ha i).comp measurable_fst).mul (hx i)

/-- the exchange of the quantifiers for the projected identity: `B` depends on time only -/
theorem Space.swap_proj (mH : Measurable (Function.uncurry H)) (hH : ∀ u, MemLp (H u) 400 Λ.P) (mG : Measurable (Function.uncurry G)) {y : ℝ → s.idxR → ℝ}
    (hy : ∀ γ, Measurable fun u => y u γ) {B : ℝ → ℝ} (hB : Measurable B) {b c : ℝ}
    (h : ∀ u ∈ Icc b c, ∀ᵐ w ∂Λ.P, |G u w - Λ.f s (H u) w - Λ.colMap s (H u) (y u) w| ≤ B u) :
    ∀ᵐ w ∂Λ.P, ∀ᵐ u, u ∈ Icc b c → |G u w - Λ.f s (H u) w - Λ.colMap s (H u) (y u) w| ≤ B u := by
  obtain ⟨x, mx, ex⟩ := Λ.exists_col mH
  have m1 := measurable_comb (Ω := Λ.Ω) (orders J e e' 49 49) (fun α => Λ.meas_coefU mH α) mx
  have m2 := measurable_comb (Ω := Λ.Ω) (Finset.univ : Finset s.idxR) (fun γ => Λ.meas_xi s mH hH γ) fun γ => mx γ
  have m3 := measurable_comb (Ω := Λ.Ω) (Finset.univ : Finset s.idxR) (a := fun γ u => y u γ) hy fun γ => mx γ
  obtain ⟨g₁, h1⟩ : ∃ g : ℝ × Λ.Ω → ℝ, g = fun p => ∑ α ∈ orders J e e' 49 49, Λ.coefU (H p.1) α * x α p := ⟨_, rfl⟩
  obtain ⟨g₂, h2⟩ : ∃ g : ℝ × Λ.Ω → ℝ, g = fun p => ∑ γ : s.idxR, Λ.xi s (H p.1) γ * x γ p := ⟨_, rfl⟩
  obtain ⟨g₃, h3⟩ : ∃ g : ℝ × Λ.Ω → ℝ, g = fun p => ∑ γ : s.idxR, y p.1 γ * x γ p := ⟨_, rfl⟩
  rw [← h1] at m1
  rw [← h2] at m2
  rw [← h3] at m3
  obtain ⟨g, eg⟩ : ∃ g : ℝ × Λ.Ω → ℝ, g = fun p => G p.1 p.2 - (g₁ p - g₂ p) - g₃ p := ⟨_, rfl⟩
  have mg : Measurable g := by rw [eg]; exact (Measurable.sub mG (m1.sub m2)).sub m3
  have hS : MeasurableSet {p : ℝ × Λ.Ω | |g p| ≤ B p.1} := measurableSet_le mg.abs (hB.comp measurable_fst)
  have e2 : ∀ w, (∀ u α, Λ.col (H u) α w = x α (u, w)) → ∀ u, G u w - Λ.f s (H u) w - Λ.colMap s (H u) (y u) w = g (u, w) := fun w hw u => by
    rw [Space.f_eq, Space.colMap, eg, h1, h2, h3]
    simp only [hw]
  have k := ae_swap_of (P := Λ.P) hS (b := b) (c := c) fun u hu => by
    filter_upwards [h u hu, ex] with w hw e1
    rw [e2 w e1] at hw; exact hw
  filter_upwards [k, ex] with w hw e1
  simp only [e2 w e1]
  exact hw

end Data

end SGF.SlowText
