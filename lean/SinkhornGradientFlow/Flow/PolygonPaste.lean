module
public import SinkhornGradientFlow.Flow.LabelPlan
import SinkhornGradientFlow.Flow.CharacteristicFlow

/-! # The auxiliary labels `A_n = 1_{E^c} X_n + 1_E X^b` and their steps, l. 18661–18672 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Polygon
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open Classical in
/-- `1_E F + 1_{E^c} G` in `L²` -/
def pasteLp {E : Set Ω} (hE : MeasurableSet E) (F G : Lp V 2 P) : Lp V 2 P :=
  (MemLp.piecewise hE.nullMeasurableSet ((Lp.memLp F).restrict E) ((Lp.memLp G).restrict Eᶜ)).toLp _

theorem pasteLp_ae {E : Set Ω} (hE : MeasurableSet E) (F G : Lp V 2 P) :
    ∀ᵐ w ∂P, (w ∈ E → pasteLp hE F G w = F w) ∧ (w ∉ E → pasteLp hE F G w = G w) := by
  classical
  filter_upwards [(MemLp.piecewise hE.nullMeasurableSet ((Lp.memLp F).restrict E) ((Lp.memLp G).restrict Eᶜ)).coeFn_toLp] with w hw
  exact ⟨fun h => hw.trans (piecewise_eq_of_mem _ _ _ h), fun h => hw.trans (piecewise_eq_of_notMem _ _ _ h)⟩

/-- the auxiliary labels: outside `E` they follow the given iteration, on `E` the explicit steps for the target `p` -/
def auxLp (ε : Coeff) (p p' : PTwo V) (h : ℕ → ℝ) {E : Set Ω} (hE : MeasurableSet E) (Xb : Lp V 2 P) (X : ℕ → Lp V 2 P) : ℕ → Lp V 2 P
  | 0 => pasteLp hE Xb (X 0)
  | j + 1 => auxLp ε p p' h hE Xb X j + h j • pasteLp hE (drift ε p (auxLp ε p p' h hE Xb X j)) (drift ε p' (X j))

variable {ε : Coeff} {p p' : PTwo V} {h : ℕ → ℝ} {E : Set Ω} {hE : MeasurableSet E} {Xb : Lp V 2 P} {X : ℕ → Lp V 2 P}

theorem auxLp_eq (hX : ∀ k, X (k + 1) =ᵐ[P] fun w => X k w + h k • velocity ε (lawOf (X k)) p' (X k w)) (j : ℕ) :
    ∀ᵐ w ∂P, w ∉ E → auxLp ε p p' h hE Xb X j w = X j w := by
  induction j with
  | zero => filter_upwards [pasteLp_ae hE Xb (X 0)] with w hw; exact hw.2
  | succ j ih =>
    filter_upwards [ih, hX j, pasteLp_ae hE (drift ε p (auxLp ε p p' h hE Xb X j)) (drift ε p' (X j)), coeFn_drift ε p' (X j),
      Lp.coeFn_add (auxLp ε p p' h hE Xb X j) (h j • pasteLp hE (drift ε p (auxLp ε p p' h hE Xb X j)) (drift ε p' (X j))),
      Lp.coeFn_smul (h j) (pasteLp hE (drift ε p (auxLp ε p p' h hE Xb X j)) (drift ε p' (X j)))] with w a1 a2 a3 a4 a5 a6 hw
    rw [auxLp, a5, Pi.add_apply, a6, Pi.smul_apply, a3.2 hw, a4, a1 hw, a2]

theorem exists_growth (ε : Coeff) (hp : HasGaussianMoment p.meas) (q : PTwo V) : ∃ C, ∀ x, ‖velocity ε q p x‖ ≤ C * (1 + ‖x‖) := by
  obtain ⟨C, hC⟩ := exists_norm_velocity_le (S := Unit) (ε := fun _ => ε) (q := fun _ => q) continuous_const continuous_const hp isCompact_univ
  exact ⟨C, hC () (mem_univ _)⟩

/-- the auxiliary labels and their increments are essentially bounded -/
theorem auxLp_bounded (hp : HasGaussianMoment p.meas) (hp' : HasGaussianMoment p'.meas)
    (hX : ∀ k, X (k + 1) =ᵐ[P] fun w => X k w + h k • velocity ε (lawOf (X k)) p' (X k w)) (h0 : ∃ M, ∀ᵐ w ∂P, ‖auxLp ε p p' h hE Xb X 0 w‖ ≤ M) (j : ℕ) :
    (∃ M, ∀ᵐ w ∂P, ‖auxLp ε p p' h hE Xb X j w‖ ≤ M) ∧
      ∃ M, ∀ᵐ w ∂P, ‖pasteLp hE (drift ε p (auxLp ε p p' h hE Xb X j)) (drift ε p' (X j)) w‖ ≤ M := by
  have key : ∀ j, (∃ M, ∀ᵐ w ∂P, ‖auxLp ε p p' h hE Xb X j w‖ ≤ M) → ∃ M, ∀ᵐ w ∂P, ‖pasteLp hE (drift ε p (auxLp ε p p' h hE Xb X j)) (drift ε p' (X j)) w‖ ≤ M := fun j ⟨M, hM⟩ => by
    obtain ⟨C, hC⟩ := exists_growth ε hp (lawOf (auxLp ε p p' h hE Xb X j))
    obtain ⟨C', hC'⟩ := exists_growth ε hp' (lawOf (X j))
    refine ⟨(|C| + |C'|) * (1 + |M|), ?_⟩
    filter_upwards [hM, auxLp_eq (E := E) (hE := hE) (Xb := Xb) (p := p) hX j, pasteLp_ae hE (drift ε p (auxLp ε p p' h hE Xb X j)) (drift ε p' (X j)), coeFn_drift ε p' (X j),
      coeFn_drift ε p (auxLp ε p p' h hE Xb X j)] with w a1 a2 a3 a4 a5
    have a1' := a1.trans (le_abs_self M)
    by_cases hw : w ∈ E
    · rw [a3.1 hw, a5]
      refine (hC _).trans (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg _))) (by linarith) (by positivity) (by positivity))
    · rw [a3.2 hw, a4, ← a2 hw]
      refine (hC' _).trans (mul_le_mul ((le_abs_self C').trans (le_add_of_nonneg_left (abs_nonneg _))) (by linarith) (by positivity) (by positivity))
  have main : ∀ j, ∃ M, ∀ᵐ w ∂P, ‖auxLp ε p p' h hE Xb X j w‖ ≤ M := fun j => by
    induction j with
    | zero => exact h0
    | succ j ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨M', hM'⟩ := key j ⟨M, hM⟩
      refine ⟨M + |h j| * M', ?_⟩
      filter_upwards [hM, hM', Lp.coeFn_add (auxLp ε p p' h hE Xb X j) (h j • pasteLp hE (drift ε p (auxLp ε p p' h hE Xb X j)) (drift ε p' (X j))),
        Lp.coeFn_smul (h j) (pasteLp hE (drift ε p (auxLp ε p p' h hE Xb X j)) (drift ε p' (X j)))] with w a1 a2 a5 a6
      rw [auxLp, a5, Pi.add_apply, a6, Pi.smul_apply]
      refine (norm_add_le _ _).trans (add_le_add a1 ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left a2 (abs_nonneg _)
  exact ⟨main j, key j (main j)⟩

end SGF.Polygon
