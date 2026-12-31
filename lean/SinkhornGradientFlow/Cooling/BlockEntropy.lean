module
public import SinkhornGradientFlow.Defs.Shared
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.Floor

/-! # The entropy of the index of a cube (l. 10597–10606) -/

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SGF.CoolText

section countable
variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

theorem summable_real_mul {ν : Measure ι} [IsFiniteMeasure ν] {f : ι → ℝ} (hf : Integrable f ν) : Summable fun j => ν.real {j} * f j := by
  rw [← Measure.sum_smul_dirac ν] at hf
  refine (hasSum_integral_measure hf).summable.congr fun j => ?_
  rw [integral_smul_measure, integral_dirac, measureReal_def, smul_eq_mul]

/-- the entropy of a law on a countable space is at most its cross entropy with a subprobability -/
theorem entropy_le {ν l : Measure ι} [IsProbabilityMeasure ν] [IsFiniteMeasure l] (hl : l.real univ ≤ 1) (h0 : ∀ j, 0 < l.real {j})
    (hi : Integrable (fun j => Real.log (l.real {j})) ν) :
    Summable (fun j => Real.negMulLog (ν.real {j})) ∧ ∑' j, Real.negMulLog (ν.real {j}) ≤ -∫ j, Real.log (l.real {j}) ∂ν := by
  have s1 := summable_real_mul hi.neg
  have s2 : Summable fun j => l.real {j} := by simpa using summable_real_mul (ν := l) (integrable_const (1 : ℝ))
  have s3 : Summable fun j => ν.real {j} := by simpa using summable_real_mul (ν := ν) (integrable_const (1 : ℝ))
  have hle (j : ι) : Real.negMulLog (ν.real {j}) ≤ ν.real {j} * (-fun j => Real.log (l.real {j})) j + l.real {j} - ν.real {j} := by
    rw [Real.negMulLog, Pi.neg_apply]
    rcases (measureReal_nonneg (μ := ν) (s := {j})).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (h0 j) h)
      rw [Real.log_div (h0 j).ne' h.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at h2
      linarith
  have hnn (j : ι) : 0 ≤ Real.negMulLog (ν.real {j}) := Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
  have s4 := (s1.add s2).sub s3
  have hs := Summable.of_nonneg_of_le hnn hle s4
  refine ⟨hs, (hs.tsum_le_tsum hle s4).trans ?_⟩
  rw [(s1.add s2).tsum_sub s3, s1.tsum_add s2]
  have e1 := integral_countable hi.neg
  have e2 := integral_countable (integrable_const (μ := l) (1 : ℝ))
  have e3 := integral_countable (integrable_const (μ := ν) (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at e1 e2 e3
  rw [← e1, ← e2, ← e3]
  simp only [Pi.neg_apply, integral_neg]
  linarith
end countable

/-- the weights of the comparison on the integers -/
def geoWeight (r : ℝ) (k : ℤ) : ℝ := (1 - r) / 2 * r ^ k.natAbs

theorem hasSum_geoWeight {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : HasSum (geoWeight r) ((1 + r) / 2) := by
  have g := hasSum_geometric_of_lt_one h0.le h1
  have a1 : HasSum (fun n : ℕ => geoWeight r n) ((1 - r) / 2 * (1 - r)⁻¹) := by simpa [geoWeight] using g.mul_left ((1 - r) / 2)
  have a2 : HasSum (fun n : ℕ => geoWeight r (-(n + 1 : ℤ))) ((1 - r) / 2 * (r * (1 - r)⁻¹)) := by
    refine ((g.mul_left r).mul_left ((1 - r) / 2)).congr_fun fun n => ?_
    rw [geoWeight, Int.natAbs_neg, show ((n : ℤ) + 1).natAbs = n + 1 by omega, pow_succ']
  have := a1.of_nat_of_neg_add_one a2
  convert this using 1
  have : 1 - r ≠ 0 := by linarith
  field_simp

/-- the product of the weights is a subprobability on the lattice -/
theorem exists_lattice_measure (d : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∃ (l : Measure (Fin d → ℤ)) (_ : IsFiniteMeasure l), l.real univ ≤ 1 ∧
    ∀ j, l.real {j} = ∏ i, geoWeight r (j i) := by
  have hw (k : ℤ) : 0 ≤ geoWeight r k := by have : 0 ≤ 1 - r := by linarith
                                            rw [geoWeight]; positivity
  set κ : Measure ℤ := Measure.sum fun k => ENNReal.ofReal (geoWeight r k) • Measure.dirac k with hκ
  have k1 (k : ℤ) : κ {k} = ENNReal.ofReal (geoWeight r k) := by
    rw [hκ, Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
    · simp
    · intro b hb
      simp [hb]
  have k2 : κ univ ≤ 1 := by
    rw [hκ, Measure.sum_apply _ .univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw (hasSum_geoWeight h0 h1).summable, (hasSum_geoWeight h0 h1).tsum_eq, ENNReal.ofReal_le_one]
    linarith
  have : IsFiniteMeasure κ := ⟨k2.trans_lt ENNReal.one_lt_top⟩
  refine ⟨Measure.pi fun _ => κ, inferInstance, ?_, fun j => ?_⟩
  · rw [measureReal_def, Measure.pi_univ]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact Finset.prod_le_one fun _ _ => k2)
  · rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [k1, ENNReal.toReal_ofReal (hw _)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the index of the cube of side `e` -/
def cubeIndex {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (e : ℝ) (x : V) (i : Fin d) : ℤ := ⌊b.repr x i / e⌋

theorem measurable_cubeIndex {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (e : ℝ) : Measurable (cubeIndex b e) := by
  refine Measurable.of_eval fun i => Int.measurable_floor.comp ?_
  have : Continuous fun x : V => b.repr x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp b.repr.continuous
  exact (this.div_const e).measurable

theorem abs_repr_le {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (x : V) (i : Fin d) : |b.repr x i| ≤ ‖x‖ := by
  rw [← b.repr.norm_map x]; exact PiLp.norm_apply_le (b.repr x) i

/-- **l. 10597–10606**: the entropy of the cube index -/
theorem cube_entropy (d : ℕ) (b : OrthonormalBasis (Fin d) ℝ V) {q : Measure V} [IsProbabilityMeasure q] {M : ℝ}
    (hq : Integrable (fun x => ‖x‖ ^ 2) q) (hM : ∫ x, ‖x‖ ^ 2 ∂q ≤ M) {e : ℝ} (he : 0 < e) :
    Summable (fun j => Real.negMulLog (q.real (cubeIndex b e ⁻¹' {j}))) ∧
      ∑' j, Real.negMulLog (q.real (cubeIndex b e ⁻¹' {j})) ≤ d * (4 + M) * (1 + Real.log (1 + 1 / e)) := by
  have hJ := measurable_cubeIndex b e
  have hM0 : 0 ≤ M := (integral_nonneg fun x => sq_nonneg _).trans hM
  set s := 1 + 1 / e with hs
  have hs1 : 1 < s := by rw [hs]; linarith [one_div_pos.2 he]
  set r := s / (1 + s) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; linarith
  obtain ⟨l, _, l1, l2⟩ := exists_lattice_measure d hr0 hr1
  have : IsProbabilityMeasure (q.map (cubeIndex b e)) := (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).2 inferInstance
  have hw (k : ℤ) : 0 < geoWeight r k := by have : 0 < 1 - r := by linarith
                                            rw [geoWeight]; positivity
  -- the logarithm of the weights
  have g1 : (1 - r) / 2 = (2 * (1 + s))⁻¹ := by rw [hr]; field_simp; ring
  have g2 : 0 ≤ -Real.log r ∧ -Real.log r ≤ 1 / s := by
    refine ⟨by linarith [Real.log_neg hr0 hr1], ?_⟩
    have h1 : -Real.log r = Real.log (1 + 1 / s) := by
      rw [← Real.log_inv, hr, inv_div]; congr 1; field_simp; ring
    rw [h1]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / s)]
  have g3 (k : ℤ) : -Real.log (geoWeight r k) = Real.log (2 * (1 + s)) + |(k : ℝ)| * -Real.log r := by
    have : 0 < 1 - r := by linarith
    rw [geoWeight, Real.log_mul (by positivity) (by positivity), g1, Real.log_inv, Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
    ring
  have g4 (k : ℤ) : 0 ≤ -Real.log (geoWeight r k) := by
    rw [g3]
    exact add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (abs_nonneg _) g2.1)
  have g5 (x : V) (i : Fin d) : -Real.log (geoWeight r (cubeIndex b e x i)) ≤ Real.log (2 * (1 + s)) + (2 + ‖x‖ ^ 2) := by
    rw [g3]
    have h1 : |((cubeIndex b e x i : ℤ) : ℝ)| ≤ ‖x‖ / e + 1 := by
      have h2 : |b.repr x i / e| ≤ ‖x‖ / e := by rw [abs_div, abs_of_pos he]; gcongr; exact abs_repr_le b x i
      have h3 : |((cubeIndex b e x i : ℤ) : ℝ) - b.repr x i / e| ≤ 1 := by
        have a := Int.floor_le (b.repr x i / e)
        have c := Int.lt_floor_add_one (b.repr x i / e)
        simp only [cubeIndex]
        rw [abs_le]; constructor <;> linarith
      have := abs_sub_abs_le_abs_sub ((cubeIndex b e x i : ℤ) : ℝ) (b.repr x i / e)
      linarith
    have h4 : (‖x‖ / e + 1) * (1 / s) ≤ ‖x‖ + 1 := by
      have h5 : 1 / s ≤ 1 := by rw [div_le_one (by positivity)]; exact hs1.le
      have h6 : 1 / e * (1 / s) ≤ 1 := by
        rw [div_mul_div_comm, one_mul, div_le_one (by positivity), hs, mul_add, mul_one, mul_one_div_cancel he.ne']; linarith
      calc _ = ‖x‖ * (1 / e * (1 / s)) + 1 / s := by ring
        _ ≤ ‖x‖ * 1 + 1 := by gcongr
        _ = _ := by ring
    have h7 := mul_le_mul h1 g2.2 g2.1 (by positivity)
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hlog (j : Fin d → ℤ) : -Real.log (l.real {j}) = ∑ i, -Real.log (geoWeight r (j i)) := by
    rw [l2, Real.log_prod (fun i _ => (hw _).ne'), Finset.sum_neg_distrib]
  set A := Real.log (2 * (1 + s)) with hA
  have hA0 : 0 ≤ A := Real.log_nonneg (by linarith)
  have hb (x : V) : -Real.log (l.real {cubeIndex b e x}) ≤ d * (A + (2 + ‖x‖ ^ 2)) := by
    rw [hlog]
    refine (Finset.sum_le_sum fun i _ => g5 x i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb0 (x : V) : 0 ≤ -Real.log (l.real {cubeIndex b e x}) := by
    rw [hlog]; exact Finset.sum_nonneg fun i _ => g4 _
  have hF : Integrable (fun x => (d : ℝ) * (A + (2 + ‖x‖ ^ 2))) q := ((integrable_const _).add ((integrable_const _).add hq)).const_mul _
  have hmeas : Measurable fun j : Fin d → ℤ => Real.log (l.real {j}) := measurable_of_countable _
  have hi' : Integrable (fun x => Real.log (l.real {cubeIndex b e x})) q := by
    refine hF.mono' (hmeas.comp hJ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [hb0 x])]
    exact hb x
  have hi : Integrable (fun j => Real.log (l.real {j})) (q.map (cubeIndex b e)) :=
    (integrable_map_measure hmeas.aestronglyMeasurable hJ.aemeasurable).2 hi'
  obtain ⟨r1, r2⟩ := entropy_le l1 (fun j => by rw [l2]; exact Finset.prod_pos fun i _ => hw _) hi
  have e1 (j : Fin d → ℤ) : (q.map (cubeIndex b e)).real {j} = q.real (cubeIndex b e ⁻¹' {j}) := map_measureReal_apply hJ (measurableSet_singleton j)
  simp only [e1] at r1 r2
  refine ⟨r1, r2.trans ?_⟩
  rw [integral_map hJ.aemeasurable hmeas.aestronglyMeasurable, ← integral_neg]
  refine (integral_mono hi'.neg hF hb).trans ?_
  have hF1 : ∫ x, (A + (2 + ‖x‖ ^ 2)) ∂q = A + (2 + ∫ x, ‖x‖ ^ 2 ∂q) := by
    have h1 : ∫ x, (2 + ‖x‖ ^ 2) ∂q = 2 + ∫ x, ‖x‖ ^ 2 ∂q := by
      rw [integral_add (integrable_const _) hq, integral_const, probReal_univ, one_smul]
    have h2 : Integrable (fun x : V => 2 + ‖x‖ ^ 2) q := (integrable_const _).add hq
    rw [integral_add (integrable_const _) h2, h1, integral_const, probReal_univ, one_smul]
  rw [integral_const_mul, hF1]
  have hL : A ≤ 2 + Real.log (1 + 1 / e) := by
    have h1 : 2 * (1 + s) ≤ 4 * (1 + 1 / e) := by rw [hs]; linarith [one_div_pos.2 he]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (x := 4) (by norm_num) (by positivity)] at h2
    have h3 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    linarith
  have hl0 : 0 ≤ Real.log (1 + 1 / e) := Real.log_nonneg (by linarith [one_div_pos.2 he])
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  rw [← hs] at hL hl0
  have h9 := mul_nonneg hM0 hl0
  calc A + (2 + ∫ x, ‖x‖ ^ 2 ∂q) ≤ (2 + Real.log s) + (2 + M) := by linarith
    _ ≤ (4 + M) * (1 + Real.log s) := by linarith

end SGF.CoolText
