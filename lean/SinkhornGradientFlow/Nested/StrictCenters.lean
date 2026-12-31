module
public import SinkhornGradientFlow.Strict.CenterOperator
public import SinkhornGradientFlow.Strict.Labels
public import SinkhornGradientFlow.Flow.Isometry

/-! # N130 (eq:strict-center), l. 5535, in one theorem, and N131, the affine lower bound, l. 5619 -/
/-! Also l. 5554–5560, 5573–5574 and 5641–5644. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {n : ℕ} {a : Weights n} {z : Fin n → V} {κ : ℝ}

/-- (eq:strict-center), l. 5535, in one theorem -/
theorem strict_centers (hp : HasGaussianMoment p.meas) (hs : IsStrictEquilibrium ε p z a.1 (discrete a z) κ) :
    HasFDerivAt (centerVelocity ε p a) (fderiv ℝ (centerVelocity ε p a) z) z ∧
    (∀ b c : Fin n → V, ∑ i, a.1 i * ⟪fderiv ℝ (centerVelocity ε p a) z b i, c i⟫ =
      ∑ i, a.1 i * ⟪b i, fderiv ℝ (centerVelocity ε p a) z c i⟫) ∧
    ∀ b : Fin n → V, ∑ i, a.1 i * ⟪b i, fderiv ℝ (centerVelocity ε p a) z b i⟫ ≤
        ∑ i, a.1 i * ⟪b i, fderiv ℝ (velocity ε (discrete a z) p) (z i) (b i)⟫ ∧
      ∑ i, a.1 i * ⟪b i, fderiv ℝ (velocity ε (discrete a z) p) (z i) (b i)⟫ ≤ -κ * weightedNorm a b ^ 2 := by
  have ha := hs.weight_pos
  refine ⟨hasFDerivAt_centerVelocity ε p ha z, fun b c => ?_, fun b => ⟨?_, ?_⟩⟩
  · have h := weightedForm_fderiv_comm ε p ha z b c
    rw [weightedForm_apply, weightedForm_apply] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  · have h := weightedForm_fderiv_le ε hp ha z b
    rw [weightedForm_apply] at h
    simpa only [real_inner_comm] using h
  · rw [weightedNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_left (hs.strict i (b i)) (ha i).le
    rw [real_inner_comm]
    linarith

/-- l. 5555–5559: the quadratic form of the derivative in the potentials -/
theorem labelSystem_quadratic (ε : Coeff) (ν : PTwo V) (a : Weights n) (z : (Fin n → V) × (Fin n → ℝ)) {c : Fin n → ℝ}
    (hc : ∑ i, c i = 0) :
    ∑ i, c i * (fderiv ℝ (labelSystem ε ν a) z (0, c)) i =
        ∫ y, ∑ i, labelProb ε z y i * (c i - ∑ j, labelProb ε z y j * c j) ^ 2 ∂ν.meas ∧
      (c ≠ 0 → 0 < ∑ i, c i * (fderiv ℝ (labelSystem ε ν a) z (0, c)) i) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    exact ⟨by simp, fun h => absurd (funext fun i => i.elim0) h⟩
  have : NeZero n := ⟨h0.ne'⟩
  set m : V → ℝ := fun y => ∑ j, labelProb ε z y j * c j with hm
  have hs : ∀ y, ∑ i, labelProb ε z y i = 1 := fun y => sum_softmax _
  have hp : ∀ y i, 0 < labelProb ε z y i := fun y i => labelProb_pos ε z y i
  have hmc : Continuous m := continuous_finsetSum _ fun j _ => (continuous_labelProb ε z j).mul continuous_const
  have hmb : ∀ y, |m y| ≤ ‖c‖ := fun y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j, labelProb ε z y j * ‖c‖ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_pos (hp y j)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c j) (hp y j).le
      _ = ‖c‖ := by rw [← Finset.sum_mul, hs, one_mul]
  have hb : ∀ i y, |c i - m y| ≤ 2 * ‖c‖ := fun i y =>
    (abs_sub _ _).trans (by have := norm_le_pi_norm c i; have := hmb y; rw [Real.norm_eq_abs] at *; linarith)
  have hi : ∀ i, Integrable (fun y => labelProb ε z y i * (c i - m y)) ν.meas := fun i =>
    integrable_labelProb_mul ε z i (by fun_prop) (hb i)
  have e1 : ∀ i, (fderiv ℝ (labelSystem ε ν a) z (0, c)) i = ∫ y, labelProb ε z y i * (c i - m y) ∂ν.meas := fun i => by
    have := fderiv_labelSystem_inr ε ν a z c i
    rw [hc, mul_zero, add_zero] at this
    exact this
  have e2 : ∑ i, c i * (fderiv ℝ (labelSystem ε ν a) z (0, c)) i =
      ∫ y, ∑ i, labelProb ε z y i * (c i - m y) ^ 2 ∂ν.meas := by
    simp only [e1, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (hi i).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h1 : ∑ i, labelProb ε z y i * (c i - m y) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
      exact sub_self _
    calc ∑ i, c i * (labelProb ε z y i * (c i - m y)) = ∑ i, labelProb ε z y i * (c i - m y) ^ 2 +
          m y * ∑ i, labelProb ε z y i * (c i - m y) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [h1, mul_zero, add_zero]
  refine ⟨e2, fun h => ?_⟩
  rw [e2]
  have hpos : ∀ y, 0 < ∑ i, labelProb ε z y i * (c i - m y) ^ 2 := fun y => by
    refine (Finset.sum_nonneg fun i _ => mul_nonneg (hp y i).le (sq_nonneg _)).lt_of_ne fun h2 => h ?_
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp y i).le (sq_nonneg _)).1 h2.symm
    have h4 : ∀ i, c i = m y := fun i => by
      have := (mul_eq_zero.1 (h3 i (Finset.mem_univ i))).resolve_left (hp y i).ne'
      nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
    have h5 : (n : ℝ) * m y = 0 := by simpa [h4] using hc
    have h6 := (mul_eq_zero.1 h5).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne n))
    exact funext fun i => (h4 i).trans h6
  have hI : Integrable (fun y => ∑ i, labelProb ε z y i * (c i - m y) ^ 2) ν.meas :=
    integrable_finsetSum _ fun i _ => integrable_labelProb_mul ε z i (by fun_prop) (C := (2 * ‖c‖) ^ 2) fun y => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i y) 2
  rw [integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) hI]
  rw [show Function.support (fun y => ∑ i, labelProb ε z y i * (c i - m y) ^ 2) = univ from
    eq_univ_of_forall fun y => (hpos y).ne']
  simp

/-- l. 5573–5574: the second derivative of the divergence in the centres -/
theorem iteratedFDeriv_two_sinkhornDiv_discrete (ε : Coeff) (p : PTwo V) (ha : ∀ i, 0 < a.1 i) (u b c : Fin n → V) :
    iteratedFDeriv ℝ 2 (fun u : Fin n → V => sinkhornDiv ε (discrete a u) p) u ![b, c] =
      -∑ i, a.1 i * ⟪b i, fderiv ℝ (centerVelocity ε p a) u c i⟫ := by
  have e : fderiv ℝ (fun u : Fin n → V => sinkhornDiv ε (discrete a u) p) =
      fun u => -weightedForm V a (centerVelocity ε p a u) := funext fun u => (hasFDerivAt_sinkhornDiv_discrete ε p a u).fderiv
  rw [iteratedFDeriv_two_apply, e]
  have h : HasFDerivAt (fun u => -weightedForm V a (centerVelocity ε p a u))
      (-(weightedForm V a ∘L fderiv ℝ (centerVelocity ε p a) u)) u :=
    ((weightedForm V a).hasFDerivAt.comp u (hasFDerivAt_centerVelocity ε p ha u)).neg
  rw [h.fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_apply, ContinuousLinearMap.comp_apply]
  rw [weightedForm_fderiv_comm ε p ha u b c, weightedForm_apply]
  simp only [real_inner_comm]

/-- the affine lower bound, l. 5619–5624; `H_* = ε log(G_s/F_*)` is `rowPotential ε s f - rowPotential ε p g` -/
theorem sinkhornDiv_affine_lower (hp : HasGaussianMoment p.meas) {s : PTwo V} {f φ g : V → ℝ} (hf : IsDualPair ε s s f f)
    (h : IsDualPair ε s p φ g) :
    (∀ x, HasFDerivAt (fun x => rowPotential ε s f x - rowPotential ε p g x) (-innerSL ℝ (velocity ε s p x)) x) ∧
    ∀ (N : ℕ) (c : Weights N) (u : Fin N → V),
      ∫ x, (rowPotential ε s f x - rowPotential ε p g x) ∂(discrete c u).meas -
          ∫ x, (rowPotential ε s f x - rowPotential ε p g x) ∂s.meas ≤
        sinkhornDiv ε (discrete c u) p - sinkhornDiv ε s p := by
  refine ⟨fun x => ((hf.hasFDerivAt_rowPotential (.inr rfl) x).sub (h.hasFDerivAt_rowPotential (.inl hp) x)).congr_fderiv (by
      rw [velocity, map_sub, neg_sub]), fun N c u => ?_⟩
  have k5 := hf.le_payoff_discrete_self c u
  have k6 := payoff_discrete_le h.measurable_right h.integrable.2 (fun x => (h.rowFinite (.inl hp) x).1) c u
  have e1 := hf.rowPotential_ae_eq
  have e2 := h.rowPotential_ae_eq
  have i1 : Integrable (rowPotential ε s f) s.meas := hf.integrable.1.congr e1.symm
  have i2 : Integrable (rowPotential ε p g) s.meas := h.integrable.1.congr e2.symm
  have k3 := (payoff_spec ε s s).1 f f hf
  have k4 := (payoff_spec ε s p).1 φ g h
  rw [integral_sub i1 i2, integral_congr_ae e1, integral_congr_ae e2,
    integral_sub (integrable_discrete c u _) (integrable_discrete c u _), integral_discrete, integral_discrete]
  simp only [sinkhornDiv_eq_payoff]
  linarith

/-- l. 5641–5644: a common translation of the centres -/
theorem centers_add_const (ε : Coeff) (ha : ∀ i, 0 < a.1 i) (u : Fin n → V) (v : V) (i : Fin n) :
    condMean ε (discrete a fun j => u j + v) p (u i + v) = condMean ε (discrete a u) p (u i) ∧
    condMean ε (discrete a fun j => u j + v) (discrete a fun j => u j + v) (u i + v) =
      condMean ε (discrete a u) (discrete a u) (u i) + v := by
  constructor
  · obtain ⟨b, hb⟩ := exists_labelSystem_eq_zero ε p ha u
    have e : ∀ y, labelProb ε (fun j => u j + v, b) y = labelProb ε (u, b) y := fun y => funext fun k => by
      have h1 : ∀ j, Real.exp (⟪u j + v, y⟫ / ε.1 + b j) = Real.exp (⟪v, y⟫ / ε.1) * Real.exp (⟪u j, y⟫ / ε.1 + b j) := fun j => by
        rw [← Real.exp_add, inner_add_left]; congr 1; ring
      simp only [labelProb, softmax, exponentMap_apply, h1, ← Finset.mul_sum]
      exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
    have hb' : labelSystem ε p a (fun j => u j + v, b) = 0 := by
      rw [← hb]; funext k; simp only [labelSystem, e]
    rw [condMean_eq_of_labelSystem ha hb i]
    exact (condMean_eq_of_labelSystem ha hb' i).trans (by simp only [e])
  · set T : V ≃ᵃⁱ[ℝ] V := (AffineIsometryEquiv.vaddConst ℝ v) with hT
    have e : PTwo.mapIso T (discrete a u) = discrete a fun j => u j + v := by
      refine PTwo.ext_meas ?_
      refine Measure.ext_of_lintegral _ fun F hF => ?_
      rw [PTwo.mapIso_meas, lintegral_map hF T.continuous.measurable, discrete_meas, discrete_meas,
        lintegral_weightedPoints a.1 u (F := fun x => F (T x)) (hF.comp T.continuous.measurable), lintegral_weightedPoints _ _ hF]
      rfl
    have h := condMean_mapIso (q := discrete a u) (ν := discrete a u) T ε (.inr rfl) (u i)
    rw [e] at h
    simpa [hT] using h

/-- l. 5644: `Λ_* ≥ 1` -/
theorem one_le_forceBound [Nontrivial V] (ε : Coeff) (p : PTwo V) (ha : ∀ i, 0 < a.1 i) (z : Fin n → V) :
    1 ≤ forceBound ε p a z := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 : HasDerivAt (fun t : ℝ => centerVelocity ε p a (z + t • fun _ => v)) (-fun _ => v) 0 := by
    have e : (fun t : ℝ => centerVelocity ε p a (z + t • fun _ => v)) = fun t : ℝ => centerVelocity ε p a z - t • fun _ => v := by
      funext t i
      have := centers_add_const (p := p) ε ha z (t • v) i
      simp only [centerVelocity, velocity, Pi.sub_apply, Pi.smul_apply]
      change condMean ε (discrete a fun j => z j + t • v) p (z i + t • v) -
        condMean ε (discrete a fun j => z j + t • v) (discrete a fun j => z j + t • v) (z i + t • v) = _
      rw [this.1, this.2]; abel
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fun _ : Fin n => v)).const_sub (centerVelocity ε p a z)
  have hl : HasDerivAt (fun t : ℝ => z + t • fun _ : Fin n => v) (fun _ => v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fun _ : Fin n => v)).const_add z
  have h2 := (hasFDerivAt_centerVelocity ε p ha (z + (0 : ℝ) • fun _ : Fin n => v)).comp_hasDerivAt (0 : ℝ) hl
  rw [zero_smul, add_zero] at h2
  have h3 : fderiv ℝ (centerVelocity ε p a) z (fun _ => v) = -fun _ => v := h2.unique h1
  have h4 := weightedNorm_fderiv_le ε p ha z fun _ => v
  have h5 : weightedNorm a (fun _ : Fin n => v) = ‖v‖ := by
    rw [weightedNorm, ← Finset.sum_mul, a.2.2, one_mul, Real.sqrt_sq (norm_nonneg v)]
  have h6 : weightedNorm a (-fun _ : Fin n => v) = ‖v‖ := by
    rw [← h5, weightedNorm, weightedNorm]; simp
  rw [h3, h6, h5] at h4
  exact le_of_mul_le_mul_right (by simpa using h4) (norm_pos_iff.2 hv)

end SGF
