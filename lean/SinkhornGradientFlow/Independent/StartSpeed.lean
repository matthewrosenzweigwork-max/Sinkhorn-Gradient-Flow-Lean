module

public import SinkhornGradientFlow.Independent.StartBarrier
public import SinkhornGradientFlow.Independent.StartField
public import SinkhornGradientFlow.Independent.StartRows
public import SinkhornGradientFlow.Flow.Lipschitz
public import SinkhornGradientFlow.Flow.Support

/-! # The radial speed of a centred curve near the origin (lines 17400 to 17459) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

lemma inner_parts (u v : EuclideanSpace ℝ (ι ⊕ Unit)) :
    ⟪u, v⟫ = ⟪firstPart u, firstPart v⟫ + lastPart u * lastPart v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]
  rw [mul_comm (lastPart u)]
  rfl

/-- the projection on the first coordinates, inside the whole space -/
@[expose] def firstL : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] EuclideanSpace ℝ (ι ⊕ Unit) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => withLast (firstPart u) 0
      map_add' := fun u v => by
        ext (i | i) <;> simp [withLast, joinE, firstPart]
      map_smul' := fun c u => by
        ext (i | i) <;> simp [withLast, joinE, firstPart] }

/-- the projection on the last coordinate -/
@[expose] def lastL : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] EuclideanSpace ℝ (ι ⊕ Unit) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => withLast 0 (lastPart u)
      map_add' := fun u v => by
        ext (i | i) <;> simp [withLast, joinE, lastPart]
      map_smul' := fun c u => by
        ext (i | i) <;> simp [withLast, joinE, lastPart] }

lemma firstL_apply (u : EuclideanSpace ℝ (ι ⊕ Unit)) : firstL u = withLast (firstPart u) 0 := rfl

lemma lastL_apply (u : EuclideanSpace ℝ (ι ⊕ Unit)) : lastL u = withLast 0 (lastPart u) := rfl

lemma firstPart_firstL (u : EuclideanSpace ℝ (ι ⊕ Unit)) : firstPart (firstL u) = firstPart u := rfl

lemma lastPart_firstL (u : EuclideanSpace ℝ (ι ⊕ Unit)) : lastPart (firstL u) = 0 := rfl

lemma firstPart_lastL (u : EuclideanSpace ℝ (ι ⊕ Unit)) : firstPart (lastL u) = 0 := rfl

lemma lastPart_lastL (u : EuclideanSpace ℝ (ι ⊕ Unit)) : lastPart (lastL u) = lastPart u := rfl

/-- `diag(b I, B²)` -/
@[expose] def sigmaL (b B : ℝ) : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] EuclideanSpace ℝ (ι ⊕ Unit) := b • firstL + B ^ 2 • lastL

lemma inner_sigmaL (b B : ℝ) (u v : EuclideanSpace ℝ (ι ⊕ Unit)) :
    ⟪sigmaL b B u, v⟫ = b * ⟪firstPart u, firstPart v⟫ + B ^ 2 * (lastPart u * lastPart v) := by
  rw [sigmaL, add_apply, smul_apply, smul_apply, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_parts (firstL u), inner_parts (lastL u), firstPart_firstL, lastPart_firstL,
    firstPart_lastL, lastPart_lastL, inner_zero_left, zero_mul, add_zero, zero_add]

lemma norm_parts_sq (u : EuclideanSpace ℝ (ι ⊕ Unit)) : ‖u‖ ^ 2 = ‖firstPart u‖ ^ 2 + lastPart u ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_parts, real_inner_self_eq_norm_sq, sq (lastPart u)]

lemma inner_sigmaL_self_le {b B : ℝ} (hbB : b ≤ 1) (hB1 : 1 < B ^ 2) (u : EuclideanSpace ℝ (ι ⊕ Unit)) :
    ⟪u, sigmaL b B u⟫ ≤ B ^ 2 * ‖u‖ ^ 2 := by
  rw [real_inner_comm, inner_sigmaL, real_inner_self_eq_norm_sq, norm_parts_sq, ← sq (lastPart u), mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hbB.trans hB1.le) (sq_nonneg _)) le_rfl

lemma norm_sigmaL_le {b B : ℝ} (hb : 0 ≤ b) (hbB : b ≤ 1) (hB1 : 1 < B ^ 2) (u : EuclideanSpace ℝ (ι ⊕ Unit)) :
    ‖sigmaL b B u‖ ≤ B ^ 2 * ‖u‖ := by
  have B0 : 0 ≤ B ^ 2 := sq_nonneg B
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg B0 (norm_nonneg u))).1 ?_
  have e1 : firstPart (sigmaL b B u) = b • firstPart u := by
    ext i
    simp [sigmaL, firstL_apply, lastL_apply, firstPart, withLast, joinE]
  have e2 : lastPart (sigmaL b B u) = B ^ 2 * lastPart u := by
    simp [sigmaL, firstL_apply, lastL_apply, lastPart, withLast, joinE]
  rw [mul_pow, norm_parts_sq, norm_parts_sq u, e1, e2, norm_smul, Real.norm_of_nonneg hb, mul_pow, mul_pow, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (hbB.trans hB1.le) 2) (sq_nonneg _)) le_rfl

/-- the radial excess is a nonnegative multiple of the projection -/
lemma exists_radProj_excess {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : ℝ} (ρ0 : 0 < ρ) (x : E) :
    ∃ c : ℝ, 0 ≤ c ∧ x - radProj ρ x = c • radProj ρ x := by
  rcases le_or_gt ‖x‖ ρ with h | h
  · exact ⟨0, le_rfl, by rw [radProj_of_le h, sub_self, zero_smul]⟩
  have x0 : 0 < ‖x‖ := ρ0.trans h
  have m : min 1 (ρ / ‖x‖) = ρ / ‖x‖ := min_eq_right ((div_le_one x0).2 h.le)
  refine ⟨‖x‖ / ρ - 1, sub_nonneg.2 ((one_le_div ρ0).2 h.le), ?_⟩
  have e : radProj ρ x = (ρ / ‖x‖) • x := by rw [radProj, m]
  rw [e, smul_smul]
  have p : (‖x‖ / ρ - 1) * (ρ / ‖x‖) = 1 - ρ / ‖x‖ := by
    have a := ρ0.ne'
    have b := x0.ne'
    field_simp
  rw [p, sub_smul, one_smul]

/-- the outward component of `diag(bI, B²)` at the radial projection -/
lemma inner_excess_sigmaL_le {b B ρ : ℝ} (hbB : b ≤ 1) (hB1 : 1 < B ^ 2) (ρ0 : 0 < ρ)
    (x : EuclideanSpace ℝ (ι ⊕ Unit)) :
    ⟪x - radProj ρ x, sigmaL b B (radProj ρ x)⟫ ≤ B ^ 2 * ρ * ‖x - radProj ρ x‖ := by
  obtain ⟨c, c0, e⟩ := exists_radProj_excess ρ0 x
  have key := inner_sub_radProj ρ0.le x
  set P := radProj ρ x with hP
  rw [mul_assoc, ← key, e, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have := mul_le_mul_of_nonneg_left (inner_sigmaL_self_le hbB hB1 P) c0
  linear_combination this

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma integral_condMeanLp (ε : Coeff) (ν : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)))
    (X : Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) : ∫ ω, condMeanLp ε ν X ω ∂P = ∫ y, y ∂ν.meas := by
  have m := measurePreserving_lawOf X
  have i := integral_map (μ := P) m.measurable.aemeasurable
    (f := condMean ε (lawOf X) ν) (measurable_condMean ε (lawOf X) ν).aestronglyMeasurable
  rw [m.map_eq] at i
  rw [integral_congr_ae (coeFn_condMeanLp ε ν X), ← i, integral_condMean]

lemma integral_drift (ε : Coeff) (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)))
    (X : Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) :
    ∫ ω, drift ε p X ω ∂P = (∫ y, y ∂p.meas) - ∫ ω, X ω ∂P := by
  have m := measurePreserving_lawOf X
  have i := integral_map (μ := P) m.measurable.aemeasurable
    (f := fun y : EuclideanSpace ℝ (ι ⊕ Unit) => y) aestronglyMeasurable_id
  rw [m.map_eq] at i
  have e : ∫ ω, drift ε p X ω ∂P = ∫ ω, (condMeanLp ε p X ω - condMeanLp ε (lawOf X) X ω) ∂P :=
    integral_congr_ae (Lp.coeFn_sub _ _)
  rw [e, integral_sub ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
    integral_condMeanLp, integral_condMeanLp, i]

/-- the pairing with a constant -/
lemma inner_const_toLp (c : EuclideanSpace ℝ (ι ⊕ Unit)) (F : Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) :
    ⟪(memLp_const c : MemLp (fun _ : Ω => c) 2 P).toLp _, F⟫ = ⟪c, ∫ ω, F ω ∂P⟫ := by
  rw [L2.inner_def, ← integral_inner ((Lp.memLp F).integrable one_le_two)]
  refine integral_congr_ae ((MemLp.coeFn_toLp (memLp_const c : MemLp (fun _ : Ω => c) 2 P)).mono fun ω h => ?_)
  dsimp only
  rw [h]

/-- the drift is one-sided Lipschitz -/
lemma inner_sub_drift_le {m : ℝ} (hm : 0 < m) {ε : Coeff} {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
    (hp : IsStronglyLogConcave m p) (X Z : Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) :
    ⟪X - Z, ε.1 • drift ε p X - ε.1 • drift ε p Z⟫ ≤ m⁻¹ * ‖X - Z‖ ^ 2 := by
  have self := inner_sub_selfMean_sub_nonneg ε X Z
  have cross := norm_condMeanLp_sub_le (ε := ε) hm hp X Z
  have c : ⟪X - Z, condMeanLp ε p X - condMeanLp ε p Z⟫ ≤ (m * ε.1)⁻¹ * ‖X - Z‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left cross (norm_nonneg _)).trans_eq (by ring))
  have e : drift ε p X - drift ε p Z = (condMeanLp ε p X - condMeanLp ε p Z)
      - (condMeanLp ε (lawOf X) X - condMeanLp ε (lawOf Z) Z) := by
    rw [drift, drift]
    abel
  rw [← smul_sub, real_inner_smul_right, e, inner_sub_right]
  have h := mul_le_mul_of_nonneg_left (show ⟪X - Z, condMeanLp ε p X - condMeanLp ε p Z⟫
      - ⟪X - Z, condMeanLp ε (lawOf X) X - condMeanLp ε (lawOf Z) Z⟫ ≤ (m * ε.1)⁻¹ * ‖X - Z‖ ^ 2 by linarith) ε.2.le
  refine h.trans_eq ?_
  have := ε.2.ne'
  field_simp

/-- **the radial speed**: for a centred `X`, the excess over the ball of radius `ρ` moves at most as fast as `diag(bI, B²)`
allows, up to the error `δ` of the field on centred sources in the ball of radius `2ρ` -/
lemma radial_speed {m b B ρ ρ' δ : ℝ} (hm : 0 < m) (hb : 0 ≤ b) (hbB : b ≤ 1) (hB1 : 1 < B ^ 2) (ρ0 : 0 < ρ)
    {ε : Coeff} {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))} (hp : IsStronglyLogConcave m p) (mean : ∫ y, y ∂p.meas = 0)
    (field : ∀ Z : Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P, ∫ ω, Z ω ∂P = 0 → ∀ r, r ≤ 2 * ρ → (∀ᵐ ω ∂P, ‖Z ω‖ ≤ r) →
      0 < r → ∀ᵐ ω ∂P, ‖ε.1 • drift ε p Z ω - sigmaL b B (Z ω)‖ ≤ δ)
    (hρ : B ^ 2 * ρ + δ ≤ ρ') (X Q : Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) (hX : ∫ ω, X ω ∂P = 0)
    (hQ : Q =ᵐ[P] fun ω => radProj ρ (X ω)) :
    2 * ⟪X - Q, ε.1 • drift ε p X - (ρ' / ρ) • Q⟫ ≤ 2 * (4 * m⁻¹ + B ^ 2) * ‖X - Q‖ ^ 2 := by
  set μ := ∫ ω, Q ω ∂P with hμ
  set M := (memLp_const μ : MemLp (fun _ : Ω => μ) 2 P).toLp _ with hM
  set Z := Q - M with hZ
  have iX : Integrable (fun ω => X ω) P := (Lp.memLp X).integrable one_le_two
  have iQ : Integrable (fun ω => Q ω) P := (Lp.memLp Q).integrable one_le_two
  have cM : M =ᵐ[P] fun _ => μ := MemLp.coeFn_toLp _
  have cZ : Z =ᵐ[P] fun ω => Q ω - μ := by
    filter_upwards [Lp.coeFn_sub Q M, cM] with ω h1 h2
    rw [hZ, h1, Pi.sub_apply, h2]
  have zZ : ∫ ω, Z ω ∂P = 0 := by
    rw [integral_congr_ae cZ, integral_sub iQ (integrable_const _), integral_const, probReal_univ, one_smul, ← hμ,
      sub_self]
  have nXQ : ∀ᵐ ω ∂P, ‖(X - Q) ω‖ = ‖X ω - radProj ρ (X ω)‖ ∧ (X - Q) ω = X ω - radProj ρ (X ω) := by
    filter_upwards [Lp.coeFn_sub X Q, hQ] with ω h1 h2
    have : (X - Q) ω = X ω - radProj ρ (X ω) := by rw [h1, Pi.sub_apply, h2]
    exact ⟨by rw [this], this⟩
  set N := ∫ ω, ‖(X - Q) ω‖ ∂P with hN
  have iN : Integrable (fun ω => ‖(X - Q) ω‖) P := ((Lp.memLp (X - Q)).integrable one_le_two).norm
  have N0 : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have NL : N ≤ ‖X - Q‖ := by
    have i1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 P := memLp_const _
    have i2 : MemLp (fun ω => ‖(X - Q) ω‖) 2 P := (Lp.memLp (X - Q)).norm
    have h := real_inner_le_norm (i1.toLp _) (i2.toLp _)
    have e1 : ⟪i1.toLp _, i2.toLp _⟫ = N := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [i1.coeFn_toLp, i2.coeFn_toLp] with ω a c
      rw [a, c, RCLike.inner_apply, conj_trivial, mul_one]
    have n1 : ‖i1.toLp _‖ = 1 := by
      rw [Lp.norm_toLp, eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow,
        mul_one, toReal_enorm, norm_one]
    have n2 : ‖i2.toLp _‖ = ‖X - Q‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact congrArg _ (eLpNorm_norm _ (Lp.aestronglyMeasurable _))
    rwa [e1, n1, n2, one_mul] at h
  have μN : ‖μ‖ ≤ N := by
    have e : μ = ∫ ω, -((X - Q) ω) ∂P := by
      have : ∫ ω, -((X - Q) ω) ∂P = ∫ ω, (Q ω - X ω) ∂P :=
        integral_congr_ae ((Lp.coeFn_sub X Q).mono fun ω h => by
          dsimp only
          rw [h, Pi.sub_apply, neg_sub])
      rw [this, integral_sub iQ iX, hX, sub_zero]
    rw [e]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_neg, hN])
  have Qρ : ∀ᵐ ω ∂P, ‖Q ω‖ ≤ ρ := hQ.mono fun ω h => by
    rw [h]
    exact norm_radProj_le ρ0.le _
  have μρ : ‖μ‖ ≤ ρ := by
    refine (norm_integral_le_of_norm_le_const (C := ρ) Qρ).trans_eq ?_
    rw [probReal_univ, mul_one]
  have nM : ‖M‖ = ‖μ‖ := by
    rw [hM, Lp.norm_toLp, eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow,
      mul_one, toReal_enorm]
  set F := fun Y : Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P => ε.1 • drift ε p Y with hF
  have iF : ∀ Y, ∫ ω, Y ω ∂P = 0 → ⟪M, F Y⟫ = 0 := fun Y hY => by
    have e : ∫ ω, F Y ω ∂P = 0 := by
      rw [integral_congr_ae (Lp.coeFn_smul ε.1 (drift ε p Y))]
      simp only [Pi.smul_apply]
      rw [integral_smul, integral_drift, mean, hY, sub_zero, smul_zero]
    rw [hM, inner_const_toLp, e, inner_zero_right]
  have XZ : X - Z = (X - Q) + M := by
    rw [hZ]
    abel
  have nXZ : ‖X - Z‖ ≤ 2 * ‖X - Q‖ := by
    rw [XZ]
    refine (norm_add_le _ _).trans ?_
    rw [nM]
    linarith
  have os : ⟪X - Z, F X - F Z⟫ ≤ m⁻¹ * ‖X - Z‖ ^ 2 := inner_sub_drift_le hm hp X Z
  have split : ⟪X - Q, F X⟫ = ⟪X - Z, F X - F Z⟫ + ⟪X - Q, F Z⟫ := by
    have a : ⟪X - Z, F X⟫ = ⟪X - Q, F X⟫ := by rw [XZ, inner_add_left, iF X hX, add_zero]
    have c : ⟪X - Z, F Z⟫ = ⟪X - Q, F Z⟫ := by rw [XZ, inner_add_left, iF Z zZ, add_zero]
    rw [inner_sub_right, a, c]
    ring
  -- the field on the centred projection
  have Zr : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ ρ + ‖μ‖ := by
    filter_upwards [cZ, Qρ] with ω h1 h2
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add h2 le_rfl)
  have fz := field Z zZ (ρ + ‖μ‖) (by linarith) Zr (add_pos_of_pos_of_nonneg ρ0 (norm_nonneg _))
  have FZ : ⟪X - Q, F Z⟫ ≤ (B ^ 2 * ρ + B ^ 2 * ‖μ‖ + δ) * N := by
    rw [L2.inner_def, hN, ← integral_const_mul]
    refine integral_mono_ae (L2.integrable_inner _ _) (iN.const_mul _) ?_
    filter_upwards [nXQ, cZ, fz, hQ, Lp.coeFn_smul ε.1 (drift ε p Z)] with ω h1 h2 h3 h4 h5
    have e : F Z ω = sigmaL b B (radProj ρ (X ω)) - sigmaL b B μ + (ε.1 • drift ε p Z ω - sigmaL b B (Z ω)) := by
      rw [hF]
      dsimp only
      rw [h5, Pi.smul_apply, h2, h4, map_sub]
      abel
    change ⟪(X - Q) ω, F Z ω⟫ ≤ (B ^ 2 * ρ + B ^ 2 * ‖μ‖ + δ) * ‖(X - Q) ω‖
    rw [e, h1.2, inner_add_right, inner_sub_right]
    have a := inner_excess_sigmaL_le (b := b) (B := B) hbB hB1 ρ0 (X ω)
    have c := (abs_le.1 (abs_real_inner_le_norm (X ω - radProj ρ (X ω)) (sigmaL b B μ))).1
    have d := real_inner_le_norm (X ω - radProj ρ (X ω)) (ε.1 • drift ε p Z ω - sigmaL b B (Z ω))
    have c' := mul_le_mul_of_nonneg_left (norm_sigmaL_le hb hbB hB1 μ) (norm_nonneg (X ω - radProj ρ (X ω)))
    have d' := mul_le_mul_of_nonneg_left h3 (norm_nonneg (X ω - radProj ρ (X ω)))
    linear_combination a + c + d + c' + d'
  have QQ : ⟪X - Q, (ρ' / ρ) • Q⟫ = ρ' * N := by
    have e : ⟪X - Q, Q⟫ = ρ * N := by
      rw [L2.inner_def, hN, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [nXQ, hQ] with ω h1 h2
      rw [h1.1, h1.2, h2, inner_sub_radProj ρ0.le]
    rw [real_inner_smul_right, e]
    have := ρ0.ne'
    field_simp
  have mi : 0 ≤ m⁻¹ := inv_nonneg.2 hm.le
  have t1 : ⟪X - Z, F X - F Z⟫ ≤ 4 * m⁻¹ * ‖X - Q‖ ^ 2 := by
    refine os.trans ?_
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nXZ 2) mi
    linear_combination this
  have t2 : B ^ 2 * ‖μ‖ * N ≤ B ^ 2 * ‖X - Q‖ ^ 2 := by
    rw [mul_assoc, sq ‖X - Q‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (μN.trans NL) NL N0 (norm_nonneg _)) (sq_nonneg B)
  have t3 := mul_le_mul_of_nonneg_right hρ N0
  have e : ⟪X - Q, F X - (ρ' / ρ) • Q⟫ = ⟪X - Z, F X - F Z⟫ + ⟪X - Q, F Z⟫ - ρ' * N := by
    rw [inner_sub_right, split, QQ]
  change 2 * ⟪X - Q, F X - (ρ' / ρ) • Q⟫ ≤ _
  rw [e]
  linear_combination 2 * t1 + 2 * FZ + 2 * t2 + 2 * t3

end SGF.StartText
