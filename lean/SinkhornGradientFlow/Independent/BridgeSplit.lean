module
public import SinkhornGradientFlow.Independent.BridgeDefs
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess

/-! # Splitting the standard bridge at one time (manuscript, Appendix A, l. 11413–11421)

Helper result of row N246: a standard bridge is put together from its value `ζ` at the time `τ`, which is a centred
Gaussian variable of variance `τ(1-τ)`, and two independent rescaled standard bridges -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

/-- the path with value `ζ` at `τ`, built from two paths `β₁`, `β₂` run at the speeds of the two pieces -/
def glue {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (p : ℝ × C(I, ℝ) × C(I, ℝ)) : C(I, ℝ) where
  toFun t := if (t : ℝ) ≤ τ then
      (t : ℝ) / τ * p.1 + √τ * (p.2.1 (projIcc 0 1 zero_le_one ((t : ℝ) / τ)) -
        (t : ℝ) / τ * p.2.1 (projIcc 0 1 zero_le_one 1))
    else (1 - (t : ℝ)) / (1 - τ) * p.1 + √(1 - τ) * (p.2.2 (projIcc 0 1 zero_le_one (((t : ℝ) - τ) / (1 - τ))) -
        (1 - ((t : ℝ) - τ) / (1 - τ)) * p.2.2 (projIcc 0 1 zero_le_one 0))
  continuous_toFun := by
    have c1 := p.2.1.continuous
    have c2 := p.2.2.continuous
    have cp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtypeVal continuous_const fun t ht => ?_
    have h1 : τ / τ = 1 := div_self hτ.1.ne'
    have h2 : (1 - τ) / (1 - τ) = 1 := div_self (sub_pos.2 hτ.2).ne'
    rw [ht, h1, sub_self, zero_div, h2]
    ring

theorem measurable_glue {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) : Measurable (glue hτ) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have a (s : I) : Measurable fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.1 s :=
    (ContinuousMap.measurable_eval s).comp (measurable_fst.comp measurable_snd)
  have b (s : I) : Measurable fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.2 s :=
    (ContinuousMap.measurable_eval s).comp (measurable_snd.comp measurable_snd)
  simp only [glue, ContinuousMap.coe_mk]
  split_ifs
  · exact (measurable_fst.const_mul _).add (((a _).sub ((a _).const_mul _)).const_mul _)
  · exact (measurable_fst.const_mul _).add (((b _).sub ((b _).const_mul _)).const_mul _)

/-- a Gaussian law after a measure-preserving map -/
theorem hasGaussianLaw_comp {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {P : Measure Ω} {Q : Measure Ω'} {Z : Ω' → E}
    (hZ : HasGaussianLaw Z Q) {φ : Ω → Ω'} (hφ : MeasurePreserving φ P Q) : HasGaussianLaw (fun ω => Z (φ ω)) P := by
  have m : AEMeasurable Z (P.map φ) := by rw [hφ.map_eq]; exact hZ.aemeasurable
  refine ⟨m.comp_aemeasurable hφ.measurable.aemeasurable, ?_⟩
  have e : P.map (fun ω => Z (φ ω)) = Q.map Z := by
    rw [← hφ.map_eq, AEMeasurable.map_map_of_aemeasurable m hφ.measurable.aemeasurable]; rfl
  rw [e]
  exact hZ.isGaussian_map

/-- **The splitting at `τ`** -/
theorem map_glue {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ((gaussianReal 0 (τ * (1 - τ)).toNNReal).prod
        (standardBrownianBridgeMeasure.prod standardBrownianBridgeMeasure)).map (glue hτ) =
      standardBrownianBridgeMeasure := by
  set γ := gaussianReal 0 (τ * (1 - τ)).toNNReal with hγ
  set β := standardBrownianBridgeMeasure with hβ
  set ν := γ.prod (β.prod β) with hν
  have τ0 := hτ.1
  have τ1 : 0 < 1 - τ := sub_pos.2 hτ.2
  refine eq_standardBrownianBridgeMeasure_iff.2 fun m s => ?_
  set pr : ℝ → I := projIcc 0 1 zero_le_one with hpr
  set u : Fin m → ℝ := fun i => (s i : ℝ) / τ with hu
  set w : Fin m → ℝ := fun i => ((s i : ℝ) - τ) / (1 - τ) with hw
  set A : Fin m → ℝ := fun i => if (s i : ℝ) ≤ τ then u i else (1 - (s i : ℝ)) / (1 - τ) with hA
  set c1 : Fin m → ℝ := fun i => if (s i : ℝ) ≤ τ then √τ else 0 with hc1
  set c2 : Fin m → ℝ := fun i => if (s i : ℝ) ≤ τ then 0 else √(1 - τ) with hc2
  set X : Fin m → ℝ × C(I, ℝ) × C(I, ℝ) → ℝ := fun i p =>
    A i * p.1 + c1 i * p.2.1 (pr (u i)) + c2 i * p.2.2 (pr (w i)) with hX
  -- the values of the glued path are those of `X`
  have ae : ∀ᵐ p ∂ν, ∀ i, glue hτ p (s i) = X i p := by
    have z : ∀ᵐ q ∂β.prod β, q.1 (pr 1) = 0 ∧ q.2 (pr 0) = 0 := by
      have p1 : pr 1 = 1 := projIcc_right zero_le_one
      have p0 : pr 0 = 0 := projIcc_left zero_le_one
      rw [p1, p0]
      exact (Measure.quasiMeasurePreserving_fst.ae ae_eval_one_standardBrownianBridgeMeasure).and
        (Measure.quasiMeasurePreserving_snd.ae ae_eval_zero_standardBrownianBridgeMeasure)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae z] with p hp i
    simp only [glue, ContinuousMap.coe_mk, hX, hA, hc1, hc2, hu, hw, ← hpr]
    split_ifs
    · rw [hp.1]; ring
    · rw [hp.2]; ring
  -- `X` is a Gaussian vector
  have mX (i : Fin m) : Measurable (X i) := by
    have a : Measurable fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.1 (pr (u i)) :=
      (ContinuousMap.measurable_eval _).comp (measurable_fst.comp measurable_snd)
    have b : Measurable fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.2 (pr (w i)) :=
      (ContinuousMap.measurable_eval _).comp (measurable_snd.comp measurable_snd)
    exact ((measurable_fst.const_mul _).add (a.const_mul _)).add (b.const_mul _)
  have gp := isGaussianProcess_eval_standardBrownianBridgeMeasure
  have all (v : Fin m → I) : HasGaussianLaw (fun (x : C(I, ℝ)) (i : Fin m) => x (v i)) β :=
    ((gp.comp_right v).hasGaussianLaw Finset.univ).map (LinearMap.toContinuousLinearMap
      (LinearMap.funLeft ℝ ℝ fun i : Fin m => (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin m)))))
  have g1 : HasGaussianLaw (fun (x : C(I, ℝ)) (i : Fin m) => x (pr (u i))) β := all fun i => pr (u i)
  have g2 : HasGaussianLaw (fun (x : C(I, ℝ)) (i : Fin m) => x (pr (w i))) β := all fun i => pr (w i)
  have g0 : HasGaussianLaw (fun x : ℝ => x) γ := IsGaussian.hasGaussianLaw_id
  have m1 : Measurable fun (x : C(I, ℝ)) (i : Fin m) => x (pr (u i)) :=
    measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval _
  have m2 : Measurable fun (x : C(I, ℝ)) (i : Fin m) => x (pr (w i)) :=
    measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval _
  have g12 : HasGaussianLaw (fun q : C(I, ℝ) × C(I, ℝ) =>
      ((fun i => q.1 (pr (u i))), fun i => q.2 (pr (w i)))) (β.prod β) := by
    refine IndepFun.hasGaussianLaw ?_ ?_ (indepFun_prod m1 m2)
    · exact hasGaussianLaw_comp g1 measurePreserving_fst
    · exact hasGaussianLaw_comp g2 measurePreserving_snd
  have g012 : HasGaussianLaw (fun p : ℝ × C(I, ℝ) × C(I, ℝ) =>
      (p.1, ((fun i => p.2.1 (pr (u i))), fun i => p.2.2 (pr (w i))))) ν := by
    refine IndepFun.hasGaussianLaw ?_ ?_ (indepFun_prod measurable_id (m1.comp measurable_fst |>.prodMk (m2.comp measurable_snd)))
    · exact hasGaussianLaw_comp g0 measurePreserving_fst
    · exact hasGaussianLaw_comp g12 measurePreserving_snd
  have gX : HasGaussianLaw (fun p i => X i p) ν := by
    set L : ℝ × (Fin m → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun q i => A i * q.1 + c1 i * q.2.1 i + c2 i * q.2.2 i
        map_add' := fun a b => by
          funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
        map_smul' := fun a b => by
          funext i; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    exact g012.map (LinearMap.toContinuousLinearMap L)
  -- mean and covariance
  have l0 : MemLp (fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.1) 2 ν :=
    g012.fst.memLp_two
  have l1 (i : Fin m) : MemLp (fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.1 (pr (u i))) 2 ν :=
    (g012.snd.fst.eval i).memLp_two
  have l2 (i : Fin m) : MemLp (fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.2 (pr (w i))) 2 ν :=
    (g012.snd.snd.eval i).memLp_two
  have t1 : MeasurePreserving (fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.1) ν β :=
    measurePreserving_fst.comp measurePreserving_snd
  have t2 : MeasurePreserving (fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.2) ν β :=
    measurePreserving_snd.comp measurePreserving_snd
  have t0 : MeasurePreserving (fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.1) ν γ := measurePreserving_fst
  have mev (r : I) : AEStronglyMeasurable (fun x : C(I, ℝ) => x r) β := (ContinuousMap.measurable_eval r).aestronglyMeasurable
  have cov0 : cov[fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.1, fun p => p.1; ν] = τ * (1 - τ) := by
    rw [← t0.map_eq] at hγ
    have := covariance_map_fun (μ := ν) (Z := fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.1) (X := fun x : ℝ => x)
      (Y := fun x : ℝ => x) aestronglyMeasurable_id aestronglyMeasurable_id t0.measurable.aemeasurable
    rw [← this, t0.map_eq, covariance_self (by fun_prop), show (fun x : ℝ => x) = id from rfl, variance_id_gaussianReal,
      Real.coe_toNNReal _ (mul_nonneg τ0.le τ1.le)]
  have covβ (t : ℝ × C(I, ℝ) × C(I, ℝ) → C(I, ℝ)) (ht : MeasurePreserving t ν β) (a b : I) :
      cov[fun p => t p a, fun p => t p b; ν] = min (a : ℝ) b - a * b := by
    have := covariance_map_fun (μ := ν) (Z := t) (X := fun x : C(I, ℝ) => x a) (Y := fun x : C(I, ℝ) => x b)
      (by rw [ht.map_eq]; exact mev a) (by rw [ht.map_eq]; exact mev b) ht.measurable.aemeasurable
    rw [← this, ht.map_eq, hβ, covariance_eval_standardBrownianBridgeMeasure]
  have i01 (r : I) : cov[fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.1, fun p => p.2.1 r; ν] = 0 := by
    have ind : IndepFun (fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.1) (fun p => p.2.1 r) ν :=
      indepFun_prod (X := fun x : ℝ => x) (Y := fun q : C(I, ℝ) × C(I, ℝ) => q.1 r) measurable_id
        ((ContinuousMap.measurable_eval r).comp measurable_fst)
    exact ind.covariance_eq_zero l0 ((t1.map_eq ▸ (by exact (gp.hasGaussianLaw_eval r).memLp_two) :
      MemLp (fun x : C(I, ℝ) => x r) 2 (ν.map fun p => p.2.1)).comp_of_map t1.measurable.aemeasurable)
  have i02 (r : I) : cov[fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.1, fun p => p.2.2 r; ν] = 0 := by
    have ind : IndepFun (fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.1) (fun p => p.2.2 r) ν :=
      indepFun_prod (X := fun x : ℝ => x) (Y := fun q : C(I, ℝ) × C(I, ℝ) => q.2 r) measurable_id
        ((ContinuousMap.measurable_eval r).comp measurable_snd)
    exact ind.covariance_eq_zero l0 ((t2.map_eq ▸ (by exact (gp.hasGaussianLaw_eval r).memLp_two) :
      MemLp (fun x : C(I, ℝ) => x r) 2 (ν.map fun p => p.2.2)).comp_of_map t2.measurable.aemeasurable)
  have i12 (r r' : I) : cov[fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.1 r, fun p => p.2.2 r'; ν] = 0 := by
    have ind : IndepFun (fun q : C(I, ℝ) × C(I, ℝ) => q.1 r) (fun q => q.2 r') (β.prod β) :=
      indepFun_prod (ContinuousMap.measurable_eval r) (ContinuousMap.measurable_eval r')
    have z : cov[fun q : C(I, ℝ) × C(I, ℝ) => q.1 r, fun q => q.2 r'; β.prod β] = 0 :=
      ind.covariance_eq_zero ((gp.hasGaussianLaw_eval r).memLp_two.comp_measurePreserving measurePreserving_fst)
        ((gp.hasGaussianLaw_eval r').memLp_two.comp_measurePreserving measurePreserving_snd)
    have ts : MeasurePreserving (fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2) ν (β.prod β) := measurePreserving_snd
    have := covariance_map_fun (μ := ν) (Z := fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2)
      (X := fun q : C(I, ℝ) × C(I, ℝ) => q.1 r) (Y := fun q : C(I, ℝ) × C(I, ℝ) => q.2 r')
      (((ContinuousMap.measurable_eval r).comp measurable_fst).aestronglyMeasurable)
      (((ContinuousMap.measurable_eval r').comp measurable_snd).aestronglyMeasurable) ts.measurable.aemeasurable
    rw [← this, ts.map_eq, z]
  have mean (i : Fin m) : ∫ p, X i p ∂ν = 0 := by
    have z0 : ∫ p, p.1 ∂ν = 0 := by
      have := integral_map (μ := ν) (f := fun x : ℝ => x) t0.measurable.aemeasurable aestronglyMeasurable_id
      rw [← this, t0.map_eq, hγ, integral_id_gaussianReal]
    have zβ (t : ℝ × C(I, ℝ) × C(I, ℝ) → C(I, ℝ)) (ht : MeasurePreserving t ν β) (r : I) : ∫ p, t p r ∂ν = 0 := by
      have := integral_map (μ := ν) (f := fun x : C(I, ℝ) => x r) ht.measurable.aemeasurable (by rw [ht.map_eq]; exact mev r)
      rw [← this, ht.map_eq, hβ, integral_eval_standardBrownianBridgeMeasure]
    have j0 := (l0.integrable one_le_two).const_mul (A i)
    have j1 := ((l1 i).integrable one_le_two).const_mul (c1 i)
    have j2 := ((l2 i).integrable one_le_two).const_mul (c2 i)
    simp only [hX]
    rw [integral_add (by exact j0.add j1) j2, integral_add j0 j1, integral_const_mul, integral_const_mul,
      integral_const_mul, z0, zβ _ t1, zβ _ t2]
    ring
  have cov (i j : Fin m) : cov[X i, X j; ν] = min (s i : ℝ) (s j) - s i * s j := by
    have a0 := l0.const_mul (A i)
    have a1 := (l1 i).const_mul (c1 i)
    have a2 := (l2 i).const_mul (c2 i)
    have b0 := l0.const_mul (A j)
    have b1 := (l1 j).const_mul (c1 j)
    have b2 := (l2 j).const_mul (c2 j)
    have eX (k : Fin m) : X k = (fun p => A k * p.1) + (fun p => c1 k * p.2.1 (pr (u k))) +
        (fun p => c2 k * p.2.2 (pr (w k))) := rfl
    have value : cov[X i, X j; ν] = A i * A j * (τ * (1 - τ)) +
        c1 i * c1 j * (min (pr (u i) : ℝ) (pr (u j)) - (pr (u i) : ℝ) * pr (u j)) +
        c2 i * c2 j * (min (pr (w i) : ℝ) (pr (w j)) - (pr (w i) : ℝ) * pr (w j)) := by
      have h21 (r r' : I) : cov[fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.2 r, fun p => p.2.1 r'; ν] = 0 := by
        rw [covariance_comm]; exact i12 r' r
      have h10 (r : I) : cov[fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.1 r, fun p => p.1; ν] = 0 := by
        rw [covariance_comm]; exact i01 r
      have h20 (r : I) : cov[fun p : ℝ × C(I, ℝ) × C(I, ℝ) => p.2.2 r, fun p => p.1; ν] = 0 := by
        rw [covariance_comm]; exact i02 r
      rw [eX i, eX j, covariance_add_left (a0.add a1) a2 ((b0.add b1).add b2), covariance_add_left a0 a1 ((b0.add b1).add b2),
        covariance_add_right a0 (b0.add b1) b2, covariance_add_right a0 b0 b1,
        covariance_add_right a1 (b0.add b1) b2, covariance_add_right a1 b0 b1,
        covariance_add_right a2 (b0.add b1) b2, covariance_add_right a2 b0 b1]
      simp only [covariance_const_mul_left, covariance_const_mul_right]
      rw [cov0, covβ _ t1, covβ _ t2, i01, i02, i12, h21, h10, h20]
      ring
    rw [value]
    have pru (k : Fin m) (hk : (s k : ℝ) ≤ τ) : (pr (u k) : ℝ) = (s k : ℝ) / τ := by
      rw [hpr, projIcc_of_mem zero_le_one ⟨div_nonneg (s k).2.1 τ0.le, (div_le_one τ0).2 hk⟩]
    have prw (k : Fin m) (hk : ¬(s k : ℝ) ≤ τ) : (pr (w k) : ℝ) = ((s k : ℝ) - τ) / (1 - τ) := by
      have hk' := (not_le.1 hk).le
      rw [hpr, projIcc_of_mem zero_le_one ⟨div_nonneg (sub_nonneg.2 hk') τ1.le,
        (div_le_one τ1).2 (by linarith [(s k).2.2])⟩]
    have sτ : √τ * √τ = τ := Real.mul_self_sqrt τ0.le
    have sτ' : √(1 - τ) * √(1 - τ) = 1 - τ := Real.mul_self_sqrt τ1.le
    have main (i j : Fin m) (hij : (s i : ℝ) ≤ s j) :
        A i * A j * (τ * (1 - τ)) +
          c1 i * c1 j * (min (pr (u i) : ℝ) (pr (u j)) - (pr (u i) : ℝ) * pr (u j)) +
          c2 i * c2 j * (min (pr (w i) : ℝ) (pr (w j)) - (pr (w i) : ℝ) * pr (w j)) =
          (s i : ℝ) - s i * s j := by
      have n0 := τ0.ne'
      have n1 := τ1.ne'
      by_cases hj : (s j : ℝ) ≤ τ
      · have hi := hij.trans hj
        simp only [hA, hc1, hc2, ite_eq_left hi, ite_eq_left hj]
        rw [pru i hi, pru j hj, min_eq_left (div_le_div_of_nonneg_right hij τ0.le), sτ]
        simp only [hu]
        field_simp
        ring
      by_cases hi : (s i : ℝ) ≤ τ
      · simp only [hA, hc1, hc2, ite_eq_left hi, ite_eq_right hj, hu]
        field_simp
        ring
      · simp only [hA, hc1, hc2, ite_eq_right hi, ite_eq_right hj]
        rw [prw i hi, prw j hj, min_eq_left (div_le_div_of_nonneg_right (by linarith) τ1.le), sτ']
        field_simp
        ring
    rcases le_total (s i : ℝ) (s j) with h | h
    · rw [main i j h, min_eq_left h]
    · rw [min_eq_right h, mul_comm (s i : ℝ), ← main j i h, min_comm (pr (u j) : ℝ), min_comm (pr (w j) : ℝ)]
      ring
  -- conclusion
  have gXp : IsGaussianProcess X ν := ⟨fun J => gX.map (LinearMap.toContinuousLinearMap
    (LinearMap.funLeft ℝ ℝ (Subtype.val : J → Fin m)))⟩
  rw [Measure.map_map (by
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval _))
    (measurable_glue hτ)]
  have e : ν.map ((fun x : C(I, ℝ) => WithLp.toLp 2 fun i => x (s i)) ∘ glue hτ) =
      ν.map fun p => WithLp.toLp 2 fun i => X i p := by
    refine Measure.map_congr ?_
    filter_upwards [ae] with p hp
    simp only [Function.comp, hp]
  rw [e, gXp.map_toLp_eq_multivariateGaussian fun i => i]
  congr 1
  · ext i
    simp [mean]
  · ext i j
    simp [cov]

end SGF.BridgeText
