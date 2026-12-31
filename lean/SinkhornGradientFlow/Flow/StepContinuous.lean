module
public import SinkhornGradientFlow.Flow.StepDefs
public import SinkhornGradientFlow.Defs.Particles
import SinkhornGradientFlow.Flow.StepPath
import SinkhornGradientFlow.Flow.PositionsContinuous
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Flow.Continuity
import SinkhornGradientFlow.Flow.Realize
import SinkhornGradientFlow.Plans.RowLaw

/-! # Measurability of the suprema over the steps and the iterations (l. 8460–8471, 5925–5929 and 8748–8751)

At each fixed iteration the positions and both conditional means at the positions depend continuously on the coefficient, the steps and
both samples. The rank error is a continuous function of the coefficient and of both laws, since the conditional means at the quantile
functions are continuous in `L²(0,1)`; so the suprema over all steps are suprema over rational steps. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StepText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the uniform law on the labels -/
private def unif (N : ℕ) : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac i

private theorem unif_apply (N : ℕ) (s : Set (Fin N)) : unif N s = (N : ℝ≥0∞)⁻¹ * ∑ i, Measure.dirac i s := by
  simp [unif]

private instance (N : ℕ) [NeZero N] : IsProbabilityMeasure (unif N) :=
  ⟨by simp [unif_apply, ENNReal.inv_mul_cancel, NeZero.ne N]⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem eNorm_le_eLpNorm_unif {N : ℕ} [NeZero N] (f : Fin N → V) (i : Fin N) :
    ‖f i‖ₑ ≤ (N : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm f 2 (unif N) := by
  have hN : (N : ℝ≥0∞) ≠ 0 := by simp [NeZero.ne N]
  have h1 : (N : ℝ≥0∞)⁻¹ • Measure.dirac i ≤ unif N := by
    refine Measure.le_iff.2 fun s _ => ?_
    rw [unif_apply, smul_apply, smul_eq_mul]
    gcongr
    exact Finset.single_le_sum (f := fun i => Measure.dirac i s) (fun _ _ => zero_le) (Finset.mem_univ i)
  have h2 := eLpNorm_mono_measure (p := 2) f h1
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ aestronglyMeasurable_dirac, eLpNorm_dirac _ _ two_ne_zero] at h2
  have h3 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [h3, smul_eq_mul] at h2
  calc ‖f i‖ₑ = (N : ℝ≥0∞) ^ (1 / 2 : ℝ) * ((N : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) * ‖f i‖ₑ) := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_inv_cancel hN (by simp), ENNReal.one_rpow, one_mul]
    _ ≤ _ := by gcongr

/-- the labelled points as a random variable on the labels -/
private def label (N : ℕ) [NeZero N] : (Fin N → V) →ₗ[ℝ] Lp V 2 (unif N) where
  toFun x := (MemLp.of_discrete (f := x)).toLp x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem coeFn_label {N : ℕ} [NeZero N] (x : Fin N → V) : label N x =ᵐ[unif N] x :=
  MemLp.coeFn_toLp (MemLp.of_discrete (f := x))

private theorem lawOf_label {N : ℕ} [NeZero N] (x : Fin N → V) : lawOf (label N x) = empirical x := by
  refine PTwo.ext_meas ?_
  rw [lawOf_meas, Measure.map_congr (coeFn_label x), empirical_meas, empiricalMeasure, unif, Measure.map_smul _ (by fun_prop),
    ← Measure.mapₗ_apply_of_measurable (by fun_prop), map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.mapₗ_apply_of_measurable (by fun_prop), Measure.map_dirac' (by fun_prop)]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem continuous_label (N : ℕ) [NeZero N] : Continuous (label (V := V) N) := LinearMap.continuous_of_finiteDimensional _

/-- the law of the labelled points depends continuously on the points -/
theorem continuous_empirical (N : ℕ) [NeZero N] : Continuous fun x : Fin N → V => empirical x := by
  have h : LipschitzWith 1 (lawOf : Lp V 2 (unif N) → PTwo V) := LipschitzWith.of_dist_le_mul fun X Y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]; exact dist_lawOf_le X Y
  exact (h.continuous.comp (continuous_label N)).congr lawOf_label

/-- the conditional mean at a labelled point, jointly in the coefficient and both samples -/
theorem continuous_condMean_labels {N M : ℕ} [NeZero N] [NeZero M] (i : Fin N) :
    Continuous fun z : Coeff × (Fin N → V) × (Fin M → V) => condMean z.1 (empirical z.2.1) (empirical z.2.2) (z.2.1 i) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have dX : Tendsto (fun w : Coeff × (Fin N → V) × (Fin M → V) => ‖label N z.2.1 - label N w.2.1‖) (𝓝 z) (𝓝 0) := by
    have := ((continuous_const (y := label N z.2.1)).sub ((continuous_label N).comp (continuous_fst.comp continuous_snd))).norm.tendsto z
    simpa using this
  have dY : Tendsto (fun w : Coeff × (Fin N → V) × (Fin M → V) => ‖label M z.2.2 - label M w.2.2‖) (𝓝 z) (𝓝 0) := by
    have := ((continuous_const (y := label M z.2.2)).sub ((continuous_label M).comp (continuous_snd.comp continuous_snd))).norm.tendsto z
    simpa using this
  have h := tendsto_eLpNorm_condMean_sub (L := 𝓝 z) (l₁ := fun _ => unif N) (l₂ := fun _ => unif M) (ε := z.1) (εn := fun w => w.1)
    (continuous_fst.tendsto z) (X := fun _ => label N z.2.1) (X' := fun w => label N w.2.1) (Y := fun _ => label M z.2.2) (Y' := fun w => label M w.2.2)
    (fun _ => lawOf_label z.2.1) (fun _ => lawOf_label z.2.2) dX dY
  have h2 : Tendsto (fun w : Coeff × (Fin N → V) × (Fin M → V) => (N : ℝ≥0∞) ^ (1 / 2 : ℝ) *
      eLpNorm (fun j => condMean z.1 (empirical z.2.1) (empirical z.2.2) (z.2.1 j) - condMean w.1 (empirical w.2.1) (empirical w.2.2) (w.2.1 j)) 2 (unif N)) (𝓝 z) (𝓝 0) := by
    have h3 := ENNReal.Tendsto.const_mul (a := (N : ℝ≥0∞) ^ (1 / 2 : ℝ)) h (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)))
    rw [mul_zero] at h3
    refine h3.congr fun w => ?_
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_label z.2.1, coeFn_label w.2.1] with j h4 h5
    rw [lawOf_label, lawOf_label, h4, h5]
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun w => ?_)
  rw [edist_comm, eDist_eq_eNorm_sub]
  exact eNorm_le_eLpNorm_unif (fun j => condMean z.1 (empirical z.2.1) (empirical z.2.2) (z.2.1 j) - condMean w.1 (empirical w.2.1) (empirical w.2.2) (w.2.1 j)) i

/-- **l. 8460–8471, 5925–5929, 8748–8751**: at each fixed iteration the positions and both conditional means at the positions depend continuously on the
coefficient, the steps and both samples -/
theorem particles_continuous {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) :
    let X : Coeff × (ℕ → ℝ) × (Fin N → V) × (Fin M → V) → Fin N → V := fun z => particles z.1 (empirical z.2.2.2) z.2.1 z.2.2.1 k
    Continuous X ∧ ∀ i, Continuous (fun z => condMean z.1 (empirical (X z)) (empirical z.2.2.2) (X z i)) ∧
      Continuous fun z => condMean z.1 (empirical (X z)) (empirical (X z)) (X z i) := by
  intro X
  have cm : ∀ Y : Coeff × (ℕ → ℝ) × (Fin N → V) × (Fin M → V) → Fin N → V, Continuous Y → ∀ i,
      Continuous (fun z => condMean z.1 (empirical (Y z)) (empirical z.2.2.2) (Y z i)) ∧ Continuous fun z => condMean z.1 (empirical (Y z)) (empirical (Y z)) (Y z i) := fun Y hY i =>
    ⟨(continuous_condMean_labels (V := V) (M := M) i).comp (continuous_fst.prodMk (hY.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd)))),
      (continuous_condMean_labels (V := V) (M := N) i).comp (continuous_fst.prodMk (hY.prodMk hY))⟩
  have hX : Continuous X := by
    induction k with
    | zero => exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    | succ k ih =>
      refine continuous_pi fun i => ?_
      obtain ⟨h1, h2⟩ := cm _ ih i
      exact ((continuous_apply i).comp ih).add (((continuous_apply k).comp (continuous_fst.comp continuous_snd)).smul (h1.sub h2))
  exact ⟨hX, cm X hX⟩

/-- the quantile function as an element of `L²(0,1)` -/
def rankLp (q : PTwo ℝ) : Lp ℝ 2 ranks := (memLp_quantile q).toLp _

theorem coeFn_rankLp (q : PTwo ℝ) : rankLp q =ᵐ[ranks] q.meas.quantile := MemLp.coeFn_toLp _

theorem lawOf_rankLp (q : PTwo ℝ) : lawOf (rankLp q) = q := by
  refine PTwo.ext_meas ?_
  rw [lawOf_meas, Measure.map_congr (coeFn_rankLp q)]
  exact (measurePreserving_ranks q).map_eq

theorem norm_rankLp_sub (q r : PTwo ℝ) : ‖rankLp q - rankLp r‖ = dist q r := by
  rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _), eLpNorm_congr_ae ((coeFn_rankLp q).sub (coeFn_rankLp r))]
  have h := ofReal_dist_eq q r
  exact (congrArg ENNReal.toReal h).symm.trans (ENNReal.toReal_ofReal dist_nonneg)

/-- the rank error is a continuous function of the coefficient and of both laws -/
theorem continuous_rankError (p : PTwo ℝ) : Continuous fun z : Coeff × PTwo ℝ × PTwo ℝ => rankError z.1 p z.2.1 z.2.2 := by
  have m : ∀ z : Coeff × PTwo ℝ × PTwo ℝ, MemLp (fun u => condMean z.1 z.2.1 z.2.2 (z.2.1.meas.quantile u)) 2 ranks := fun z =>
    (memLp_condMean z.1 z.2.1 z.2.2).comp_measurePreserving (measurePreserving_ranks z.2.1)
  have c : Continuous fun z : Coeff × PTwo ℝ × PTwo ℝ => (m z).toLp _ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have dX : Tendsto (fun w : Coeff × PTwo ℝ × PTwo ℝ => ‖rankLp z.2.1 - rankLp w.2.1‖) (𝓝 z) (𝓝 0) := by
      simp only [norm_rankLp_sub]
      have := ((continuous_const (y := z.2.1)).dist (continuous_fst.comp continuous_snd : Continuous fun w : Coeff × PTwo ℝ × PTwo ℝ => w.2.1)).tendsto z
      simpa using this
    have dY : Tendsto (fun w : Coeff × PTwo ℝ × PTwo ℝ => ‖rankLp z.2.2 - rankLp w.2.2‖) (𝓝 z) (𝓝 0) := by
      simp only [norm_rankLp_sub]
      have := ((continuous_const (y := z.2.2)).dist (continuous_snd.comp continuous_snd : Continuous fun w : Coeff × PTwo ℝ × PTwo ℝ => w.2.2)).tendsto z
      simpa using this
    have h := tendsto_eLpNorm_condMean_sub (L := 𝓝 z) (l₁ := fun _ => ranks) (l₂ := fun _ => ranks) (ε := z.1) (εn := fun w => w.1)
      (continuous_fst.tendsto z) (X := fun _ => rankLp z.2.1) (X' := fun w => rankLp w.2.1) (Y := fun _ => rankLp z.2.2) (Y' := fun w => rankLp w.2.2)
      (fun _ => lawOf_rankLp z.2.1) (fun _ => lawOf_rankLp z.2.2) dX dY
    refine tendsto_iff_edist_tendsto_0.2 (h.congr fun w => ?_)
    rw [edist_comm, Lp.edist_toLp_toLp]
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_rankLp z.2.1, coeFn_rankLp w.2.1] with u h4 h5
    rw [lawOf_rankLp, lawOf_rankLp, h4, h5]
    rfl
  have e : ∀ z : Coeff × PTwo ℝ × PTwo ℝ, ‖(m z).toLp _ - rankLp p‖ₑ = rankError z.1 p z.2.1 z.2.2 := fun z => by
    rw [rankLp, ← MemLp.toLp_sub, Lp.eNorm_toLp]
    rfl
  exact ((c.sub continuous_const).eNorm).congr e

/-- **l. 8460–8471 and 8748–8751**: the rank error is continuous in the step and the samples; the suprema over all steps and iterations are suprema over rational steps,
and the events of Theorem 2.10 and of Section 7.1 are measurable sets of samples -/
theorem suprema_measurable (ε : Coeff) (p : PTwo ℝ) (N M : ℕ) [NeZero N] [NeZero M] :
    let F : ℕ → ℝ × (Fin N → ℝ) × (Fin M → ℝ) → ℝ≥0∞ := fun k z => rankError ε p (iterate ε (empirical z.2.2) (fun _ => z.1) (empirical z.2.1) k) (empirical z.2.2)
    (∀ k, Continuous (F k)) ∧
    (∀ x y, ⨆ (h : ℝ) (_ : 0 < h ∧ h ≤ 1) (k : ℕ), F k (h, x, y) = ⨆ (h : ℚ) (_ : 0 < h ∧ h ≤ 1) (k : ℕ), F k ((h : ℝ), x, y)) ∧
    (Measurable fun s : (Fin N → ℝ) × (Fin M → ℝ) => ⨆ (h : ℝ) (_ : 0 < h ∧ h ≤ 1) (k : ℕ), F k (h, s)) ∧
    ∀ (d : ℕ) (φ : E d → ℝ), Continuous φ → (∃ K, ∀ x, |φ x| ≤ K) → ∀ (p' : PTwo (E d)) (h₀ c : ℝ), MeasurableSet
      {s : (Fin N → E d) × (Fin M → E d) | ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, c ≤ gap φ (iterate ε (empirical s.2) h (empirical s.1) k) p'} := by
  intro F
  have cF : ∀ k, Continuous (F k) := fun k => by
    have e : F k = fun z => rankError ε p (empirical (particles ε (empirical z.2.2) (fun _ => z.1) z.2.1 k)) (empirical z.2.2) := funext fun z => by
      change rankError ε p (iterate ε (empirical z.2.2) (fun _ => z.1) (empirical z.2.1) k) (empirical z.2.2) = _
      rw [iterate_empirical]
    have c1 : Continuous fun z : ℝ × (Fin N → ℝ) × (Fin M → ℝ) => particles ε (empirical z.2.2) (fun _ => z.1) z.2.1 k :=
      (StartText.continuous_particles ε N M k).comp (f := fun z : ℝ × (Fin N → ℝ) × (Fin M → ℝ) => ((fun _ => z.1 : ℕ → ℝ), z.2.1, z.2.2)) (by fun_prop)
    rw [e]
    exact (continuous_rankError p).comp (continuous_const.prodMk (((continuous_empirical N).comp c1).prodMk ((continuous_empirical M).comp (continuous_snd.comp continuous_snd))))
  have rat : ∀ x y, ⨆ (h : ℝ) (_ : 0 < h ∧ h ≤ 1) (k : ℕ), F k (h, x, y) = ⨆ (h : ℚ) (_ : 0 < h ∧ h ≤ 1) (k : ℕ), F k ((h : ℝ), x, y) := fun x y => by
    refine le_antisymm (iSup₂_le fun h hh => iSup_le fun k => ?_) (iSup₂_le fun h hh => ?_)
    · have hr : ∀ n : ℕ, ∃ r : ℚ, max 0 (h - 1 / ((n : ℝ) + 1)) < r ∧ (r : ℝ) < h := fun n => exists_rat_btwn (max_lt hh.1 (sub_lt_self _ (by positivity)))
      choose r hr1 hr2 using hr
      have hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 h) := by
        have h1 : Tendsto (fun n : ℕ => h - 1 / ((n : ℝ) + 1)) atTop (𝓝 h) := by
          simpa using (tendsto_const_nhds (x := h)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => (le_max_right _ _).trans (hr1 n).le) fun n => (hr2 n).le
      have c1 : Continuous fun h : ℝ => F k (h, x, y) := (cF k).comp (by fun_prop)
      refine le_of_tendsto ((c1.tendsto h).comp hlim) (Eventually.of_forall fun n => ?_)
      have b : 0 < r n ∧ r n ≤ 1 := ⟨by exact_mod_cast (le_max_left _ _).trans_lt (hr1 n), by exact_mod_cast (hr2 n).le.trans hh.2⟩
      exact le_iSup₂_of_le (r n) b (le_iSup (fun k => F k ((r n : ℝ), x, y)) k)
    · exact le_iSup₂_of_le (f := fun (h : ℝ) (_ : 0 < h ∧ h ≤ 1) => ⨆ k : ℕ, F k (h, x, y)) (h : ℝ) ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩ le_rfl
  refine ⟨cF, rat, ?_, fun d φ hφ _ p' h₀ c => ?_⟩
  · have e : (fun s : (Fin N → ℝ) × (Fin M → ℝ) => ⨆ (h : ℝ) (_ : 0 < h ∧ h ≤ 1) (k : ℕ), F k (h, s)) =
        fun s => ⨆ (h : ℚ) (_ : 0 < h ∧ h ≤ 1) (k : ℕ), F k ((h : ℝ), s) := funext fun s => rat s.1 s.2
    rw [e]
    exact Measurable.iSup fun h => Measurable.iSup_Prop _ (Measurable.iSup fun k => ((cF k).comp (by fun_prop : Continuous fun s : (Fin N → ℝ) × (Fin M → ℝ) => ((h : ℝ), s))).measurable)
  · refine IsClosed.measurableSet ?_
    simp only [ofPred_forall]
    refine isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_iInter fun k => ?_
    have e : (fun s : (Fin N → E d) × (Fin M → E d) => gap φ (iterate ε (empirical s.2) h (empirical s.1) k) p') =
        fun s => gap φ (empirical (particles ε (empirical s.2) h s.1 k)) p' := funext fun s => by rw [iterate_empirical]
    have c1 : Continuous fun s : (Fin N → E d) × (Fin M → E d) => particles ε (empirical s.2) h s.1 k :=
      (StartText.continuous_particles ε N M k).comp (f := fun s : (Fin N → E d) × (Fin M → E d) => (h, s.1, s.2)) (by fun_prop)
    have c2 : Continuous fun s : (Fin N → E d) × (Fin M → E d) => gap φ (iterate ε (empirical s.2) h (empirical s.1) k) p' := by
      rw [e]; exact (StartText.continuous_gap_empirical hφ p' N).comp c1
    exact isClosed_le continuous_const c2

end SGF.StepText
