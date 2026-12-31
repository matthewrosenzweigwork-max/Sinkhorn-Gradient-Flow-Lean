module
public import SinkhornGradientFlow.Independent.MeshExpect
public import SinkhornGradientFlow.Independent.MeshLimit
public import SinkhornGradientFlow.Independent.GridWeight

/-! # The comparison of the endpoints for the bridges

N245, last row (manuscript l. 11401–11402): the probability that the greatest position at one time exceeds a
level increases with the endpoints, and the probability that the least position is below a level decreases -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l k : ℕ}

theorem continuous_pathAt_paths (X Y : Fin l → ℝ) (τ : I) (i : Fin l) :
    Continuous fun w : Fin l → C(I, ℝ) => pathAt X Y w τ i := by
  unfold pathAt
  fun_prop

theorem measurableSet_exists_gt (X Y : Fin l → ℝ) (τ : I) (a : ℝ) :
    MeasurableSet {w : Fin l → C(I, ℝ) | ∃ i, a < pathAt X Y w τ i} := by
  rw [ofPred_exists]
  exact .iUnion fun i => measurableSet_lt measurable_const (continuous_pathAt_paths X Y τ i).measurable

theorem measurableSet_exists_lt (X Y : Fin l → ℝ) (τ : I) (a : ℝ) :
    MeasurableSet {w : Fin l → C(I, ℝ) | ∃ i, pathAt X Y w τ i < a} := by
  rw [ofPred_exists]
  exact .iUnion fun i => measurableSet_lt (continuous_pathAt_paths X Y τ i).measurable measurable_const

theorem tiltedLaw_absolutelyContinuous (D : ℝ → ℝ → ℝ) (θ : ℝ) (X Y : Fin l → ℝ) :
    tiltedLaw D θ X Y ≪ freeLaw l :=
  (tilted_absolutelyContinuous _ _).trans cond_absolutelyContinuous

/-- at a time where the positions are not random -/
theorem endpoint_fixed {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y X₂ Y₂ U U₂ : Fin l → ℝ}
    (hX : StrictMono X) (hY : StrictMono Y) (hX₂ : StrictMono X₂) (hY₂ : StrictMono Y₂) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (τ : I) (hU : U ≤ U₂) (e : ∀ᵐ w ∂freeLaw l, ∀ i, pathAt X Y w τ i = U i)
    (e₂ : ∀ᵐ w ∂freeLaw l, ∀ i, pathAt X₂ Y₂ w τ i = U₂ i) (a : ℝ) :
    tiltedLaw D θ X Y {w | ∃ i, a < pathAt X Y w τ i} ≤ tiltedLaw D θ X₂ Y₂ {w | ∃ i, a < pathAt X₂ Y₂ w τ i} ∧
      tiltedLaw D θ X₂ Y₂ {w | ∃ i, pathAt X₂ Y₂ w τ i < a} ≤ tiltedLaw D θ X Y {w | ∃ i, pathAt X Y w τ i < a} := by
  have := isProbabilityMeasure_tiltedLaw hD hX hY hθ
  have := isProbabilityMeasure_tiltedLaw hD hX₂ hY₂ hθ
  have key : ∀ (V W Z Z' : Fin l → ℝ) [IsProbabilityMeasure (tiltedLaw D θ Z Z')],
      (∀ᵐ w ∂freeLaw l, ∀ i, pathAt Z Z' w τ i = V i) → ∀ q : (Fin l → ℝ) → Prop, q V →
        tiltedLaw D θ Z Z' {w | q (pathAt Z Z' w τ)} = 1 := by
    intro V _ Z Z' _ h q hq
    have : ∀ᵐ w ∂tiltedLaw D θ Z Z', q (pathAt Z Z' w τ) :=
      (tiltedLaw_absolutelyContinuous D θ Z Z').ae_le (h.mono fun w hw => by rwa [funext hw])
    rw [measure_congr (t := univ) (eventuallyEqSet_univ.2 this), measure_univ]
  have zero : ∀ (V Z Z' : Fin l → ℝ), (∀ᵐ w ∂freeLaw l, ∀ i, pathAt Z Z' w τ i = V i) →
      ∀ q : (Fin l → ℝ) → Prop, ¬ q V → tiltedLaw D θ Z Z' {w | q (pathAt Z Z' w τ)} = 0 := by
    intro V Z Z' h q hq
    have : ∀ᵐ w ∂tiltedLaw D θ Z Z', ¬ q (pathAt Z Z' w τ) :=
      (tiltedLaw_absolutelyContinuous D θ Z Z').ae_le (h.mono fun w hw => by rwa [funext hw])
    exact measure_eq_zero_iff_ae_notMem.2 this
  constructor
  · by_cases h : ∃ i, a < U i
    · obtain ⟨i, hi⟩ := h
      rw [key U₂ U X₂ Y₂ e₂ (fun p => ∃ i, a < p i) ⟨i, hi.trans_le (hU i)⟩]
      exact prob_le_one
    · rw [zero U X Y e (fun p => ∃ i, a < p i) h]
      exact zero_le
  · by_cases h : ∃ i, U₂ i < a
    · obtain ⟨i, hi⟩ := h
      rw [key U U₂ X Y e (fun p => ∃ i, p i < a) ⟨i, (hU i).trans_lt hi⟩]
      exact prob_le_one
    · rw [zero U₂ X₂ Y₂ e₂ (fun p => ∃ i, p i < a) h]
      exact zero_le

theorem ae_pathAt_zero (X Y : Fin l → ℝ) : ∀ᵐ w ∂freeLaw l, ∀ i, pathAt X Y w 0 i = Y i := by
  refine ae_all_iff.2 fun i => ?_
  have h := (measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) i).quasiMeasurePreserving.ae
    ae_eval_zero_standardBrownianBridgeMeasure
  refine h.mono fun w hw => ?_
  simp [pathAt, hw]

theorem ae_pathAt_one (X Y : Fin l → ℝ) : ∀ᵐ w ∂freeLaw l, ∀ i, pathAt X Y w 1 i = X i := by
  refine ae_all_iff.2 fun i => ?_
  have h := (measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) i).quasiMeasurePreserving.ae
    ae_eval_one_standardBrownianBridgeMeasure
  refine h.mono fun w hw => ?_
  simp [pathAt, hw]

section compare
variable {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {t : Fin (k + 3) → I}
  (ht : StrictMono t) (h0 : t 0 = 0) (h1 : t (Fin.last _) = 1) {X Y X₂ Y₂ : Fin l → ℝ} (hX : StrictMono X)
  (hY : StrictMono Y) (hX₂ : StrictMono X₂) (hY₂ : StrictMono Y₂) (hXX : X ≤ X₂) (hYY : Y ≤ Y₂)
include hD hθ ht h0 h1 hX hY hX₂ hY₂ hXX hYY

/-- the comparison of the endpoints on a mesh -/
theorem meshE_endpoint {F : (Fin l → Fin (k + 1) → ℝ) → ℝ} (mF : Measurable F)
    (F1 : ∀ ξ, F ξ ≤ 1) :
    (Monotone F → meshE D θ t X Y F ≤ meshE D θ t X₂ Y₂ F) ∧
      (Antitone F → meshE D θ t X₂ Y₂ F ≤ meshE D θ t X Y F) := by
  set φ := meshDens D θ t X Y with hφd
  set T : (Fin l → Fin (k + 1) → ℝ) → ℝ≥0∞ := fun ξ => ENNReal.ofReal (endTilt (realMesh t) X Y X₂ Y₂ ξ) with hTd
  set G : (Fin l → Fin (k + 1) → ℝ) → ℝ≥0∞ := fun ξ => ENNReal.ofReal (F ξ) with hGd
  have mt := strictMono_realMesh ht
  have mφ : Measurable φ := measurable_meshDens hD.continuousOn X Y
  have mG : Measurable G := mF.ennreal_ofReal
  have mT : Measurable T := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold endTilt
    fun_prop
  have hT : Monotone T := fun a b h => ENNReal.ofReal_le_ofReal (endTilt_mono mt hXX hYY h)
  have hφ := fun x y => meshDens_supermodular (D := D) (θ := θ) ht X Y x y
  obtain ⟨c, c0, hc⟩ := meshDens_change (D := D) (θ := θ) ht X Y X₂ Y₂
  have change (H : (Fin l → Fin (k + 1) → ℝ) → ℝ≥0∞) (mH : Measurable H) :
      meshZ D θ t X₂ Y₂ H = ENNReal.ofReal c * ∫⁻ ξ, φ ξ * (T ξ * H ξ) := by
    have m : Measurable fun ξ => φ ξ * (T ξ * H ξ) := mφ.mul (mT.mul mH)
    rw [meshZ, ← lintegral_const_mul _ m]
    refine lintegral_congr fun ξ => ?_
    rw [hc]
    ring
  have Z1 := change 1 measurable_const
  simp only [Pi.one_apply, mul_one] at Z1
  have d := meshZ_one_toReal_pos (θ := θ) hD ht h0 h1 hX hY hθ
  have d₂ := meshZ_one_toReal_pos (θ := θ) hD ht h0 h1 hX₂ hY₂ hθ
  have top := meshZ_one_ne_top (θ := θ) hD ht h0 h1 hX hY hθ
  have top₂ := meshZ_one_ne_top (θ := θ) hD ht h0 h1 hX₂ hY₂ hθ
  have le (U V : Fin l → ℝ) : meshZ D θ t U V G ≤ meshZ D θ t U V 1 :=
    lintegral_mono fun ξ => mul_le_mul_right (ENNReal.ofReal_le_one.2 (F1 ξ)) _
  have nt : meshZ D θ t X Y G ≠ ⊤ := ne_top_of_le_ne_top top (le X Y)
  have nt₂ : meshZ D θ t X₂ Y₂ G ≠ ⊤ := ne_top_of_le_ne_top top₂ (le X₂ Y₂)
  have Z0 : meshZ D θ t X Y 1 = ∫⁻ ξ, φ ξ := by simp only [meshZ, Pi.one_apply, mul_one, hφd]
  have ZG : meshZ D θ t X Y G = ∫⁻ ξ, φ ξ * G ξ := rfl
  have conv (a b c d : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hd : d ≠ ⊤) (bp : 0 < b.toReal)
      (dp : 0 < d.toReal) (h : a * d ≤ c * b) : a.toReal / b.toReal ≤ c.toReal / d.toReal := by
    rw [div_le_div_iff₀ bp dp, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hc hb) h
  constructor
  · intro hF
    have hG : Monotone G := fun a b h => ENNReal.ofReal_le_ofReal (hF h)
    refine conv _ _ _ _ nt top nt₂ top₂ d d₂ ?_
    change meshZ D θ t X Y G * meshZ D θ t X₂ Y₂ 1 ≤ meshZ D θ t X₂ Y₂ G * meshZ D θ t X Y 1
    rw [change G mG, Z1, Z0, ZG, mul_left_comm, mul_assoc]
    exact mul_le_mul_right (tilt_monotone mφ mT mG hφ hT hG) _
  · intro hF
    have hG : Antitone G := fun a b h => ENNReal.ofReal_le_ofReal (hF h)
    refine conv _ _ _ _ nt₂ top₂ nt top d₂ d ?_
    change meshZ D θ t X₂ Y₂ G * meshZ D θ t X Y 1 ≤ meshZ D θ t X Y G * meshZ D θ t X₂ Y₂ 1
    rw [change G mG, Z1, Z0, ZG, mul_left_comm (∫⁻ ξ, φ ξ * G ξ), mul_assoc]
    exact mul_le_mul_right (tilt_antitone mφ mT mG hφ hT hG) _

end compare

open Classical in
/-- **N245 for the bridges, l. 11401-11402**: the comparison of the endpoints for the greatest and the least
position at one time -/
theorem endpoint_comparison {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {X Y X₂ Y₂ : Fin l → ℝ} (hX : StrictMono X)
    (hY : StrictMono Y) (hX₂ : StrictMono X₂) (hY₂ : StrictMono Y₂) (hXX : X ≤ X₂) (hYY : Y ≤ Y₂) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (τ : I) (a : ℝ) :
    tiltedLaw D θ X Y {w | ∃ i, a < pathAt X Y w τ i} ≤ tiltedLaw D θ X₂ Y₂ {w | ∃ i, a < pathAt X₂ Y₂ w τ i} ∧
      tiltedLaw D θ X₂ Y₂ {w | ∃ i, pathAt X₂ Y₂ w τ i < a} ≤ tiltedLaw D θ X Y {w | ∃ i, pathAt X Y w τ i < a} := by
  by_cases z : τ = 0
  · subst z
    exact endpoint_fixed hD hX hY hX₂ hY₂ hθ 0 hYY (ae_pathAt_zero X Y) (ae_pathAt_zero X₂ Y₂) a
  by_cases o : τ = 1
  · subst o
    exact endpoint_fixed hD hX hY hX₂ hY₂ hθ 1 hXX (ae_pathAt_one X Y) (ae_pathAt_one X₂ Y₂) a
  have hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne τ.2.1 fun h => z (Subtype.ext h.symm), lt_of_le_of_ne τ.2.2 fun h => o (Subtype.ext h)⟩
  obtain ⟨t, ht, h0, h1, hmesh, hmid⟩ := exists_split_mesh hτ
  have := isProbabilityMeasure_tiltedLaw hD hX hY hθ
  have := isProbabilityMeasure_tiltedLaw hD hX₂ hY₂ hθ
  set j0 : ∀ n : ℕ, Fin (2 * n + 1) := fun n => ⟨n, by lia⟩ with hj0
  have pos (Z Z' : Fin l → ℝ) (n : ℕ) (w : Fin l → C(I, ℝ)) (i : Fin l) :
      posAt (t n) Z Z' w i (j0 n) = pathAt Z Z' w τ i := by
    simp only [posAt, hj0, hmid]
  have lim (Z Z' : Fin l → ℝ) (hZ : StrictMono Z) (hZ' : StrictMono Z') (S : Set (Fin l → C(I, ℝ)))
      (mS : MeasurableSet S) (F : ∀ n : ℕ, (Fin l → Fin (2 * n + 1) → ℝ) → ℝ) (mF : ∀ n, Measurable (F n))
      (F0 : ∀ n ξ, 0 ≤ F n ξ) (e : ∀ n w, F n (posAt (t n) Z Z' w) = S.indicator 1 w) :
      Tendsto (fun n => meshE D θ (t n) Z Z' (F n)) atTop (𝓝 ((tiltedLaw D θ Z Z').real S)) := by
    have h := mesh_limit hD hZ hZ' hθ (m := fun n => 2 * n + 2) ht h0 h1 hmesh (f := S.indicator 1)
      (measurable_const.indicator mS) (M := 1) fun w => by
        by_cases hw : w ∈ S <;> simp [hw]
    rw [integral_indicator_one mS] at h
    refine h.congr fun n => ?_
    simp only [← e n]
    exact mesh_ratio (k := 2 * n) (θ := θ) hD (ht n) (h0 n) (h1 n) hZ hZ' (mF n) (F0 n)
  have step (S S₂ : (Fin l → ℝ) → (Fin l → ℝ) → Set (Fin l → C(I, ℝ))) (q : ℝ → Prop)
      (mS : ∀ Z Z', MeasurableSet (S Z Z')) (mq : MeasurableSet {x | q x})
      (hS : ∀ Z Z' w, w ∈ S Z Z' ↔ ∃ i, q (pathAt Z Z' w τ i)) :
      ∃ F : ∀ n : ℕ, (Fin l → Fin (2 * n + 1) → ℝ) → ℝ, (∀ n, Measurable (F n)) ∧ (∀ n ξ, 0 ≤ F n ξ) ∧
        (∀ n ξ, F n ξ ≤ 1) ∧ (∀ n ξ, F n ξ = if ∃ i, q (ξ i (j0 n)) then 1 else 0) ∧
        ∀ Z Z' : Fin l → ℝ, StrictMono Z → StrictMono Z' →
          Tendsto (fun n => meshE D θ (t n) Z Z' (F n)) atTop (𝓝 ((tiltedLaw D θ Z Z').real (S Z Z'))) := by
    set F : ∀ n : ℕ, (Fin l → Fin (2 * n + 1) → ℝ) → ℝ := fun n ξ => if ∃ i, q (ξ i (j0 n)) then 1 else 0 with hF
    have mF (n : ℕ) : Measurable (F n) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      rw [ofPred_exists]
      exact .iUnion fun i => ((measurable_pi_apply (j0 n)).comp (measurable_pi_apply i)) mq
    have F0 (n : ℕ) (ξ) : 0 ≤ F n ξ := by
      simp only [hF]
      split_ifs <;> norm_num
    refine ⟨F, mF, F0, fun n ξ => ?_, fun n ξ => rfl, fun Z Z' hZ hZ' => ?_⟩
    · simp only [hF]
      split_ifs <;> norm_num
    refine lim Z Z' hZ hZ' _ (mS Z Z') F mF F0 fun n w => ?_
    simp only [hF, pos, indicator_apply, hS, Pi.one_apply]
  constructor
  · obtain ⟨F, mF, F0, F1, Fe, L⟩ := step (fun Z Z' => {w | ∃ i, a < pathAt Z Z' w τ i}) (fun Z Z' => {w | ∃ i, a < pathAt Z Z' w τ i})
      (fun x => a < x) (fun Z Z' => measurableSet_exists_gt Z Z' τ a) measurableSet_Ioi fun _ _ _ => Iff.rfl
    have mono (n : ℕ) : Monotone (F n) := fun ξ ζ h => by
      rw [Fe, Fe]
      split_ifs with p q <;> norm_num
      obtain ⟨i, hi⟩ := p
      exact q ⟨i, hi.trans_le (h i _)⟩
    have r := le_of_tendsto_of_tendsto' (L X Y hX hY) (L X₂ Y₂ hX₂ hY₂) fun n =>
      (meshE_endpoint (k := 2 * n) hD hθ (ht n) (h0 n) (h1 n) hX hY hX₂ hY₂ hXX hYY (mF n) (F1 n)).1 (mono n)
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 r
  · obtain ⟨F, mF, F0, F1, Fe, L⟩ := step (fun Z Z' => {w | ∃ i, pathAt Z Z' w τ i < a}) (fun Z Z' => {w | ∃ i, pathAt Z Z' w τ i < a})
      (fun x => x < a) (fun Z Z' => measurableSet_exists_lt Z Z' τ a) measurableSet_Iio fun _ _ _ => Iff.rfl
    have anti (n : ℕ) : Antitone (F n) := fun ξ ζ h => by
      rw [Fe, Fe]
      split_ifs with p q <;> norm_num
      obtain ⟨i, hi⟩ := p
      exact q ⟨i, (h i _).trans_lt hi⟩
    have r := le_of_tendsto_of_tendsto' (L X₂ Y₂ hX₂ hY₂) (L X Y hX hY) fun n =>
      (meshE_endpoint (k := 2 * n) hD hθ (ht n) (h0 n) (h1 n) hX hY hX₂ hY₂ hXX hYY (mF n) (F1 n)).2 (anti n)
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 r

end SGF.BridgeText
