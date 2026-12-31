module
public import SinkhornGradientFlow.Independent.MeshDensity
public import SinkhornGradientFlow.Independent.DerivLog

/-! # Expectations on a mesh as ratios of integrals of the weight of the ordered arrays

Facts for N244 and N245 (manuscript l. 11296–11400): the mesh expectations of `mesh_limit`, the correlation
inequalities for an increasing tilt, and a mesh with a given time among its times -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l k : ℕ}

section corr
variable {n m : ℕ} {φ T F : (Fin n → Fin m → ℝ) → ℝ≥0∞} (mφ : Measurable φ) (mT : Measurable T) (mF : Measurable F)
  (hφ : ∀ x y, φ x * φ y ≤ φ (x ⊓ y) * φ (x ⊔ y)) (hT : Monotone T)
include mφ mT mF hφ hT

/-- a tilt by an increasing factor raises the expectation of an increasing function -/
theorem tilt_monotone (hF : Monotone F) :
    (∫⁻ x, φ x * F x) * (∫⁻ x, φ x * T x) ≤ (∫⁻ x, φ x * (T x * F x)) * ∫⁻ x, φ x := by
  have h := FourFunctions.fkg_lintegral (fourFunctions_array m n) mφ mF mT hF hT hφ
  rw [mul_comm (∫⁻ x, φ x * (T x * F x))]
  simp only [mul_comm (F _) (φ _), mul_comm (T _) (φ _), mul_comm (F _ * T _) (φ _)] at h
  simpa only [mul_comm (T _) (F _)] using h

/-- and lowers that of a decreasing function -/
theorem tilt_antitone (hF : Antitone F) :
    (∫⁻ x, φ x * (T x * F x)) * (∫⁻ x, φ x) ≤ (∫⁻ x, φ x * F x) * ∫⁻ x, φ x * T x := by
  refine fourFunctions_array m n _ _ _ _ (mφ.mul (mT.mul mF)) mφ (mφ.mul mF) (mφ.mul mT) fun x y => ?_
  calc φ x * (T x * F x) * φ y = (φ x * φ y) * (F x * T x) := by ring
    _ ≤ (φ (x ⊓ y) * φ (x ⊔ y)) * (F (x ⊓ y) * T (x ⊔ y)) :=
        mul_le_mul' (hφ x y) (mul_le_mul' (hF inf_le_left) (hT le_sup_left))
    _ = φ (x ⊓ y) * F (x ⊓ y) * (φ (x ⊔ y) * T (x ⊔ y)) := by ring

end corr

/-- a mesh with `τ` at its middle and widths at most `1/(n+1)` -/
theorem exists_split_mesh {τ : I} (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ∃ t : ∀ n : ℕ, Fin (2 * n + 2 + 1) → I, (∀ n, StrictMono (t n)) ∧ (∀ n, t n 0 = 0) ∧ (∀ n, t n (Fin.last _) = 1) ∧
      (∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ j : Fin (2 * n + 2), (t n j.succ : ℝ) - t n j.castSucc ≤ δ) ∧
      ∀ n, t n (⟨n, by lia⟩ : Fin (2 * n + 1)).succ.castSucc = τ := by
  obtain ⟨t0, t1⟩ := hτ
  set a : ℝ := (τ : ℝ) with ha
  set f : ℕ → ℕ → ℝ := fun n j =>
    if j ≤ n + 1 then a * j / (n + 1) else a + (1 - a) * ((j : ℝ) - (n + 1)) / (n + 1) with hf
  have step (n j : ℕ) : f n (j + 1) - f n j = (if j < n + 1 then a else 1 - a) / (n + 1) := by
    have p : (0 : ℝ) < n + 1 := by positivity
    simp only [hf]
    by_cases h : j < n + 1
    · rw [ite_eq_left (show j + 1 ≤ n + 1 by lia),
        ite_eq_left h.le, ite_eq_left h]
      push_cast
      field_simp
      ring
    · rw [ite_eq_right (show ¬ j + 1 ≤ n + 1 by lia), ite_eq_right h]
      by_cases h' : j ≤ n + 1
      · have e : j = n + 1 := by lia
        rw [ite_eq_left h', e]
        push_cast
        field_simp
        ring
      · rw [ite_eq_right h']
        push_cast
        field_simp
        ring
  have pos (n j : ℕ) : f n j < f n (j + 1) := by
    have : 0 < f n (j + 1) - f n j := by
      rw [step]
      refine div_pos ?_ (by positivity)
      split_ifs
      · exact t0
      · exact sub_pos.2 t1
    linarith
  have mono (n : ℕ) : StrictMono (f n) := strictMono_nat_of_lt_succ (pos n)
  have z (n : ℕ) : f n 0 = 0 := by simp [hf]
  have one (n : ℕ) : f n (2 * n + 2) = 1 := by
    have p : (0 : ℝ) < n + 1 := by positivity
    simp only [hf]
    rw [ite_eq_right (show ¬ 2 * n + 2 ≤ n + 1 by lia)]
    push_cast
    field_simp
    ring
  have mem (n : ℕ) (j : Fin (2 * n + 2 + 1)) : f n j ∈ I := by
    refine ⟨?_, ?_⟩
    · rw [← z n]
      exact (mono n).monotone (Nat.zero_le _)
    · rw [← one n]
      exact (mono n).monotone (Nat.le_of_lt_succ j.2)
  refine ⟨fun n j => ⟨f n j, mem n j⟩, fun n i j h => Subtype.coe_lt_coe.1 (mono n h), fun n => Subtype.ext (z n),
    fun n => Subtype.ext (one n), fun δ hδ => ?_, fun n => Subtype.ext ?_⟩
  · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hδ] with n hn j
    change f n (j + 1) - f n j ≤ δ
    rw [step]
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hn
    split_ifs
    · exact t1.le
    · exact sub_le_self _ t0.le
  · change f n (n + 1) = a
    have p : (0 : ℝ) < n + 1 := by positivity
    simp only [hf, le_refl, ite_true]
    push_cast
    field_simp

/-- the mesh expectation of a nonnegative function of the positions -/
def meshE (D : ℝ → ℝ → ℝ) (θ : ℝ) (t : Fin (k + 3) → I) (X Y : Fin l → ℝ) (F : (Fin l → Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  (meshZ D θ t X Y fun ξ => ENNReal.ofReal (F ξ)).toReal / (meshZ D θ t X Y 1).toReal

section mesh
variable {C : ℝ} {D : ℝ → ℝ → ℝ} (hD : IsBridgePotential C D) {θ : ℝ} {t : Fin (k + 3) → I} (ht : StrictMono t)
  (h0 : t 0 = 0) (h1 : t (Fin.last _) = 1) {X Y : Fin l → ℝ} (hX : StrictMono X) (hY : StrictMono Y)

theorem isOpen_orderedArrays : IsOpen (orderedArrays l k) := by
  have e : orderedArrays l k = ⋂ j, ⋂ a : Fin l, ⋂ b : Fin l, {ξ | a < b → ξ a j < ξ b j} := by
    ext ξ
    simp only [orderedArrays, mem_ofPred_eq, mem_iInter, StrictMono]
  rw [e]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  by_cases h : a < b
  · simpa [h] using isOpen_lt (f := fun ξ : Fin l → Fin (k + 1) → ℝ => ξ a j) (g := fun ξ => ξ b j)
      ((continuous_apply j).comp (continuous_apply a)) ((continuous_apply j).comp (continuous_apply b))
  · simp [h]

include hD ht in
theorem meshZ_one_ne_zero (X Y : Fin l → ℝ) : meshZ D θ t X Y 1 ≠ 0 := by
  have m := measurable_meshDens (θ := θ) (t := t) hD.continuousOn X Y
  simp only [meshZ, Pi.one_apply, mul_one]
  rw [Ne, lintegral_eq_zero_iff m]
  intro h
  have ne : (orderedArrays l k).Nonempty := by
    refine ⟨fun i _ => ((i : ℕ) : ℝ), fun j a b hab => ?_⟩
    change ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ)
    exact Nat.cast_lt.2 hab
  refine (isOpen_orderedArrays.measure_pos volume ne).ne' (measure_mono_null (fun ξ hξ => ?_) (ae_iff.1 h))
  simp only [mem_ofPred_eq, Pi.zero_apply, meshDens, hξ, ite_true, ENNReal.ofReal_eq_zero, not_le]
  exact gridWeight_pos D θ (strictMono_realMesh ht) _ _ _

include hD in
theorem measurable_meshExp : Measurable fun w : Fin l → C(I, ℝ) => Real.exp (θ *
    ∑ j : Fin (k + 2), ((t j.succ : ℝ) - t j.castSucc) * ∑ i, D (t j.succ) (pathAt X Y w (t j.succ) i)) := by
  refine Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)))
  have c : Continuous fun x => D (t j.succ) x :=
    hD.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨(t j.succ).2, mem_univ _⟩
  have p : Continuous fun w : Fin l → C(I, ℝ) => pathAt X Y w (t j.succ) i := by
    unfold pathAt; fun_prop
  exact (c.comp p).measurable

include hD ht h0 h1 hX hY

theorem meshZ_one_ne_top (hθ : θ ∈ Icc (0 : ℝ) 1) : meshZ D θ t X Y 1 ≠ ⊤ := by
  have e := lintegral_mesh_ordered (θ := θ) ht h0 h1 hD.continuousOn hX hY (H := 1) measurable_const
  simp only [Pi.one_apply, one_mul] at e
  set B : ℝ := ∑ _j : Fin (k + 2), ∑ _i : Fin l, |C| with hB
  have le (w : Fin l → C(I, ℝ)) : θ * ∑ j : Fin (k + 2), ((t j.succ : ℝ) - t j.castSucc) *
      ∑ i, D (t j.succ) (pathAt X Y w (t j.succ) i) ≤ B := by
    have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have s : ∑ j : Fin (k + 2), ((t j.succ : ℝ) - t j.castSucc) *
        ∑ i, D (t j.succ) (pathAt X Y w (t j.succ) i) ≤ B := by
      refine Finset.sum_le_sum fun j _ => ?_
      have w0 : 0 ≤ (t j.succ : ℝ) - t j.castSucc := sub_nonneg.2 (ht j.castSucc_lt_succ).le
      have w1 : (t j.succ : ℝ) - t j.castSucc ≤ 1 :=
        (sub_le_self _ (t j.castSucc).2.1).trans (t j.succ).2.2
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        (hD.le _ (t j.succ).2 _).trans (le_abs_self C)) w0).trans ?_
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) w1
    refine (mul_le_mul_of_nonneg_left s hθ.1).trans (mul_le_of_le_one_left B0 hθ.2)
  have hp : 0 < (∏ i, heatKernel 1 (X i - Y i))⁻¹ := by
    refine inv_pos.2 (Finset.prod_pos fun i _ => ?_)
    have : (0 : ℝ) < 2 * Real.pi * 1 := by positivity
    unfold heatKernel
    positivity
  intro top
  rw [top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne'] at e
  have fin : ∫⁻ w in {w : Fin l → C(I, ℝ) | ∀ j, StrictMono (pathAt X Y w (t j))}, ENNReal.ofReal (Real.exp (θ *
      ∑ j : Fin (k + 2), ((t j.succ : ℝ) - t j.castSucc) * ∑ i, D (t j.succ) (pathAt X Y w (t j.succ) i)))
      ∂freeLaw l < ⊤ := by
    have : IsProbabilityMeasure (freeLaw l) := by unfold freeLaw; infer_instance
    refine (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le w))).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact fin.ne e

theorem meshZ_one_toReal_pos (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 < (meshZ D θ t X Y 1).toReal :=
  ENNReal.toReal_pos (meshZ_one_ne_zero hD ht X Y) (meshZ_one_ne_top hD ht h0 h1 hX hY hθ)

/-- the mesh expectation in terms of the paths -/
theorem mesh_ratio {F : (Fin l → Fin (k + 1) → ℝ) → ℝ} (mF : Measurable F) (F0 : ∀ ξ, 0 ≤ F ξ) :
    (∫ w in {w | ∀ j, StrictMono (pathAt X Y w (t j))}, F (posAt t X Y w) * Real.exp (θ *
          ∑ j : Fin (k + 2), ((t j.succ : ℝ) - t j.castSucc) * ∑ i, D (t j.succ) (pathAt X Y w (t j.succ) i))
          ∂freeLaw l) /
        ∫ w in {w | ∀ j, StrictMono (pathAt X Y w (t j))}, Real.exp (θ *
          ∑ j : Fin (k + 2), ((t j.succ : ℝ) - t j.castSucc) * ∑ i, D (t j.succ) (pathAt X Y w (t j.succ) i))
          ∂freeLaw l = meshE D θ t X Y F := by
  have mE := measurable_meshExp (θ := θ) (t := t) (X := X) (Y := Y) hD
  have mpos : Measurable fun w : Fin l → C(I, ℝ) => posAt t X Y w := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    have p : Continuous fun w : Fin l → C(I, ℝ) => pathAt X Y w (t j.succ.castSucc) i := by
      unfold pathAt; fun_prop
    exact p.measurable
  have hp : 0 < (∏ i, heatKernel 1 (X i - Y i))⁻¹ := by
    refine inv_pos.2 (Finset.prod_pos fun i _ => ?_)
    have : (0 : ℝ) < 2 * Real.pi * 1 := by positivity
    unfold heatKernel
    positivity
  have num : ∀ G : (Fin l → Fin (k + 1) → ℝ) → ℝ, Measurable G → (∀ ξ, 0 ≤ G ξ) →
      ∫ w in {w | ∀ j, StrictMono (pathAt X Y w (t j))}, G (posAt t X Y w) * Real.exp (θ *
          ∑ j : Fin (k + 2), ((t j.succ : ℝ) - t j.castSucc) * ∑ i, D (t j.succ) (pathAt X Y w (t j.succ) i))
          ∂freeLaw l =
        (∏ i, heatKernel 1 (X i - Y i))⁻¹ * (meshZ D θ t X Y fun ξ => ENNReal.ofReal (G ξ)).toReal := by
    intro G mG G0
    have m : Measurable fun w : Fin l → C(I, ℝ) => G (posAt t X Y w) * Real.exp (θ *
        ∑ j : Fin (k + 2), ((t j.succ : ℝ) - t j.castSucc) * ∑ i, D (t j.succ) (pathAt X Y w (t j.succ) i)) :=
      (mG.comp mpos).mul mE
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun w => mul_nonneg (G0 _) (Real.exp_pos _).le)
      m.aestronglyMeasurable]
    simp only [ENNReal.ofReal_mul (G0 _)]
    rw [lintegral_mesh_ordered (θ := θ) ht h0 h1 hD.continuousOn hX hY
      (H := fun ξ => ENNReal.ofReal (G ξ)) mG.ennreal_ofReal, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le]
  have den := num 1 measurable_const fun _ => zero_le_one
  simp only [Pi.one_apply, one_mul, ENNReal.ofReal_one] at den
  rw [num F mF F0, den, meshE, mul_div_mul_left _ _ hp.ne']
  rfl

end mesh

end SGF.BridgeText
