module
public import SinkhornGradientFlow.Defs.Basic

/-!
# The return chain in the proof of Lemma 8.1 (`sh:cancel`, manuscript lines 9847–9888)

A state is `(x₀, x, A)`: the starting point, the current point and the accumulated weighted action
`A = ∑ |move|² / weight`. The pointwise Cauchy–Schwarz inequality `|x₀ - x|² ≤ (∑ weights) · A`
replaces Minkowski's inequality on path space and gives the same constant.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SGF.Cancellation

variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

/-- move the current point with the kernel `κ`, adding `|move|² / w` to the action -/
def move (κ : Kernel V V) (w : ℝ≥0) (ρ : Measure (V × V × ℝ≥0∞)) : Measure (V × V × ℝ≥0∞) :=
  (ρ ⊗ₘ κ.comap (fun p => p.2.1) (by fun_prop)).map
    fun z => (z.1.1, z.2, z.1.2.2 + ‖z.1.2.1 - z.2‖ₑ ^ 2 / w)

/-- the law of the current point -/
def pos (ρ : Measure (V × V × ℝ≥0∞)) : Measure V := ρ.map fun p => p.2.1

/-- the law of the starting point -/
def start (ρ : Measure (V × V × ℝ≥0∞)) : Measure V := ρ.map fun p => p.1

/-- the expected action -/
def pot (ρ : Measure (V × V × ℝ≥0∞)) : ℝ≥0∞ := ∫⁻ p, p.2.2 ∂ρ

lemma measurable_moveMap (w : ℝ≥0) : Measurable fun z : (V × V × ℝ≥0∞) × V =>
    (z.1.1, z.2, z.1.2.2 + ‖z.1.2.1 - z.2‖ₑ ^ 2 / (w : ℝ≥0∞)) := by
  have : Measurable fun z : (V × V × ℝ≥0∞) × V => z.1.2.1 - z.2 := by fun_prop
  have h2 : Measurable fun z : (V × V × ℝ≥0∞) × V => ‖z.1.2.1 - z.2‖ₑ := this.eNorm
  fun_prop

section move
variable (κ : Kernel V V) [IsMarkovKernel κ] (w : ℝ≥0) (ρ : Measure (V × V × ℝ≥0∞)) [SFinite ρ]

lemma lintegral_move {F : V × V × ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂(move κ w ρ)
      = ∫⁻ p, ∫⁻ y, F (p.1, y, p.2.2 + ‖p.2.1 - y‖ₑ ^ 2 / w) ∂(κ p.2.1) ∂ρ := by
  rw [move, lintegral_map hF (measurable_moveMap w), Measure.lintegral_compProd]
  · rfl
  · exact hF.comp (measurable_moveMap w)

lemma pos_move : pos (move κ w ρ) = κ ∘ₘ pos ρ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [pos, lintegral_map hf (by fun_prop), lintegral_move κ w ρ (by fun_prop),
    Measure.lintegral_bind κ.aemeasurable hf.aemeasurable, pos,
    lintegral_map hf.lintegral_kernel (by fun_prop)]

lemma start_move : start (move κ w ρ) = start ρ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [start, lintegral_map hf (by fun_prop), lintegral_move κ w ρ (by fun_prop), start,
    lintegral_map hf (by fun_prop)]
  exact lintegral_congr fun p => by simp

/-- the action added by one move from the law `m` -/
def moveCost (κ : Kernel V V) (w : ℝ≥0) (m : Measure V) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ 2 / w ∂(κ x) ∂m

lemma measurable_cost (w : ℝ≥0) :
    Measurable (Function.uncurry fun x y : V => ‖x - y‖ₑ ^ 2 / (w : ℝ≥0∞)) := by
  have : Measurable fun z : V × V => z.1 - z.2 := by fun_prop
  exact (this.eNorm.pow_const 2).div_const _

lemma pot_move : pot (move κ w ρ) = pot ρ + moveCost κ w (pos ρ) := by
  have h := (measurable_cost (V := V) w).lintegral_kernel_prod_right (κ := κ)
  rw [pot, lintegral_move κ w ρ (by fun_prop), pot, moveCost, pos,
    lintegral_map h (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rw [lintegral_add_left measurable_const]
  simp

end move

instance isFiniteMeasure_move (κ : Kernel V V) [IsMarkovKernel κ] (w : ℝ≥0)
    (ρ : Measure (V × V × ℝ≥0∞)) [IsFiniteMeasure ρ] : IsFiniteMeasure (move κ w ρ) := by
  unfold move; infer_instance

instance sFinite_move (κ : Kernel V V) [IsMarkovKernel κ] (w : ℝ≥0)
    (ρ : Measure (V × V × ℝ≥0∞)) [SFinite ρ] : SFinite (move κ w ρ) := by
  unfold move; infer_instance

/-- the states at the beginning of the rounds: move by `κ`, keep with density `s`, move back by `lam` -/
def chain (κ lam : Kernel V V) (s : V → ℝ≥0∞) (wp wm : ℕ → ℝ≥0) (μ : Measure V) :
    ℕ → Measure (V × V × ℝ≥0∞)
  | 0 => μ.map fun x => (x, x, 0)
  | j + 1 => move lam (wm j) ((move κ (wp j) (chain κ lam s wp wm μ j)).withDensity fun p => s p.2.1)

instance sFinite_chain (κ lam : Kernel V V) [IsMarkovKernel κ] [IsMarkovKernel lam]
    (s : V → ℝ≥0∞) (wp wm : ℕ → ℝ≥0) (μ : Measure V) [SFinite μ] (j : ℕ) :
    SFinite (chain κ lam s wp wm μ j) := by
  induction j with
  | zero => unfold chain; infer_instance
  | succ j ih => unfold chain; infer_instance

lemma pos_withDensity (ρ : Measure (V × V × ℝ≥0∞)) {g : V → ℝ≥0∞} (hg : Measurable g) :
    pos (ρ.withDensity fun p => g p.2.1) = (pos ρ).withDensity g := by
  have hm : Measurable fun p : V × V × ℝ≥0∞ => p.2.1 := by fun_prop
  refine Measure.ext fun B hB => ?_
  rw [pos, Measure.map_apply hm hB, withDensity_apply _ (hm hB), withDensity_apply _ hB, pos,
    setLIntegral_map hB hg hm]

lemma withDensity_add_one_sub {X : Type*} [MeasurableSpace X] (ρ : Measure X) {r s : X → ℝ≥0∞}
    (hr : Measurable r) (h : ∀ x, r x + s x = 1) :
    ρ.withDensity r + ρ.withDensity s = ρ := by
  rw [← withDensity_add_left hr]
  have : r + s = 1 := funext h
  rw [this, withDensity_one]

lemma le_withDensity_one {X : Type*} [MeasurableSpace X] (ρ : Measure X) {r : X → ℝ≥0∞}
    (h : ∀ x, r x ≤ 1) : ρ.withDensity r ≤ ρ :=
  (withDensity_mono (ae_of_all _ h)).trans_eq withDensity_one

/-- the weighted Cauchy–Schwarz step -/
lemma sq_add_le {a b S w : ℝ≥0} {A : ℝ≥0∞} (hw : w ≠ 0) (h : (a : ℝ≥0∞) ^ 2 ≤ S * A) :
    ((a + b : ℝ≥0) : ℝ≥0∞) ^ 2 ≤ (S + w) * (A + (b : ℝ≥0∞) ^ 2 / w) := by
  induction A with
  | top =>
    rw [top_add, ENNReal.mul_top (by simp [hw])]
    exact le_top
  | coe A =>
    have h' : a ^ 2 ≤ S * A := by exact_mod_cast h
    rw [← ENNReal.coe_pow, ← ENNReal.coe_add, ← ENNReal.coe_pow,
      ← ENNReal.coe_div hw, ← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe]
    have h'' : (a : ℝ) ^ 2 ≤ S * A := by exact_mod_cast h'
    have hw' : (0 : ℝ) < w := by exact_mod_cast pos_iff_ne_zero.2 hw
    push_cast
    have key : 2 * (a : ℝ) * b ≤ w * A + S * (b ^ 2 / w) := by
      rcases eq_or_lt_of_le S.coe_nonneg with hS | hS
      · have : (a : ℝ) ^ 2 ≤ 0 := by simpa [← show (0 : ℝ) = S from hS] using h''
        have ha : (a : ℝ) = 0 := by nlinarith [a.2]
        rw [ha, mul_zero, zero_mul]; positivity
      · have h2 : w * (a : ℝ) ^ 2 / S ≤ w * A := by
          rw [div_le_iff₀ hS]; nlinarith
        refine le_trans ?_ (add_le_add h2 le_rfl)
        have : w * (a : ℝ) ^ 2 / S + S * (b ^ 2 / w) - 2 * a * b
            = (w * a - S * b) ^ 2 / (S * w) := by
          have h1 : (S : ℝ) ≠ 0 := hS.ne'
          have h3 : (w : ℝ) ≠ 0 := hw'.ne'
          field_simp
          ring
        have : 0 ≤ (w * (a : ℝ) - S * b) ^ 2 / (S * w) := by positivity
        linarith
    have e : ((S : ℝ) + w) * (A + b ^ 2 / w) = S * A + w * A + S * (b ^ 2 / w) + b ^ 2 := by
      have h3 : (w : ℝ) ≠ 0 := hw'.ne'
      field_simp
      ring
    nlinarith [e, key, h'']

/-- `|x₀ - x|² ≤ S · A` almost surely -/
def Inv (S : ℝ≥0) (ρ : Measure (V × V × ℝ≥0∞)) : Prop :=
  ∀ᵐ p ∂ρ, ‖p.1 - p.2.1‖ₑ ^ 2 ≤ (S : ℝ≥0∞) * p.2.2

lemma inv_move (κ : Kernel V V) [IsMarkovKernel κ] {S w : ℝ≥0} (hw : w ≠ 0)
    {ρ : Measure (V × V × ℝ≥0∞)} [SFinite ρ] (h : Inv S ρ) : Inv (S + w) (move κ w ρ) := by
  have hm : MeasurableSet {q : V × V × ℝ≥0∞ | ‖q.1 - q.2.1‖ₑ ^ 2 ≤ ((S + w : ℝ≥0) : ℝ≥0∞) * q.2.2} := by
    have : Measurable fun q : V × V × ℝ≥0∞ => q.1 - q.2.1 := by fun_prop
    exact measurableSet_le (this.eNorm.pow_const 2) (by fun_prop)
  rw [Inv, move, ae_map_iff (measurable_moveMap w).aemeasurable hm]
  refine (Measure.ae_compProd_iff (hm.preimage (measurable_moveMap w))).2 ?_
  filter_upwards [h] with p hp
  refine ae_of_all _ fun y => ?_
  have h1 := sq_add_le (b := ‖p.2.1 - y‖₊) hw (a := ‖p.1 - p.2.1‖₊) hp
  refine le_trans ?_ (h1.trans_eq ?_)
  · refine pow_le_pow_left₀ zero_le ?_ 2
    refine ENNReal.coe_le_coe.2 ?_
    have := norm_sub_le_norm_sub_add_norm_sub p.1 p.2.1 y
    exact_mod_cast this
  · rw [ENNReal.coe_add]; rfl

end SGF.Cancellation
