module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exponential rates in `1/a²`

Support for Proposition 5.5 (manuscript, Section 5.4, "The parameters", from line 6300). `Rate L a s f` says that `f` is
at most of the order `exp (-s/a²)` as `a → 0`, up to factors of smaller exponential order: powers of `1/a` and
`exp (C/a)` have rate zero. -/

@[expose] public section
open Filter Topology Set
noncomputable section
namespace SGF
variable {ι : Type*} {L : Filter ι} {a : ι → ℝ} {s s' : ℝ} {f g : ι → ℝ}

/-- `f` is of order at most `exp (-s/a²)`, up to factors of smaller exponential order -/
def Rate (L : Filter ι) (a : ι → ℝ) (s : ℝ) (f : ι → ℝ) : Prop :=
  ∀ s' < s, ∀ᶠ i in L, |f i| ≤ Real.exp (-(s' / a i ^ 2))

theorem eventually_pos (ha : Tendsto a L (𝓝[>] 0)) : ∀ᶠ i in L, 0 < a i :=
  ha.eventually (eventually_mem_nhdsWithin)

theorem eventually_lt (ha : Tendsto a L (𝓝[>] 0)) {b : ℝ} (hb : 0 < b) : ∀ᶠ i in L, a i < b :=
  (ha.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hb)

theorem tendsto_inv_atTop (ha : Tendsto a L (𝓝[>] 0)) : Tendsto (fun i => (a i)⁻¹) L atTop :=
  tendsto_inv_nhdsGT_zero.comp ha

theorem Rate.mono (hf : Rate L a s f) (h : s' ≤ s) : Rate L a s' f := fun r hr => hf r (hr.trans_le h)

theorem Rate.of_le (hg : Rate L a s g) (h : ∀ᶠ i in L, |f i| ≤ |g i|) : Rate L a s f := fun r hr => by
  filter_upwards [hg r hr, h] with i h1 h2 using h2.trans h1

theorem Rate.mul (hf : Rate L a s f) (hg : Rate L a s' g) : Rate L a (s + s') fun i => f i * g i := fun r hr => by
  filter_upwards [hf (s - (s + s' - r) / 2) (by linarith), hg (s' - (s + s' - r) / 2) (by linarith)] with i h1 h2
  rw [abs_mul]
  refine (mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

theorem rate_exp_inv (ha : Tendsto a L (𝓝[>] 0)) (C : ℝ) : Rate L a 0 fun i => Real.exp (C * (a i)⁻¹) := fun r hr => by
  filter_upwards [(tendsto_inv_atTop ha).eventually_ge_atTop (C / -r), eventually_pos ha] with i h1 h2
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have h3 : 0 < (a i)⁻¹ := inv_pos.2 h2
  rw [div_le_iff₀ (by linarith)] at h1
  have h4 : -(r / a i ^ 2) = (a i)⁻¹ * -r * (a i)⁻¹ := by field_simp
  rw [h4]; gcongr

theorem rate_const (ha : Tendsto a L (𝓝[>] 0)) (C : ℝ) : Rate L a 0 fun _ => C := by
  refine (rate_exp_inv ha (|C|)).of_le ?_
  filter_upwards [(tendsto_inv_atTop ha).eventually_ge_atTop 1] with i h1
  rw [abs_of_pos (Real.exp_pos _)]
  have := Real.add_one_le_exp (|C| * (a i)⁻¹)
  nlinarith [abs_nonneg C]

theorem rate_inv (ha : Tendsto a L (𝓝[>] 0)) : Rate L a 0 fun i => (a i)⁻¹ := by
  refine (rate_exp_inv ha 1).of_le ?_
  filter_upwards [eventually_pos ha] with i h1
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.2 h1), one_mul]
  linarith [Real.add_one_le_exp (a i)⁻¹]

theorem rate_exp (s : ℝ) : Rate L a s fun i => Real.exp (-(s / a i ^ 2)) := fun r hr => by
  refine .of_forall fun i => ?_
  rw [abs_of_pos (Real.exp_pos _)]; gcongr

theorem Rate.pow_zero_rate (ha : Tendsto a L (𝓝[>] 0)) (hf : Rate L a 0 f) (n : ℕ) : Rate L a 0 fun i => f i ^ n := by
  induction n with
  | zero => simpa using rate_const ha 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem Rate.pow (hf : Rate L a s f) (ha : Tendsto a L (𝓝[>] 0)) (n : ℕ) : Rate L a (n * s) fun i => f i ^ n := by
  induction n with
  | zero => simpa using rate_const ha 1
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul hf

theorem Rate.const_mul (hf : Rate L a s f) (ha : Tendsto a L (𝓝[>] 0)) (C : ℝ) : Rate L a s fun i => C * f i := by
  simpa using (rate_const ha C).mul hf

/-- a rate beats every constant times a slower exponential -/
theorem Rate.eventually_le (hf : Rate L a s f) (ha : Tendsto a L (𝓝[>] 0)) (h : s' < s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in L, |f i| ≤ δ * Real.exp (-(s' / a i ^ 2)) := by
  filter_upwards [(hf.const_mul ha δ⁻¹) s' h] with i hi
  rwa [abs_mul, abs_of_pos (inv_pos.2 hδ), inv_mul_le_iff₀ hδ] at hi

theorem Rate.eventually_small (hf : Rate L a s f) (ha : Tendsto a L (𝓝[>] 0)) (h : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in L, |f i| ≤ δ := by
  simpa using hf.eventually_le ha h hδ

theorem Rate.tendsto (hf : Rate L a s f) (ha : Tendsto a L (𝓝[>] 0)) (h : 0 < s) : Tendsto f L (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun i => |f i|) (.of_forall fun i => le_rfl) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf.eventually_small ha h (half_pos hε)] with i hi
  rw [Real.dist_eq, sub_zero, abs_abs]; linarith

theorem Rate.add (hf : Rate L a s f) (hg : Rate L a s g) (ha : Tendsto a L (𝓝[>] 0)) :
    Rate L a s fun i => f i + g i := fun r hr => by
  filter_upwards [hf.eventually_le ha hr (half_pos one_pos), hg.eventually_le ha hr (half_pos one_pos)] with i h1 h2
  refine (abs_add_le _ _).trans ?_
  linarith
end SGF
