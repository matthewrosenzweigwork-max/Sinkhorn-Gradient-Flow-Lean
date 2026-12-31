module
public import SinkhornGradientFlow.Nested.MeshArray
public import SinkhornGradientFlow.Background.Rates

/-! # Statements for all small `ε` along `a⁻² = K log (1/ε)`

Support for Section 8.2 (manuscript, l. 9985-10262, rows N216-N219): `Along` as a filter statement, the limits of the scale `a`, of the
size `t` and of `α`, and N216, l. 9985-9987 and 10031-10032. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ} {K lam : ℝ} {Q Q' : ℝ → ℝ → ℝ → Prop}

theorem along_iff : Along K lam Q ↔ ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α → α < 1 → 1 - α ^ 2 = e * lam * α → Q e (√(K * Real.log (1 / e)))⁻¹ α := by
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
  exact ⟨fun ⟨e₀, h0, h⟩ => ⟨e₀, h0, fun e he α => h e α he.1 he.2⟩, fun ⟨e₀, h0, h⟩ => ⟨e₀, h0, fun e α h1 h2 => h ⟨h1, h2⟩ α⟩⟩

theorem Along.and (h : Along K lam Q) (h' : Along K lam Q') : Along K lam fun e a α => Q e a α ∧ Q' e a α := by
  rw [along_iff] at *
  filter_upwards [h, h'] with e h1 h2 α a1 a2 a3 using ⟨h1 α a1 a2 a3, h2 α a1 a2 a3⟩

/-- the scale tends to zero -/
theorem tendsto_scale (hK : 0 < K) : Tendsto (fun e : ℝ => (√(K * Real.log (1 / e)))⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
  have h1 : Tendsto (fun e : ℝ => K * Real.log (1 / e)) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop hK ?_
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_sqrt_atTop.comp h1)

theorem Along.of_scale (hK : 0 < K) {P : ℝ → Prop} (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), P a) : Along K lam fun _ a _ => P a :=
  along_iff.2 (((tendsto_scale hK).eventually h).mono fun _ h _ _ _ _ => h)

theorem Along.of_eps {P : ℝ → Prop} (h : ∀ᶠ e in 𝓝[>] (0 : ℝ), P e) : Along K lam fun e _ _ => P e :=
  along_iff.2 (h.mono fun _ h _ _ _ _ => h)

/-- the relations that hold at every point of the family -/
theorem Along.mono (hK : 0 < K) (h : Along K lam Q) (h' : ∀ e a α : ℝ, 0 < e → 0 < a → 0 < α → α < 1 → 1 - α ^ 2 = e * lam * α → Q e a α → Q' e a α) : Along K lam Q' := by
  have h1 := h.and (Along.of_scale hK (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioi 0))
  rw [along_iff] at *
  filter_upwards [h1, self_mem_nhdsWithin] with e h2 he α a1 a2 a3 using h' _ _ _ he (h2 α a1 a2 a3).2 a1 a2 a3 (h2 α a1 a2 a3).1

/-- **l. 9985–9987 and 10031–10032**: `1 - α² = ελα` has one solution in `(0,1)`, and it is at least `α₀` for small `ε` -/
theorem alpha_near_one {lam α₀ : ℝ} (hlam : 0 < lam) (h0 : α₀ < 1) : (∀ e : ℝ, 0 < e → ∃! α : ℝ, 0 < α ∧ α < 1 ∧ 1 - α ^ 2 = e * lam * α) ∧
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e α : ℝ, 0 < e → e < e₀ → 0 < α → α < 1 → 1 - α ^ 2 = e * lam * α → α₀ ≤ α := by
  constructor
  · intro e he
    have hs : 0 < e * lam := mul_pos he hlam
    set s := e * lam
    have h1 : √(s ^ 2 + 4) ^ 2 = s ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have h2 : s < √(s ^ 2 + 4) := Real.lt_sqrt_of_sq_lt (by linarith)
    have h3 : √(s ^ 2 + 4) < s + 2 := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
    refine ⟨(√(s ^ 2 + 4) - s) / 2, ⟨by linarith, by linarith, by nlinarith⟩, fun β ⟨b1, _, b3⟩ => ?_⟩
    have h4 : (β - (√(s ^ 2 + 4) - s) / 2) * (β + (√(s ^ 2 + 4) + s) / 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · linarith
  · rcases le_or_gt α₀ 0 with h | h
    · exact ⟨1, one_pos, fun e α _ _ h1 _ _ => h.trans h1.le⟩
    · have h1 : 0 < 1 - α₀ ^ 2 := by nlinarith
      refine ⟨(1 - α₀ ^ 2) / lam, by positivity, fun e α he he0 ha ha1 hα => ?_⟩
      by_contra! hlt
      rw [lt_div_iff₀ hlam] at he0
      have h2 : α ^ 2 < α₀ ^ 2 := by gcongr
      have h3 : e * lam * α ≤ e * lam := mul_le_of_le_one_right (mul_pos he hlam).le ha1.le
      linarith

theorem Along.alpha (hlam : 0 < lam) {α₀ : ℝ} (h0 : α₀ < 1) : Along K lam fun _ _ α => α₀ ≤ α := by
  obtain ⟨e₀, h, h'⟩ := (alpha_near_one hlam h0).2
  exact ⟨e₀, h, fun e α h1 h2 h3 h4 h5 => h' e α h1 h2 h3 h4 h5⟩

namespace Par
variable {D : Par d N}

theorem t_pos (a : ℝ) : 0 < D.t a := Real.exp_pos _
theorem r_pos (a : ℝ) : 0 < D.r a := Real.rpow_pos_of_pos (t_pos a) _
theorem l_pos (a : ℝ) : 0 < D.l a := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (t_pos a) _)

theorem rpow_t (a s : ℝ) : D.t a ^ s = Real.exp (-(s * D.b / a ^ 2)) := by rw [t, ← Real.exp_mul]; congr 1; ring
theorem r_eq (a : ℝ) : D.r a = Real.exp (-(D.L₁ * D.b / a ^ 2)) := rpow_t a _
theorem l_eq (a : ℝ) : D.l a = Real.exp (-((D.us ^ 2 / 2 + D.B * D.b) / a ^ 2)) := by
  rw [l, rpow_t, ← Real.exp_add]; congr 1; ring
theorem inv_t_pow (a : ℝ) (J : ℕ) : (D.t a)⁻¹ ^ J = Real.exp (J * D.b / a ^ 2) := by
  rw [t, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring

/-- the rates in `e^{-s/a²}` -/
theorem rate_t : Rate (𝓝[>] 0) (fun a => a) D.b D.t := rate_exp _
theorem rate_r : Rate (𝓝[>] 0) (fun a => a) (D.L₁ * D.b) D.r := by
  have h := rate_exp (L := 𝓝[>] (0 : ℝ)) (a := fun a => a) (D.L₁ * D.b)
  rwa [show D.r = fun a => Real.exp (-(D.L₁ * D.b / a ^ 2)) from funext r_eq]
theorem rate_l : Rate (𝓝[>] 0) (fun a => a) (D.us ^ 2 / 2 + D.B * D.b) D.l := by
  have h := rate_exp (L := 𝓝[>] (0 : ℝ)) (a := fun a => a) (D.us ^ 2 / 2 + D.B * D.b)
  rwa [show D.l = fun a => Real.exp (-((D.us ^ 2 / 2 + D.B * D.b) / a ^ 2)) from funext l_eq]
theorem rate_inv_pow (n : ℕ) : Rate (𝓝[>] (0 : ℝ)) (fun a => a) 0 fun a => a⁻¹ ^ n := (rate_inv tendsto_id).pow_zero_rate tendsto_id n

theorem OK.L₁_pos (hD : D.OK) : 0 < D.L₁ := by have := hD.L₁_gt; have := D.J.cast_nonneg (α := ℝ); linarith
theorem OK.B_pos (hD : D.OK) : 0 < D.B := by have := hD.B_gt; have := D.J.cast_nonneg (α := ℝ); linarith

theorem OK.tendsto_t (hD : D.OK) : Tendsto D.t (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨rate_t.tendsto tendsto_id hD.b_pos, .of_forall t_pos⟩

/-- `r_a` is small compared with every power of `a` -/
theorem OK.r_le (hD : D.OK) (n : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), D.r a ≤ η * a ^ n := by
  have h := (rate_r.mul (rate_inv_pow n) (L := 𝓝[>] (0 : ℝ))).eventually_small tendsto_id (by have := mul_pos hD.L₁_pos hD.b_pos; linarith) hη
  filter_upwards [h, self_mem_nhdsWithin] with a h1 (ha : 0 < a)
  rw [abs_of_pos (mul_pos (r_pos a) (by positivity)), inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1
  exact h1
theorem OK.t_le (hD : D.OK) (n : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), D.t a ≤ η * a ^ n := by
  have h := (rate_t.mul (rate_inv_pow n) (L := 𝓝[>] (0 : ℝ))).eventually_small tendsto_id (by have := hD.b_pos; linarith) hη
  filter_upwards [h, self_mem_nhdsWithin] with a h1 (ha : 0 < a)
  rw [abs_of_pos (mul_pos (t_pos a) (by positivity)), inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1
  exact h1
end Par
end SGF.MeshText
