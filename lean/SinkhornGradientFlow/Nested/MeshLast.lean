module
public import SinkhornGradientFlow.Nested.MeshPeak
import SinkhornGradientFlow.Nested.MeshInverse
import SinkhornGradientFlow.Nested.MeshMass
import SinkhornGradientFlow.Nested.MeshFactors
import SinkhornGradientFlow.Background.CutQuotient
import SinkhornGradientFlow.Background.CutFactors

/-! # N219: the last logarithm

Manuscript, l. 10228-10240. The two sums differ by the factors `(G/F)(Dz_i)`, which are `1 + O(ℓ_a t^{-J})` on the box. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped Nat ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- the two sums as sums over the retained points -/
theorem sums_eq {D : Par d N} (hD : D.OK) (ϑ : E d → ℝ) (e α : ℝ) {a : ℝ} (ha : 0 < a) (v : E d → ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) (w : E d) :
    D.L₀ e a α v X w = ∑ j ∈ (hD.finite_ret e ha).toFinset, D.mass a j * (g (D.pos a X j) * uu e α v (D.pos a X j)) * Real.exp ⟪α • D.pos a X j, w⟫ ∧
    D.Lsum ϑ e a α v X f w = ∑ j ∈ (hD.finite_ret e ha).toFinset, D.mass a j * (g (D.pos a X j) * uu e α v (D.pos a X j)) *
      (D.GD e a α v X (D.pos a X j) / D.FD ϑ e a α v X f (D.pos a X j)) * Real.exp ⟪α • D.pos a X j, w⟫ := by
  constructor
  · rw [Par.L₀, hD.SR_eq_sum e ha]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Par.Lsum, hD.SR_eq_sum e ha]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- there is a retained point -/
theorem ret_nonempty {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a _ => (D.ret e a).Nonempty := by
  refine (along_second hF hlam k hv hF.ok.B₀_pos).mono (hF.ok.KK_pos k) fun e a α he ha hα hα1 _ h => ?_
  obtain ⟨-, -, -, h1, -⟩ := h 0 ⟨fun j => by rw [Pi.zero_apply, norm_zero]; exact (Par.r_pos (D := D) a).le, fun j _ => rfl⟩
  by_contra hne
  have h2 := h1 0
  have h3 : IsEmpty (D.ret e a) := isEmpty_coe_sort.2 (not_nonempty_iff_eq_empty.1 hne)
  change 0 < ∑' j : D.ret e a, _ at h2
  rw [tsum_empty] at h2
  exact lt_irrefl _ h2

/-- the moved retained points lie in the box -/
theorem pos_mem_box {D : Par d N} {e a : ℝ} {X : Fin N × D.𝓛 → E d} (hX : D.IsMotion e a X) {j : Fin N × D.𝓛} (hj : j ∈ D.ret e a) : D.pos a X j ∈ D.box e a :=
  ball_subset_box hj (by rw [show D.pos a X j = D.pos0 a j + X j from rfl, add_sub_cancel_left]; exact hX.1 j)

/-- the ratios `G/F` at the points -/
theorem inverse_ratio {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a α => 2 * (D.C + 1) * (D.l a * (D.t a)⁻¹ ^ D.J) ≤ 1 / 2 ∧ ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ z ∈ D.box e a,
      0 < D.FD ϑ e a α v X f z ∧ |D.GD e a α v X z / D.FD ϑ e a α v X f z - 1| ≤ 2 * (D.C + 1) * (D.l a * (D.t a)⁻¹ ^ D.J) := by
  refine ((quotient_bound hF hlam k hB hv).and (quotient_facts (ϑ := ϑ) hF hlam k hv)).mono (hF.ok.KK_pos k) fun e a α he ha hα hα1 _ ⟨⟨h1, h2⟩, h3⟩ =>
    ⟨by linarith, fun X hX f hf z hz => ?_⟩
  obtain ⟨q1, -, -, q4⟩ := h3 X hX f hf
  have h4 := h2 X hX f hf z hz
  have h5 := q4 z
  set h := D.l a * D.P (D.t a) (a⁻¹ • z) + D.Rem ϑ e a α v X f z
  have h6 := abs_le.1 (h4.trans h1)
  have h7 : 0 < 1 + h := by linarith
  have h8 : D.FD ϑ e a α v X f z = (1 + h) * D.GD e a α v X z := by rw [← h5, div_mul_cancel₀ _ (q1 z).ne']
  refine ⟨h8 ▸ mul_pos h7 (q1 z), ?_⟩
  have h9 : D.GD e a α v X z / D.FD ϑ e a α v X f z - 1 = -(h * (1 + h)⁻¹) := by
    have := (q1 z).ne'
    rw [h8]; field_simp; ring
  have h10 : (1 + h)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h7 two_pos]; linarith
  rw [h9, abs_neg, abs_mul, abs_of_pos (inv_pos.2 h7)]
  calc _ ≤ |h| * 2 := by gcongr
    _ ≤ _ := by linarith

/-- **l. 10228–10240**: the last logarithm in `C^k_b`; the constant depends on `k`, `D` only -/
theorem last_logarithm {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) : ∃ C : ℝ,
    ∀ v : E d → ℝ, IsBandLimitedFactor v → Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f →
      (∀ i ≤ k, ∀ w, ‖iteratedFDeriv ℝ i (fun w => Real.log (D.Lsum ϑ e a α v X f w / D.L₀ e a α v X w)) w‖ ≤ C * (1 + D.R e a) ^ k * D.l a * (D.t a)⁻¹ ^ D.J) ∧
      (1 + D.R e a) ^ k * D.l a * (D.t a)⁻¹ ^ D.J ≤ C * e⁻¹ ^ k * a⁻¹ ^ k * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) ∧
      e⁻¹ ^ k * a⁻¹ ^ k * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) ≤ C * e⁻¹ ^ k * Real.exp (-(D.b / 2 / a ^ 2)) := by
  have hD := hF.ok
  have hK0 := hD.KK_pos k
  have hC := hD.C_pos
  have hB₀ := hD.B₀_pos
  have hb := hD.b_pos
  obtain ⟨C₀, hC₀, hq⟩ := Cut.quotient_of_sums (d := d) k
  have hBg := hD.B_gt
  have r1 := eventually_pow_exp k (show D.b / 2 < (D.B - D.J) * D.b by nlinarith)
  have he1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ≤ 1 := by filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with a h using h.2.le
  have hd0 := Real.sqrt_nonneg (d : ℝ)
  set c₁ := C₀ * (√d + 1) ^ k * (2 * (D.C + 1)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨c₁ + (1 + D.B₀) ^ k + 1, fun v hv => ?_⟩
  obtain ⟨m, U, K₀, hm, hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  refine (((inverse_ratio hF hlam k hB hv).and (ret_nonempty hF hlam k hv)).and ((Par.R_ge hB₀ 0 hK0).and ((Along.of_eps he1).and
    (Along.of_scale hK0 (r1.and (he1.and (hD.r_le 0 (half_pos one_pos)))))))).mono hK0
    fun e a α he ha hα hα1 _ ⟨⟨⟨h4, h5⟩, h6⟩, ⟨_, h7⟩, h8, h9, h10, h11⟩ X hX f hf => ?_
  have ht := Par.t_pos (D := D) a
  have hl := Par.l_pos (D := D) a
  have hr := Par.r_pos (D := D) a
  have hr1 : D.r a ≤ 1 / 2 := by simpa using h11
  have hLJ : 0 < D.l a * (D.t a)⁻¹ ^ D.J := by positivity
  refine ⟨fun i hi w => ?_, ?_, ?_⟩
  · set F := (hD.finite_ret e ha).toFinset with hFdef
    have hFm : ∀ {j}, j ∈ F → j ∈ D.ret e a := fun hj => (hD.finite_ret e ha).mem_toFinset.1 hj
    have hFne : F.Nonempty := (Set.Finite.toFinset_nonempty _).2 h6
    set M := (√d + 1) * (1 + D.R e a) with hM
    have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hz : ∀ j ∈ F, ‖α • D.pos a X j‖ ≤ M := fun j hj => by
      have h12 := norm_le_of_box (x := D.pos a X j) (pos_mem_box hX (hFm hj)) (by linarith)
      rw [norm_smul, Real.norm_of_nonneg hα.le]
      calc _ ≤ 1 * (√d * (D.R e a + 2 * D.r a)) := by gcongr
        _ ≤ 1 * (√d * (1 + D.R e a)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hd0) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h13 := (hq F (fun j => D.mass a j * (g (D.pos a X j) * uu e α v (D.pos a X j))) (fun j => D.GD e a α v X (D.pos a X j) / D.FD ϑ e a α v X f (D.pos a X j))
      (fun j => α • D.pos a X j) M _ hFne (fun j _ => mul_pos (hD.mass_pos ha j) (mul_pos (Cut.g_pos _) (hm.trans_le (h1 _)))) (by linarith) hz (by positivity)
      (fun j hj => (h5 X hX f hf _ (pos_mem_box hX (hFm hj))).2) i hi w).2.2.2 h4
    have e1 : (fun w => Real.log (D.Lsum ϑ e a α v X f w / D.L₀ e a α v X w)) = _ := funext fun w => by
      rw [(sums_eq hD ϑ e α ha v X f w).1, (sums_eq hD ϑ e α ha v X f w).2]
    rw [e1]
    refine h13.trans ?_
    calc _ ≤ C₀ * M ^ k * (2 * (D.C + 1) * (D.l a * (D.t a)⁻¹ ^ D.J)) := by gcongr
      _ = c₁ * ((1 + D.R e a) ^ k * D.l a * (D.t a)⁻¹ ^ D.J) := by rw [hM, hc₁, mul_pow]; ring
      _ ≤ (c₁ + (1 + D.B₀) ^ k + 1) * ((1 + D.R e a) ^ k * D.l a * (D.t a)⁻¹ ^ D.J) := by
        gcongr
        have : 0 < (1 + D.B₀) ^ k := by positivity
        linarith
      _ = _ := by ring
  · have h14 := pow_le_pow_left₀ (by positivity) (Par.R_le (D := D) hB₀ he h8 ha h10) k
    have h15 : D.l a * (D.t a)⁻¹ ^ D.J ≤ Real.exp (-((D.B - D.J) * D.b / a ^ 2)) := by
      rw [← Par.l_mul]; exact le_mul_of_one_le_right hLJ.le (Real.one_le_exp (by positivity))
    calc _ = (1 + D.R e a) ^ k * (D.l a * (D.t a)⁻¹ ^ D.J) := by ring
      _ ≤ ((1 + D.B₀) * (e⁻¹ * a⁻¹)) ^ k * Real.exp (-((D.B - D.J) * D.b / a ^ 2)) := by gcongr
      _ = (1 + D.B₀) ^ k * (e⁻¹ ^ k * a⁻¹ ^ k * Real.exp (-((D.B - D.J) * D.b / a ^ 2))) := by rw [mul_pow, mul_pow]; ring
      _ ≤ (c₁ + (1 + D.B₀) ^ k + 1) * (e⁻¹ ^ k * a⁻¹ ^ k * Real.exp (-((D.B - D.J) * D.b / a ^ 2))) := by gcongr; linarith
      _ = _ := by ring
  · calc _ = e⁻¹ ^ k * (a⁻¹ ^ k * Real.exp (-((D.B - D.J) * D.b / a ^ 2))) := by ring
      _ ≤ e⁻¹ ^ k * Real.exp (-(D.b / 2 / a ^ 2)) := by gcongr
      _ ≤ (c₁ + (1 + D.B₀) ^ k + 1) * (e⁻¹ ^ k * Real.exp (-(D.b / 2 / a ^ 2))) := le_mul_of_one_le_left (by positivity) (by
        have : 0 < (1 + D.B₀) ^ k := by positivity
        linarith)
      _ = _ := by ring
end SGF.MeshText
