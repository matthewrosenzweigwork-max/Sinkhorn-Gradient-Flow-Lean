module
public import SinkhornGradientFlow.Nested.MeshSites
import SinkhornGradientFlow.Nested.MeshTruncate
import SinkhornGradientFlow.Background.CutDensity

/-! # N218: the lower bound of `ρ_R` and the Gaussian moment

Manuscript, l. 10139-10156. The projection of `αw` to the box is moved to the smaller box by a dilation; a site near the moved point is
retained. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

theorem norm_le_of_box {x : E d} {R : ℝ} (h : ∀ i, |x i| ≤ R) (hR : 0 ≤ R) : ‖x‖ ≤ √d * R := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (h i) 2 : ‖x i‖ ^ 2 ≤ R ^ 2))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hR]

namespace Par
variable {D : Par d N}

theorem isClosed_Q (e a : ℝ) : IsClosed (D.Q e a) := by
  have : D.Q e a = ⋂ i, {z : E d | |z i| ≤ D.R e a} := by ext z; simp [Q]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem zero_mem_Q {e a : ℝ} (h : 0 ≤ D.R e a) : (0 : E d) ∈ D.Q e a := fun i => by simpa using h

/-- **l. 10139–10146**, at every point; the constants depend on the array only -/
theorem OK.exists_lower (hD : D.OK) (W : ℝ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (B₀ e a α : ℝ), D.Small W a → C * a ≤ (D.withB B₀).R e a → ∀ X, (D.withB B₀).IsMotion e a X →
    ∀ (v : E d → ℝ) (m U : ℝ), 0 < m → (∀ x, m ≤ v x) → (∀ x, |v x| ≤ U) → ∀ y,
      c * m * a ^ d * Real.exp (-((Metric.infDist y ((D.withB B₀).Q e a) + C * a) ^ 2 / 2)) ≤ (D.withB B₀).ρR e a α v X y := by
  obtain ⟨_, _⟩ := hD.isZLattice
  have hom := fun k => (hD.cubature.pos k).le
  obtain ⟨C₁, hC₁, hsite⟩ := Cut.exists_site_near (𝓛 := D.𝓛) hom hD.cubature.sum_one W
  obtain ⟨C₂, -, hsum⟩ := hD.exists_sum_bound W
  have : Nonempty (Fin N) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hD.cubature.sum_one
    simp at this
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min D.om
  have hcov : 0 < ZLattice.covolume D.𝓛 := ZLattice.covolume_pos D.𝓛 volume
  have h0 := hD.cubature.pos k₀
  refine ⟨(1 + √d) * C₁ + 1, ZLattice.covolume D.𝓛 * D.om k₀ * (2 * Real.pi) ^ (-(d : ℝ) / 2), by positivity, by positivity, fun B₀ e a α ha hR (X : Fin N × D.𝓛 → E d) hX v m U hm h1 h2 y => ?_⟩
  have ha0 := ha.1
  have hs := (hsum B₀ e a α ha X hX v m U hm h1 h2).2.2.2.2.2.2 y
  set R := (D.withB B₀).R e a with hRdef
  have hd0 : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hR1 : C₁ * a < R := by nlinarith [mul_pos hC₁ ha0, mul_nonneg hd0 (mul_pos hC₁ ha0).le]
  have hR0 : 0 < R := (mul_pos hC₁ ha0).trans hR1
  obtain ⟨q, hq, hq'⟩ := (isClosed_Q (D := D.withB B₀) e a).exists_infDist_eq_dist ⟨0, zero_mem_Q hR0.le⟩ y
  obtain ⟨j, -, hj⟩ := hsite (D.wt (D.t a)) a ha.2.2.2 ha0 ((1 - C₁ * a / R) • q)
  have hθ : 0 ≤ C₁ * a / R := by positivity
  have hθ1 : C₁ * a / R ≤ 1 := (div_le_one hR0).2 hR1.le
  have hret : j ∈ (D.withB B₀).ret e a := fun i => by
    have e1 : (D.withB B₀).pos0 a j i = (Cut.pos D.𝓛 (D.wt (D.t a)) a j - (1 - C₁ * a / R) • q) i + (1 - C₁ * a / R) * q i := by
      change Cut.pos D.𝓛 (D.wt (D.t a)) a j i = _; simp
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - C₁ * a / R)]
    have h3 := (abs_apply_le_norm (Cut.pos D.𝓛 (D.wt (D.t a)) a j - (1 - C₁ * a / R) • q) i).trans hj
    have h4 : (1 - C₁ * a / R) * |q i| ≤ (1 - C₁ * a / R) * R := mul_le_mul_of_nonneg_left (hq i) (by linarith)
    have h5 : (1 - C₁ * a / R) * R = R - C₁ * a := by field_simp
    linarith
  have hdist : ‖y - D.pos a X j‖ ≤ Metric.infDist y ((D.withB B₀).Q e a) + ((1 + √d) * C₁ + 1) * a := by
    have e1 : y - D.pos a X j = (y - q) + ((C₁ * a / R) • q + (-(Cut.pos D.𝓛 (D.wt (D.t a)) a j - (1 - C₁ * a / R) • q) + -X j)) := by
      have e2 : D.pos a X j = Cut.pos D.𝓛 (D.wt (D.t a)) a j + X j := rfl
      rw [e2, sub_smul, one_smul]; abel
    rw [e1, hq', dist_eq_norm]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
    have h3 : ‖(C₁ * a / R) • q‖ ≤ √d * (C₁ * a) := by
      rw [norm_smul, Real.norm_of_nonneg hθ]
      calc _ ≤ C₁ * a / R * (√d * R) := mul_le_mul_of_nonneg_left (norm_le_of_box hq hR0.le) hθ
        _ = _ := by field_simp
    have h4 := norm_add_le (-(Cut.pos D.𝓛 (D.wt (D.t a)) a j - (1 - C₁ * a / R) • q)) (-X j)
    rw [norm_neg, norm_neg] at h4
    have h5 : ‖X j‖ ≤ a := (hX.1 j).trans ha.2.2.1
    linarith
  have hpos : ∀ i : Fin N × D.𝓛, 0 ≤ D.mass a i * (uu e α v (D.pos a X i) * g (y - D.pos a X i)) := fun i =>
    mul_nonneg (hD.mass_pos ha0 i).le (mul_nonneg (hm.le.trans (h1 _)) (by unfold g; positivity))
  have hle : D.mass a j * (uu e α v (D.pos a X j) * g (y - D.pos a X j)) ≤ (D.withB B₀).ρR e a α v X y :=
    (show Summable fun i : (D.withB B₀).ret e a => D.mass a i.1 * (uu e α v (D.pos a X i.1) * g (y - D.pos a X i.1)) from
      hs.comp_injective Subtype.val_injective).le_tsum (⟨j, hret⟩ : (D.withB B₀).ret e a) fun i _ => hpos i.1
  refine le_trans ?_ hle
  have hg : (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-((Metric.infDist y ((D.withB B₀).Q e a) + ((1 + √d) * C₁ + 1) * a) ^ 2 / 2)) ≤ g (y - D.pos a X j) := by
    unfold g
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    linarith
  calc _ = a ^ d * ZLattice.covolume D.𝓛 * D.om k₀ * (m * ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
        Real.exp (-((Metric.infDist y ((D.withB B₀).Q e a) + ((1 + √d) * C₁ + 1) * a) ^ 2 / 2)))) := by ring
    _ ≤ a ^ d * ZLattice.covolume D.𝓛 * D.om j.1 * (uu e α v (D.pos a X j) * g (y - D.pos a X j)) := by
      have h6 := hk₀ j.1
      have h7 : m ≤ uu e α v (D.pos a X j) := h1 _
      have h8 := h0.trans_le h6
      have h9 := hm.trans_le h7
      gcongr
    _ = D.mass a j * (uu e α v (D.pos a X j) * g (y - D.pos a X j)) := rfl

/-- the size of the box -/
theorem R_ge {D : Par d N} (hB : 0 < D.B₀) (C : ℝ) {lam K : ℝ} (hK : 0 < K) : Along K lam fun e a _ => C * a ≤ D.R e a ∧ 0 < D.R e a := by
  have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), |C| * e ≤ D.B₀ := by
    have : Tendsto (fun e : ℝ => |C| * e) (𝓝[>] 0) (𝓝 (|C| * 0)) := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul _
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds hB)).mono fun _ h => h.le
  have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ≤ 1 := by filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with a h using h.2.le
  refine ((Along.of_eps h1).and (Along.of_scale hK h2)).mono hK fun e a α he ha _ _ _ ⟨h3, h4⟩ => ?_
  have h5 : 0 < D.R e a := div_pos hB (mul_pos he ha)
  refine ⟨?_, h5⟩
  rw [R, le_div_iff₀ (by positivity)]
  have h6 : C * a * (e * a) ≤ |C| * e * a ^ 2 := by nlinarith [le_abs_self C, mul_pos he (pow_pos ha 2)]
  have h7 : |C| * e * a ^ 2 ≤ |C| * e := mul_le_of_le_one_right (by positivity) (pow_le_one₀ ha.le h4)
  linarith

theorem OK.KK_pos (hD : D.OK) (k : ℕ) : 0 < D.KK k := by
  have := hD.b_pos
  have : 0 ≤ max (d : ℝ) k := le_max_of_le_left (Nat.cast_nonneg d)
  unfold KK; positivity
end Par

/-- **l. 10142–10156**: the lower bound of `ρ_R`, the Gaussian bound of the quotient, and the Gaussian moment of the second factor -/
theorem lower_bound {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ C : ℝ, ∀ v : E d → ℝ, IsBandLimitedFactor v →
    ∃ c Cv : ℝ, 0 < c ∧ ∀ B₀ : ℝ, 0 < B₀ → Along (D.KK k) lam fun e a α => ∀ X, (D.withB B₀).IsMotion e a X → (∀ w : E d,
      c * a ^ d * Real.exp (-(1 / 2 * (Metric.infDist (α • w) ((D.withB B₀).Q e a) + C * a) ^ 2)) ≤ (D.withB B₀).ρR e a α v X (α • w) ∧
      g w / (D.withB B₀).ρR e a α v X (α • w) ≤ Cv * a⁻¹ ^ d * Real.exp (-(1 / 2 * (1 - α ^ 2) * ‖w‖ ^ 2) + C * a * ‖w‖ + C * a ^ 2)) ∧
      ∀ f, (D.withB B₀).IsInverse χ e a α v X f → ∃ b : ℝ, 0 < b ∧ Integrable fun w => (D.withB B₀).βd ϑ e a α v X f w * Real.exp (b * ‖w‖ ^ 2) := by
  have hD := hF.ok
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨C, c, hC, hc, hlow⟩ := hD.exists_lower W
  obtain ⟨C₂, hC₂, hsum⟩ := hD.exists_sum_bound W
  obtain ⟨C₃, hC₃, hT⟩ := hD.smooth_Tμ hF.symϑ W
  refine ⟨C + C ^ 2, fun v hv => ?_⟩
  obtain ⟨m, U, K, hm, hU, hK, h1, h2, h3⟩ := band_facts hD.dim hv
  refine ⟨c * m, (2 * Real.pi) ^ (-(d : ℝ) / 2) * (c * m)⁻¹, by positivity, fun B₀ hB₀ => ?_⟩
  have hK0 := hD.KK_pos k
  refine ((Along.of_scale hK0 hW).and (Par.R_ge (D := D.withB B₀) hB₀ C hK0)).mono hK0 fun e a α he ha hα hα1 hαe ⟨h4, h5, h6⟩ X hX => ?_
  have hlow' := hlow B₀ e a α h4 h5 X hX v m U hm h1 h2
  have hinf : ∀ y, Metric.infDist y ((D.withB B₀).Q e a) ≤ ‖y‖ := fun y => by
    simpa using Metric.infDist_le_dist_of_mem (x := y) (Par.zero_mem_Q h6.le)
  constructor
  · intro w
    have h7 := hlow' (α • w)
    constructor
    · refine le_trans ?_ h7
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h8 : (Metric.infDist (α • w) ((D.withB B₀).Q e a) + C * a) ^ 2 ≤ (Metric.infDist (α • w) ((D.withB B₀).Q e a) + (C + C ^ 2) * a) ^ 2 := by
        have := Metric.infDist_nonneg (x := α • w) (s := (D.withB B₀).Q e a)
        gcongr; nlinarith [sq_nonneg C]
      linarith
    · have h8 : c * m * a ^ d * Real.exp (-((α * ‖w‖ + C * a) ^ 2 / 2)) ≤ (D.withB B₀).ρR e a α v X (α • w) := by
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) h7
        have h9 := hinf (α • w)
        rw [norm_smul, Real.norm_of_nonneg hα.le] at h9
        have := pow_le_pow_left₀ (by have := Metric.infDist_nonneg (x := α • w) (s := (D.withB B₀).Q e a); positivity) (add_le_add_left h9 (C * a)) 2
        linarith
      have h10 : 0 < c * m * a ^ d * Real.exp (-((α * ‖w‖ + C * a) ^ 2 / 2)) := by positivity
      calc _ ≤ g w / (c * m * a ^ d * Real.exp (-((α * ‖w‖ + C * a) ^ 2 / 2))) := div_le_div_of_nonneg_left (by unfold g; positivity) h10 h8
        _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (c * m)⁻¹ * a⁻¹ ^ d * Real.exp (-‖w‖ ^ 2 / 2 + (α * ‖w‖ + C * a) ^ 2 / 2) := by
          unfold g; rw [Real.exp_add, Real.exp_neg ((α * ‖w‖ + C * a) ^ 2 / 2), inv_pow]; field_simp
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have h11 : α * (C * a * ‖w‖) ≤ C * a * ‖w‖ := mul_le_of_le_one_left (by positivity) hα1.le
          have h12 : 0 ≤ C ^ 2 * a * ‖w‖ := by positivity
          have h13 : 0 ≤ C * a ^ 2 := by positivity
          have h14 : 0 ≤ C ^ 2 * a ^ 2 := by positivity
          nlinarith
  · rintro f ⟨⟨K', m', hf⟩, -⟩
    obtain ⟨s1, s2, s3, s4, s5, -, -⟩ := hsum B₀ e a α h4 X hX v m U hm h1 h2
    obtain ⟨t1, t2⟩ := hT a h4 X fun j => (hX.1 j).trans h4.2.2.1
    have hf' : Arr.HasBand (max K' 0) (max m' 0) f := (show Arr.HasBand K' m' f from hf).mono (le_max_left _ _) (le_max_left _ _)
    have hfb := hf'.abs_le (le_max_right _ _) (le_max_right _ _)
    have hα2 : 0 < 1 - α ^ 2 := by nlinarith
    have hcm : Continuous ((D.withB B₀).cX ϑ e a α v X f) := by
      have e1 := t1.continuous
      have e2 := (h3.contDiff (n := 0)).continuous
      have e3 := (hf'.contDiff (n := 0)).continuous
      change Continuous fun w => uu e α v w * D.Tμ ϑ a X w + D.l a * f w
      unfold uu; fun_prop
    have hcb : ∀ w, |(D.withB B₀).cX ϑ e a α v X f w| ≤ U * C₃ + D.l a * max m' 0 := fun w => by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul (h2 _) (t2 w) (abs_nonneg _) hU.le
      · rw [abs_mul, abs_of_pos (Par.l_pos (D := D.withB B₀) a)]
        exact mul_le_mul_of_nonneg_left (hfb w) (Par.l_pos (D := D) a).le
    have hρb : ∀ y, |D.ρ e a α v X y| ≤ C₂ * U := fun y => by rw [abs_of_nonneg ((s4 y).trans (s3 y))]; exact s5 y
    have key := Cut.abs_density_le (A := α • ContinuousLinearMap.id ℝ (E d)) (α := α) (m := c * m * a ^ d) (R := C * a) hα.le hα1
      (fun x => by simp [norm_smul, abs_of_pos hα]) (by positivity) (by positivity) hcb hρb (ρ := (D.withB B₀).ρR e a α v X) (fun y => by
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (hlow' y)
        have := pow_le_pow_left₀ (by have := Metric.infDist_nonneg (x := y) (s := (D.withB B₀).Q e a); positivity) (add_le_add_left (hinf y) (C * a)) 2
        linarith)
    refine ⟨(1 - α ^ 2) / 8, by positivity, ?_⟩
    have hm1 : Measurable ((D.withB B₀).βd ϑ e a α v X f) := by
      have e1 := hcm.measurable
      have e2 := s1.continuous.measurable
      have e3 := s2.continuous.measurable
      have e4 : Measurable (g : E d → ℝ) := by unfold g; fun_prop
      change Measurable fun w => g w * (D.withB B₀).cX ϑ e a α v X f w * (D.ρ e a α v X (α • w) / (D.withB B₀).ρR e a α v X (α • w))
      fun_prop
    refine ((Cut.integrable_gauss_exp (V := E d) (b := (1 - α ^ 2) / 8) (by positivity) 0).const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (U * C₃ + D.l a * max m' 0) *
      (C₂ * U / (c * m * a ^ d)) * Real.exp ((C * a) ^ 2 / 2 + α ^ 2 * (C * a) ^ 2 / (1 - α ^ 2)))).mono' (hm1.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_right (key w) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc (_ * _), ← Real.exp_add]
    congr 2
    simp; ring
end SGF.MeshText
