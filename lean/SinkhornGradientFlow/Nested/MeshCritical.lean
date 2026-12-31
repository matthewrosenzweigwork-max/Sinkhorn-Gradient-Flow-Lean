module
public import SinkhornGradientFlow.Nested.MeshLast
public import SinkhornGradientFlow.Background.CutFactors
import SinkhornGradientFlow.Nested.MeshInverse
import SinkhornGradientFlow.Nested.MeshMass
import SinkhornGradientFlow.Nested.MeshFactors
import SinkhornGradientFlow.Nested.MeshBasic
import SinkhornGradientFlow.Nested.MeshLow
import SinkhornGradientFlow.Background.CutFourier
import SinkhornGradientFlow.Background.CutCritical

/-! # N219: the factors at a fixed scale, and the critical sites

Manuscript, l. 10221-10226. The second factor is positive and analytic with a Gaussian bound. The gradient of `log (F/G)` at the sites is
continuous in the motions and points strictly inwards on the boundary, so Brouwer's theorem gives sites at which all gradients vanish. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

theorem norm_smul_id_le {α : ℝ} (hα : 0 ≤ α) (x : E d) : ‖(α • ContinuousLinearMap.id ℝ (E d)) x‖ ≤ α * ‖x‖ := by
  simp [norm_smul, abs_of_nonneg hα]

/-- the shared functions are the ones of the text -/
theorem shared_eq {D : Par d N} (hD : D.OK) (ϑ : E d → ℝ) (e α : ℝ) {a : ℝ} (ha : 0 < a) (v : E d → ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) :
    Cut.dens ϑ (uu e α v) D.om (D.wt (D.t a)) a (D.l a) (α • ContinuousLinearMap.id ℝ (E d)) (hD.finite_ret e ha).toFinset X f = D.βd ϑ e a α v X f ∧
    Cut.facF ϑ (uu e α v) D.om (D.wt (D.t a)) a (D.l a) (α • ContinuousLinearMap.id ℝ (E d)) (hD.finite_ret e ha).toFinset X f = D.FD ϑ e a α v X f ∧
    Cut.facG (uu e α v) D.om (D.wt (D.t a)) a (α • ContinuousLinearMap.id ℝ (E d)) (hD.finite_ret e ha).toFinset X = D.GD e a α v X := by
  have h1 : Cut.dens ϑ (uu e α v) D.om (D.wt (D.t a)) a (D.l a) (α • ContinuousLinearMap.id ℝ (E d)) (hD.finite_ret e ha).toFinset X f = D.βd ϑ e a α v X f := by
    funext w
    rw [Par.βd, Par.ρR, hD.SR_eq_sum e ha]; rfl
  refine ⟨h1, ?_, ?_⟩
  · funext y
    rw [Cut.facF, h1]; rfl
  · funext y
    rw [Par.GD, hD.SR_eq_sum e ha]; rfl

theorem exists_band_inverse' {D : Par d N} {χ v : E d → ℝ} {e a α : ℝ} {X : Fin N × D.𝓛 → E d} {f : E d → ℝ} (hf : D.IsInverse χ e a α v X f) : ∃ K m, Arr.HasBand K m f := hf.1

/-- the second factor and the sum `∑ σ_i (G/F)(Dz_i) e^{αz_i·w}` at one small scale -/
theorem fixed_scale {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → AnalyticOnNhd ℝ (D.βd ϑ e a α v X f) univ ∧ (∀ x, 0 < D.βd ϑ e a α v X f x) ∧
      (∃ C b : ℝ, 0 < b ∧ ∀ x, |D.βd ϑ e a α v X f x| ≤ C * Real.exp (-(b * ‖x‖ ^ 2))) ∧ (∀ z, 0 < D.FD ϑ e a α v X f z) ∧
      ContDiff ℝ ∞ (D.Lsum ϑ e a α v X f) ∧ ∀ w, 0 < D.Lsum ϑ e a α v X f w := by
  have hD := hF.ok
  obtain ⟨_, _⟩ := hD.isZLattice
  have hK0 := hD.KK_pos k
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨m, C, hm, hbdd⟩ := factors_bounded hF hlam k hv
  obtain ⟨m', U, K₀, hm', hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  refine (((Along.of_scale hK0 hW).and (along_band h3 hlam _)).and ((hbdd.and (ret_nonempty hF hlam k hv)).and (quotient_facts (ϑ := ϑ) hF hlam k hv))).mono hK0
    fun e a α he ha hα hα1 _ ⟨⟨h4, h5⟩, ⟨⟨_, h6⟩, h7⟩, h8⟩ X hX f hf => ?_
  obtain ⟨K', m₁, hb⟩ := exists_band_inverse' hf
  have hne : (hD.finite_ret e ha).toFinset.Nonempty := (Set.Finite.toFinset_nonempty _).2 h7
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨C', b, hb0, hfix⟩ := Cut.factors_fixed (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one (w := D.wt (D.t a)) (isSymbol_iff.1 hF.symϑ)
    (hD.θ₀_pos.trans (hD.θ₀_lt.trans hD.θ₁_lt)) h5 (fun x => hm'.trans_le (h1 _)) hα.le hα1 (norm_smul_id_le hα.le) ha h4.2.1 (F := (hD.finite_ret e ha).toFinset)
    ⟨j₀, hj₀, hD.cubature.pos _⟩ (D.l a) K' m₁
  obtain ⟨-, -, a1, a2, -, -, -, a3⟩ := hfix X (hX.le h4) (fun j hj => hX.2 j (by simpa using hj)) f hb
  obtain ⟨a4, a5⟩ := a3 fun x => hm.trans_le (h6 X hX f hf x).1
  obtain ⟨e1, e2, -⟩ := shared_eq hD ϑ e α ha v X f
  rw [e1] at a1 a2 a4
  rw [e2] at a5
  obtain ⟨q1, -, -, -⟩ := h8 X hX f hf
  have e3 : D.Lsum ϑ e a α v X f = _ := funext fun w => (sums_eq hD ϑ e α ha v X f w).2
  refine ⟨a1, a4, ⟨C', b, hb0, a2⟩, a5, ?_, fun w => ?_⟩
  · rw [e3]
    exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.inner ℝ contDiff_id).exp
  · rw [e3]
    exact Finset.sum_pos (fun j _ => mul_pos (mul_pos (mul_pos (hD.mass_pos ha j) (mul_pos (Cut.g_pos _) (hm'.trans_le (h1 _)))) (div_pos (q1 _) (a5 _))) (Real.exp_pos _)) ⟨j₀, hj₀⟩

/-- one band and one mass of the bracket for all displacements at one scale -/
theorem bracket_band {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a α => ∀ F : Finset (Fin N × D.𝓛), ∃ K' m' : ℝ, ∀ Z : Fin N × D.𝓛 → E d, (∀ j, ‖Z j‖ ≤ a) → (∀ j ∉ F, Z j = 0) →
      Arr.HasBand K' m' fun y => D.Ψ χ e a α v Z y * D.P (D.t a) ((α * a)⁻¹ • y) := by
  have hD := hF.ok
  obtain ⟨_, _⟩ := hD.isZLattice
  have hK0 := hD.KK_pos k
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨m, U, K₀, hm, hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  obtain ⟨C₁, a₁, hC₁, ha₁, ha₁1, hcut⟩ := Cut.hasBand_cutoff (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W (isSymbol_iff.1 hF.symχ) hD.δ_pos 1
  refine (((Along.of_scale hK0 hW).and (along_band h3 hlam _)).and ((Along.of_scale hK0 (Ioo_mem_nhdsGT ha₁)).and (Along.of_scale hK0 (hD.tendsto_t.eventually hD.interp)))).mono hK0
    fun e a α he ha hα hα1 _ ⟨⟨h4, h5⟩, h6, h7⟩ F => ?_
  obtain ⟨ν, θ, h8, h9⟩ := h5.exists_factorRep zero_le_one hU.le
  have hC := hD.C_pos
  have ht := Par.t_pos (D := D) a
  have h10 : Arr.HasBand ((α * a)⁻¹ * √D.n₀) (D.C * (D.t a)⁻¹ ^ D.J) (fun y => D.P (D.t a) ((α * a)⁻¹ • y)) :=
    Cut.hasBand_trigPoly h7.1 (B := fun y => (α * a)⁻¹ • y) (B' := fun l => (α * a)⁻¹ • l) (fun l y => by rw [real_inner_smul_left, real_inner_smul_right]) fun l hl => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have := Real.le_sqrt_of_sq_le hl
      gcongr
  have hS : 0 ≤ ∑ j ∈ F, D.mass a j := Finset.sum_nonneg fun j _ => (hD.mass_pos ha j).le
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  exact ⟨_, _, fun Z hZ hZ' => Arr.HasBand.mul (hcut a ha h6.2.le ν θ _ h8 (D.wt (D.t a)) Z F h4.2.2.2 hZ hZ')
    h10 (mul_nonneg (mul_nonneg hC₁.le hν) (add_nonneg zero_le_one hS)) (by positivity)⟩

/-- **(eq:strict-sites)**, l. 10221–10226: sites at which all gradients vanish -/
theorem exists_critical {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a α => ∃ X, D.IsMotion e a X ∧ ∃ f, D.IsInverse χ e a α v X f ∧ ∀ j ∈ D.ret e a, gradient (D.fX ϑ e a α v X f) (D.pos a X j) = 0 := by
  classical
  have hD := hF.ok
  obtain ⟨_, _⟩ := hD.isZLattice
  have : Countable D.𝓛 := inferInstance
  have hK0 := hD.KK_pos k
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨m, C, hm, hbdd⟩ := factors_bounded hF hlam k hv
  obtain ⟨m', U, K₀, hm', hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  obtain ⟨c₁, -, hsite⟩ := log_ratio_at_sites hF hlam k hB
  obtain ⟨CI, hinv⟩ := exists_inverse hF hlam hv
  refine ((((Along.of_scale hK0 hW).and (along_band h3 hlam _)).and ((hbdd.and (ret_nonempty hF hlam k hv)).and (bracket_band hF hlam k hv))).and ((hsite v hv 1 one_pos).and (hinv _ hK0))).mono hK0
    fun e a α he ha hα hα1 _ ⟨⟨⟨h4, h5⟩, ⟨⟨_, h6⟩, h7⟩, h8⟩, h9, h10⟩ => ?_
  have hr := Par.r_pos (D := D) a
  set F := (hD.finite_ret e ha).toFinset with hFdef
  have hFm : ∀ j, j ∈ F ↔ j ∈ D.ret e a := fun j => (hD.finite_ret e ha).mem_toFinset
  obtain ⟨j₀, hj₀⟩ : F.Nonempty := (Set.Finite.toFinset_nonempty _).2 h7
  obtain ⟨K', m₁, h8⟩ := h8 F
  choose! f hf using fun X hX => (h10 X hX).imp fun f h => h.1
  have hmo : ∀ X : Fin N × D.𝓛 → E d, ((∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ F, X j = 0) → D.IsMotion e a X := fun X h => ⟨h.1, fun j hj => h.2 j fun h' => hj ((hFm j).1 h')⟩
  set V : (Fin N × D.𝓛 → E d) → Fin N × D.𝓛 → E d := fun X j => gradient (D.fX ϑ e a α v X (f X)) (D.pos a X j)
  have hcont : ContinuousOn V {X | (∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ F, X j = 0} := by
    refine continuousOn_pi.2 fun j Y hY => ?_
    refine tendsto_of_seq_tendsto fun x hx => ?_
    set S := {X : Fin N × D.𝓛 → E d | (∀ j, ‖X j‖ ≤ D.r a) ∧ ∀ j ∉ F, X j = 0} with hS
    obtain ⟨g1, g2⟩ := tendsto_nhdsWithin_iff.1 hx
    set x' : ℕ → Fin N × D.𝓛 → E d := fun n => if x n ∈ S then x n else Y with hx'
    have g3 : x' =ᶠ[atTop] x := g2.mono fun n hn => if_pos hn
    have g4 : ∀ n, x' n ∈ S := fun n => by
      by_cases hn : x n ∈ S
      · rw [hx']; simp only [hn, if_true]
      · rw [hx']; simp only [hn, if_false]; exact hY
    have g5 : Tendsto x' atTop (𝓝 Y) := g1.congr' g3.symm
    have g6 := fun j => (tendsto_pi_nhds.1 g5) j
    have hle : ∀ Z ∈ S, (∀ j, ‖Z j‖ ≤ a) ∧ ∀ j ∉ F, Z j = 0 := fun Z hZ => ⟨fun j => (hZ.1 j).trans h4.2.2.1, hZ.2⟩
    have g7 : Tendsto (fun n => D.pos a (x' n) j) atTop (𝓝 (D.pos a Y j)) := tendsto_const_nhds.add (g6 j)
    have key := Cut.tendsto_gradient_logFG (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one (w := D.wt (D.t a)) (isSymbol_iff.1 hF.symϑ)
      (hD.θ₀_pos.trans (hD.θ₀_lt.trans hD.θ₁_lt)) h5 (fun x => hm'.trans_le (h1 _)) hα.le hα1 (norm_smul_id_le hα.le) ha h4.2.1 (F := F)
      ⟨j₀, hj₀, hD.cubature.pos _⟩ (D.l a) (isSymbol_iff.1 hF.symχ) (X := x') (Y := Y) (fun n => hle _ (g4 n)) (hle _ hY) g6 (Q := fun y => D.P (D.t a) ((α * a)⁻¹ • y)) h8
      (e := fun n => f (x' n)) (e' := f Y) (fun n => hf _ (hmo _ (g4 n))) (hf _ (hmo _ hY)) (fun x => hm.trans_le (h6 Y (hmo _ hY) _ (hf _ (hmo _ hY)) x).1) g7
    have e1 : ∀ X, (fun y => Real.log (Cut.facF ϑ (uu e α v) D.om (D.wt (D.t a)) a (D.l a) (α • ContinuousLinearMap.id ℝ (E d)) F X (f X) y /
        Cut.facG (uu e α v) D.om (D.wt (D.t a)) a (α • ContinuousLinearMap.id ℝ (E d)) F X y)) = D.fX ϑ e a α v X (f X) := fun X => by
      obtain ⟨-, e2, e3⟩ := shared_eq hD ϑ e α ha v X (f X)
      rw [hFdef, e2, e3]; rfl
    simp only [e1] at key
    exact key.congr' (g3.mono fun n hn => by rw [hn]; rfl)
  have hin : ∀ X : Fin N × D.𝓛 → E d, (∀ j, ‖X j‖ ≤ D.r a) → (∀ j ∉ F, X j = 0) → ∀ j ∈ F, ‖X j‖ = D.r a → ⟪V X j, X j⟫ < 0 := by
    intro X x1 x2 j hj hXj
    have hX := hmo X ⟨x1, x2⟩
    have e2 : D.pos a X j - D.pos0 a j = X j := by rw [show D.pos a X j = D.pos0 a j + X j from rfl, add_sub_cancel_left]
    have := (h9 X hX (f X) (hf X hX) j ((hFm j).1 hj)).2.2 (D.pos a X j) (by rw [e2, hXj])
    rwa [e2] at this
  obtain ⟨X, x1, x2, x3⟩ := Cut.exists_common_zero F hr hcont hin
  exact ⟨X, hmo X ⟨x1, x2⟩, f X, hf X (hmo X ⟨x1, x2⟩), fun j hj => x3 j ((hFm j).2 hj)⟩
end SGF.MeshText
