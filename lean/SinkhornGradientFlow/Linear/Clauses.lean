module
public import SinkhornGradientFlow.Linear.Dynamics

/-! # The clauses of Theorem 2.5 in coordinates

The formula for the linearized operator with an arbitrary normalized dual pair and an arbitrary smooth density, and the expansion of the
characteristics. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Lin
variable {d : ℕ} {ε : Coeff} {p : PTwo (E d)} {m L : ℝ} {U : E d → ℝ} {A : GradientFields p →L[ℝ] GradientFields p}

/-- two positive continuous densities of the same law agree -/
theorem density_unique {ρ σ : E d → ℝ} (h : ∀ x, 0 < ρ x) (h' : ∀ x, 0 < σ x) (c : Continuous ρ) (c' : Continuous σ)
    (e : p.meas = volume.withDensity fun x => ENNReal.ofReal (ρ x)) (e' : p.meas = volume.withDensity fun x => ENNReal.ofReal (σ x)) : ρ = σ := by
  have h1 := (withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).1 (e.symm.trans e')
  have h2 : ρ =ᵐ[(volume : Measure (E d))] σ := h1.mono fun x hx => (ENNReal.ofReal_eq_ofReal_iff (h x).le (h' x).le).1 hx
  exact (c.ae_eq_iff_eq volume c').1 h2

theorem divF_basisFun (ρ φ : E d → ℝ) (x : E d) : divF (EuclideanSpace.basisFun (Fin d) ℝ) ρ φ x =
    -(ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => ρ y * gradient φ y i) x (EuclideanSpace.single i 1) := by
  have hb : ∀ (i : Fin d) (v : E d), ⟪(EuclideanSpace.basisFun (Fin d) ℝ) i, v⟫ = v i := fun i v => by
    simp [EuclideanSpace.inner_single_left]
  rw [divF]
  simp only [hb]
  simp only [EuclideanSpace.basisFun_apply]

/-- (linformula), (linpf) for every normalized dual pair and density -/
theorem linformula_clause (hm : 0 < m) (hU : IsPotential m L p U)
    (hlin : ∀ (φ : E d → ℝ) (hφ : IsTest φ), ∃ u : E d → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
        (∀ᵐ x ∂p.meas, u x - avg ε p (avg ε p u) x = divF (EuclideanSpace.basisFun (Fin d) ℝ) (fun x => Real.exp (-U x)) φ x) ∧
        (A (hφ.field p)).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (avg ε p u) x)
    {φ : E d → ℝ} {H : GradientFields p} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) (h3 : H.toLp =ᵐ[p.meas] gradient φ)
    {f g ρ : E d → ℝ} (hfg : IsDualPair ε p p f g) (hρ : ∀ x, 0 < ρ x) (hρc : ContDiff ℝ ∞ ρ)
    (hρp : p.meas = volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    ∃ u : E d → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
      (∀ᵐ x ∂p.meas, u x - rowAverage ε p g (rowAverage ε p g u) x =
        -(ρ x)⁻¹ * ∑ i, fderiv ℝ (fun y => ρ y * gradient φ y i) x (EuclideanSpace.single i 1)) ∧
      Differentiable ℝ (rowAverage ε p g u) ∧ (A H).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (rowAverage ε p g u) x := by
  have hφ : IsTest φ := ⟨h1, h2⟩
  have hH : H = hφ.field p := Subtype.ext (Lp.ext (h3.trans (hφ.coeFn_field p).symm))
  have hρU : ρ = fun x => Real.exp (-U x) :=
    density_unique hρ (fun x => Real.exp_pos _) hρc.continuous (Real.continuous_exp.comp hU.continuous.neg) hρp hU.meas_eq
  obtain ⟨u, u1, u2, u3, u4⟩ := hlin φ hφ
  have hr : ∀ v, rowAverage ε p g v = avg ε p v := fun v => rowAverage_eq_avg hfg v
  refine ⟨u, u1, u2, ?_, ?_, ?_⟩
  · filter_upwards [u3] with x hx
    rw [hr, hr, hx, divF_basisFun, hρU]
  · rw [hr]; exact (contDiff_avg (hU.isStronglyLogConcave.hasGaussianMoment hm) u1).differentiable (by simp)
  · rw [hr, hH]; exact u4

/-- the expansion of the characteristics, with representatives -/
theorem dynamics_clause (hm : 0 < m) (hU : IsPotential m L p U) (hL : IsLinearization ε p U A)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : Lp (E d) 2 P} (hGp : lawOf G = p) (H : GradientFields p) (T : ℝ)
    {κ : ℝ} (hκ : 0 < κ) : ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → ∀ X : ℝ → Lp (E d) 2 P, IsCharacteristicCurve (fun _ => ε) p X →
      X 0 =ᵐ[P] (fun w => G w + δ • H.toLp (G w)) → ∀ t, 0 ≤ t → t ≤ T →
        eLpNorm (fun w => X t w - G w - δ • (NormedSpace.exp (t • A) H).toLp (G w)) 2 P ≤ ENNReal.ofReal (κ * |δ|) := by
  obtain ⟨δ₀, h0, D⟩ := exists_characteristic_expansion (ε := ε) hm hU hL H T hκ
  refine ⟨δ₀, h0, fun δ hδ X hX hX0 t ht0 htT => ?_⟩
  have h1 : X 0 = G + δ • compL H.toLp G := by
    refine Lp.ext ?_
    filter_upwards [hX0, Lp.coeFn_add G (δ • compL H.toLp G), Lp.coeFn_smul δ (compL H.toLp G), coeFn_compL_law hGp (Lp.memLp H.toLp)] with w w1 w2 w3 w4
    rw [w1, w2, Pi.add_apply, w3, Pi.smul_apply, w4]
  have h2 := D δ hδ G hGp X hX h1 t ⟨ht0, htT⟩
  generalize NormedSpace.exp (t • A) H = J at h2 ⊢
  have h3 : (fun w => X t w - G w - δ • J.toLp (G w)) =ᵐ[P] (X t - G - δ • compL J.toLp G : Lp (E d) 2 P) := by
    filter_upwards [Lp.coeFn_sub (X t - G) (δ • compL J.toLp G), Lp.coeFn_sub (X t) G, Lp.coeFn_smul δ (compL J.toLp G),
      coeFn_compL_law hGp (Lp.memLp J.toLp)] with w w1 w2 w3 w4
    rw [w1, Pi.sub_apply, w2, Pi.sub_apply, w3, Pi.smul_apply, w4]
  rw [eLpNorm_congr_ae h3, ← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h2

theorem tendsto_clause (hs : ∀ H K, ⟪A H, K⟫ = ⟪H, A K⟫) (hA : ∀ H, ⟪A H, H⟫ ≤ 0) (hi : ∀ H, A H = 0 → H = 0) (H : GradientFields p) :
    Tendsto (fun t : ℝ => NormedSpace.exp (t • A) H) atTop (𝓝 0) := tendsto_exp_smul_apply hs hA hi H

theorem norm_clause [NeZero d] (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hc : IsCompactOperator A) (hA : ∀ H, ⟪A H, H⟫ ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A)‖ = 1 := norm_exp_smul_eq_one hA hc (not_finiteDimensional hm hp) ht

/-- the formula of the operator on test gradients, in both notations for `f_H` -/
theorem isLinearization_of (hU : IsPotential m L p U)
    (hlin : ∀ (φ : E d → ℝ) (hφ : IsTest φ), ∃ u : E d → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
        (∀ᵐ x ∂p.meas, u x - avg ε p (avg ε p u) x = divF (EuclideanSpace.basisFun (Fin d) ℝ) (fun x => Real.exp (-U x)) φ x) ∧
        (A (hφ.field p)).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (avg ε p u) x) : IsLinearization ε p U A := fun φ hφ => by
  obtain ⟨u, h1, h2, h3, h4⟩ := hlin φ hφ
  exact ⟨u, h1, h2, h3.mono fun x hx => by rw [hx, divF_eq_score _ hU.contDiff hφ.1], h4⟩

end SGF.Lin
