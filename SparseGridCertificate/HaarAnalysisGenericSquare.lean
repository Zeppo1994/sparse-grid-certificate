import SparseGridCertificate.HaarAnalysisVector

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace SparseGridCertificate
noncomputable section

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : InnerProductSpace ℝ ℂ := InnerProductSpace.rclikeToReal ℂ ℂ

/-- A uniform signed Lp estimate for a finite operator family implies its
scalar square-function estimate, on any sigma-finite measure space. -/
theorem eLpNorm_square_le_of_signed {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (n : ℕ) (B : Fin n → Lp ℂ p μ →L[ℂ] Lp ℂ p μ) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ (ω : Fin n → ℝ), (∀ j, |ω j| = 1) → ∀ f : Lp ℂ p μ,
      ‖randomLpFamily n (fun j => B j f) ω‖ ≤ C * ‖f‖)
    (f : Lp ℂ p μ) :
    eLpNorm (fun x => Real.sqrt (∑ j : Fin n, ‖B j f x‖ ^ 2)) p μ ≤
      (3 * ENNReal.ofReal C) * ‖f‖ₑ := by
  let ν := signCubeMeasure n
  let U (j : Fin n) := B j f
  let F : α → (Fin n → ℝ) → ℝ := fun x ω => ‖∑ j : Fin n, (ω j : ℂ) * U j x‖
  have hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) := by
    change AEStronglyMeasurable (fun z : α × (Fin n → ℝ) =>
      ‖∑ j, (z.2 j : ℂ) * U j z.1‖) (μ.prod (signCubeMeasure n))
    exact (randomLpFamily_joint_aestronglyMeasurable n U).norm
  have hm : AEStronglyMeasurable (fun x => Real.sqrt (∑ j : Fin n, ‖U j x‖ ^ 2)) μ := by
    apply Measurable.aestronglyMeasurable
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ fun j _ => (Lp.stronglyMeasurable (U j)).measurable.norm.pow_const 2
  have hpoint (x : α) : Real.sqrt (∑ j : Fin n, ‖U j x‖ ^ 2) ≤ 3 * ∫ ω, F x ω ∂ν := by
    have H := signCube_sqrt_energy_le_three_integral n (fun j => U j x)
    simpa [F, ν, RCLike.real_smul_eq_coe_mul] using H
  have hmono : eLpNorm (fun x => Real.sqrt (∑ j : Fin n, ‖U j x‖ ^ 2)) p μ ≤
      eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂ν) p μ := by
    apply eLpNorm_mono hm
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _))]
    exact hpoint x
  have hconst : eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂ν) p μ =
      3 * eLpNorm (fun x => ∫ ω, F x ω ∂ν) p μ := by
    simpa [Pi.smul_def, smul_eq_mul, ← ofReal_norm] using
      eLpNorm_const_smul (3 : ℝ) (fun x => ∫ ω, F x ω ∂ν) p μ
  have hs : ∀ᵐ ω ∂ν, eLpNorm (fun x => F x ω) p μ ≤ ENNReal.ofReal (C * ‖f‖) := by
    filter_upwards [signCube_ae_signs n] with ω hω
    have hcoe := randomLpFamily_coe_ae n U ω
    have hmeas : AEStronglyMeasurable (fun x => ∑ j : Fin n, (ω j : ℂ) * U j x) μ :=
      (Lp.aestronglyMeasurable (randomLpFamily n U ω)).congr hcoe
    rw [show (fun x => F x ω) = (fun x => ‖∑ j : Fin n, (ω j : ℂ) * U j x‖) from rfl,
      eLpNorm_norm _ hmeas]
    have he := eLpNorm_randomLpFamily n U ω
    apply he.le.trans
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB ω hω f)
  calc
    _ ≤ eLpNorm (fun x => (3 : ℝ) * ∫ ω, F x ω ∂ν) p μ := hmono
    _ = 3 * eLpNorm (fun x => ∫ ω, F x ω ∂ν) p μ := hconst
    _ ≤ 3 * ∫⁻ ω, eLpNorm (fun x => F x ω) p μ ∂ν := by
      gcongr
      exact TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF Fact.out hp
    _ ≤ 3 * ENNReal.ofReal (C * ‖f‖) := by
      gcongr
      have H := lintegral_mono_ae hs
      simpa only [lintegral_const, measure_univ, mul_one] using H
    _ = _ := by rw [ENNReal.ofReal_mul hC, ofReal_norm]; ring

end
end SparseGridCertificate
