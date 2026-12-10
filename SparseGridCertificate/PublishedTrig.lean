import SparseGridCertificate.TrigRecovery
import SparseGridCertificate.TensorCorrectionSampling
import SparseGridCertificate.BlendedRecoveryAssembly

open scoped BigOperators
namespace SparseGridCertificate

/-- The normalized asymmetric Dirichlet kernel in equation (65). -/
noncomputable def publishedTrigKernel (j : ℕ) (x : UnitAddCircle) : ℂ :=
  (2 ^ j : ℂ)⁻¹ * ∑ n ∈ trigModes j, AddCircle.fourier n x

private theorem published_fourier_sub (n : ℤ) (x y : UnitAddCircle) :
    AddCircle.fourier n (x - y) =
      AddCircle.fourier n x * starRingEnd ℂ (AddCircle.fourier n y) := by
  have hadd (a b : UnitAddCircle) : AddCircle.fourier n (a + b) =
      AddCircle.fourier n a * AddCircle.fourier n b := by
    simp [AddCircle.fourier_apply, AddCircle.toCircle_add, Circle.coe_mul]
  have hneg : AddCircle.fourier n (-y) = AddCircle.fourier (-n) y := by
    simp [AddCircle.fourier_apply, smul_neg, neg_smul]
  rw [sub_eq_add_neg, hadd, hneg, AddCircle.fourier_neg]

/-- The existing DFT interpolation is the published kernel formula. -/
theorem trigInterpolant_eq_publishedKernel (j : ℕ) (f : UnitAddCircle → ℂ)
    (x : UnitAddCircle) :
    trigInterpolant j f x = ∑ k : Fin (2 ^ j), f (trigNode j k) *
      publishedTrigKernel j (x - trigNode j k) := by
  classical
  simp only [trigInterpolant, trigSampleCoeff, publishedTrigKernel, published_fourier_sub,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- The published blended rule has no sparse interpolant term on its residual. -/
theorem tensorCorrectedBlend_eq_published {d : ℕ} (Q : TensorCellQuadrature d)
    (N : ℕ) (f : UnitAddTorus (Fin (d + 1)) → ℂ) :
    tensorCorrectedBlend Q N f = trigSparseGrid N f + fun x =>
      ∑ b ∈ whitneyBlocks (d + 1) N, haarBoxOfTable N b
        (Q N b (samplingBoxFilter N b (f - trigSparseGrid N f))) x := by
  rw [tensorCorrectedBlend, tensorCorrectedSparse,
    tensorSparseInterpolant_trigResidual]
  simp

end SparseGridCertificate
