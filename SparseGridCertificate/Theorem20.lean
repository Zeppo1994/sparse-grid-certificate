import SparseGridCertificate.TrigBanachRecovery
import SparseGridCertificate.TrigGeneralFinite
import SparseGridCertificate.TrigTensorDifferencePolynomial

open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- Proposition 21, for the manuscript's sharp rectangular Fourier norm
and actual sparse-grid interpolant, in every positive dimension. -/
theorem tensorTrigResidual {d : ℕ} {p r s : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r)
    (hs : 0 < s) (hsr : s < r) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ TrigResidualBoundAt (d := d + 1) p r s B trigSparseGrid := by
  obtain ⟨C, hC, hA⟩ := trigGeneralTensorDifference_fourierLevelPolynomial_analysis (d := d) p r hp hr
  apply exists_trigBanachResidual_of_polynomial_analysis hp hr hs hsr.le hC hA
  · exact fourierLevelPolynomial_sparseGrid_residual
  · intro v f
    obtain ⟨S, c, hS, he⟩ := trigTensorDifference_torusFinitePolynomial v f
    exact ⟨S, c, he, hS⟩

end SparseGridCertificate
