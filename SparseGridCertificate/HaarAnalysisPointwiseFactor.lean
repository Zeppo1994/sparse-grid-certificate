import SparseGridCertificate.HaarAnalysisPointwiseTorus

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section

private abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- The explicit one-coordinate Haar/Fourier interaction coefficient. -/
def torusHaarPeetreFactor (M : ℕ) (a : ℝ) : ℕ → ℕ → ℝ≥0∞
  | 0, k => ((2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ k) ^ a
  | j + 1, k => if k ≤ j then
      2 * ((2 : ℝ≥0∞) ^ (M + 1) *
        Rd.schwartzDecayConst (Rd.bandKernelS (V := Line)) 1 (M + 1) *
        Rd.peetreIntegral Line M * ((2 : ℝ≥0∞) ^ (j - k))⁻¹)
    else 4 * ((2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ (k - j)) ^ a

/-- Uniform pointwise Peetre control of every torus Haar cell level. -/
theorem enorm_torusHaarCellValue_le_factor (j k M : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (c : ℤ → ℂ) (t : CircleTorus) :
    ‖torusHaarCellValue j (circleBandPolynomial k c) t‖ₑ ≤
      torusHaarPeetreFactor M a j k *
        periodicPeetre k a (circleBandPolynomial k c ∘ Torus.quotientProj) (torusCoordinateLift t) := by
  cases j with
  | zero =>
    simpa [torusHaarPeetreFactor] using
      (enorm_torusHaarCellValue_zero_le_peetre k ha _ (continuous_circleBandPolynomial k c) t)
  | succ j =>
    by_cases h : k ≤ j
    · have h' := enorm_torusHaarCellValue_fourier_fine j k M h ha ha₁ c t
      simp only [torusHaarPeetreFactor, if_pos h]
      convert h' using 1 <;> ring
    · have h' := enorm_torusHaarCellValue_le_peetre_coarse j k (by omega) ha _
        (continuous_circleBandPolynomial k c) t
      simp only [torusHaarPeetreFactor, if_neg h]
      convert h' using 1 <;> ring

end
end SparseGridCertificate
