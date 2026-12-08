import SparseGridCertificate.HaarAnalysisProductPeetre
import SparseGridCertificate.HaarAnalysisPointwiseFactor

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

private abbrev PairTorus := CircleTorus × CircleTorus

/-- The actual two-coordinate Haar cell operator obeys a product-Peetre
bound for a band-limited finite Fourier expansion with integrable coefficient
functions. -/
theorem torusHaarCellValue_productPeetre
    (j k : Fin 2 → ℕ) (M : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (g : PairTorus → ℂ) (hg : HasProductBands k g)
    (c : ℤ → UnitAddCircle → ℂ)
    (hcoeff : ∀ u v, g (u, v) = circleBandPolynomial (k 0) (fun n => c n (v 0)) u)
    (t : PairTorus)
    (hc : ∀ l n, n ∈ frequencyBand (k 0) → IntegrableOn (c n)
      (torusDyadicCell l (dyadicCellIndex l (t.2 0))) volume) :
    ‖torusHaarCellValue (j 0) (fun u => torusHaarCellValue (j 1) (fun v => g (u, v)) t.2) t.1‖ₑ ≤
      torusHaarPeetreFactor M a (j 0) (k 0) * torusHaarPeetreFactor M a (j 1) (k 1) *
        productPeetre k a g t := by
  apply two_coordinate_operator_le_productPeetre k g hg t
    (torusHaarCellValue (j 0)) (torusHaarCellValue (j 1))
    (torusHaarPeetreFactor M a (j 0) (k 0)) (torusHaarPeetreFactor M a (j 1) (k 1))
  · intro b
    exact enorm_torusHaarCellValue_le_factor (j 0) (k 0) M ha ha₁ b t.1
  · intro b
    exact enorm_torusHaarCellValue_le_factor (j 1) (k 1) M ha ha₁ b t.2
  · obtain ⟨b, hb⟩ := torusHaarCellValue_preserves_circleBand (k 0) (j 1) c t.2 hc
    refine ⟨b, ?_⟩
    rw [← hb]
    funext u
    congr 1
    funext v
    exact hcoeff u v

end
end SparseGridCertificate
