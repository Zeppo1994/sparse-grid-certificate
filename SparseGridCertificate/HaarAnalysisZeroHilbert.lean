import SparseGridCertificate.HaarAnalysisTensorPropositionFive
import SparseGridCertificate.FourierParseval

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- The zero-smoothness endpoint of the Haar/Fourier square estimate in
all dimensions at p = 2, using Parseval. -/
theorem torusTensorHaarSquare_zero_two_le {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ =>
      ‖torusTensorHaarProjection (by norm_num) (List.finRange (d + 1)) j f x‖ₑ)) 2 volume ≤
      (torusAxisVectorSquareConstant 2 1) ^ (d + 1) * mixedSobolevNorm 2 0 f := by
  have h := eLpNorm_torusTensorHaarSquare_tsum_le (p := 2) (by norm_num) (by norm_num)
    1 (by norm_num) (by norm_num) f
  have he (x : UnitAddTorus (Fin (d + 1))) : ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ =>
      ‖torusTensorHaarProjection (by norm_num) (List.finRange (d + 1)) j f x‖ₑ) =
      (∑' j : Fin (d + 1) → ℕ, ‖torusTensorHaarProjection (by norm_num)
        (List.finRange (d + 1)) j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    rw [ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
    simp [one_div]
  rw [← funext he, Lp.eNorm_def, ← mixedSobolevNorm_two_zero f] at h
  exact h

end
end SparseGridCertificate
