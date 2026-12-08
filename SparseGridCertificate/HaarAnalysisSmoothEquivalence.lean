import SparseGridCertificate.HaarAnalysisSmoothConverse
import SparseGridCertificate.TrigSmoothComparison

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar
namespace SparseGridCertificate

/-- The manuscript's sharp mixed norm is equivalent to the classical
periodic tensor smooth Littlewood–Paley square function. -/
theorem exists_mixedSobolevNorm_smoothSquare_equivalence {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C D : ℝ≥0∞, C ≠ ∞ ∧ D ≠ ∞ ∧ ∀ (f : Lp ℂ (ENNReal.ofReal p)
      (volume : Measure (UnitAddTorus (Fin (d + 1))))),
      mixedSobolevNorm p r f ≤ C *
        eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
          ‖torusMixedSmoothBlock ENNReal.ofReal_ne_top j f x‖ₑ)) (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
          ‖torusMixedSmoothBlock ENNReal.ofReal_ne_top j f x‖ₑ)) (ENNReal.ofReal p) volume ≤
        D * mixedSobolevNorm p r f := by
  obtain ⟨C, hC, hsharp⟩ := exists_mixedSobolevNorm_le_torusMixedSmoothSquare (d := d) hp r
  obtain ⟨B, hB, hsmooth⟩ := exists_torusMixedSmoothSquare_le_mixedSobolevNorm hp
  exact ⟨C, (B * 2) ^ (d + 1), hC,
    ENNReal.pow_ne_top (ENNReal.mul_ne_top hB (by norm_num)), fun f => ⟨hsharp f, hsmooth r hr f⟩⟩

end SparseGridCertificate
