import SparseGridCertificate.TrigSynthesis
import SparseGridCertificate.RecoveryBounds
import SparseGridCertificate.SamplingTensor

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- Outside a sparse hyperbolic cross, the inverse mixed dyadic weight
is bounded by the recovery decay. -/
theorem one_le_recoveryDecay_mul_mixedWeight {d N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (j : Fin d → ℕ) (hj : N ≤ ∑ i, j i) :
    1 ≤ recoveryDecay r N * Rd.mixedWeight r j := by
  rw [recoveryDecay, trig_mixedWeight_eq_ofReal, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_zero (2 : ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hj' : (N : ℝ) ≤ (∑ i, j i : ℕ) := by exact_mod_cast hj
  nlinarith

end
end SparseGridCertificate
