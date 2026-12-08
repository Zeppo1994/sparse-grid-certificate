import SparseGridCertificate.SamplingWeights

open MeasureTheory
open scoped ENNReal

namespace SparseGridCertificate
noncomputable section

/-- The Haar/Fourier level interaction gains one dyadic power when the
Haar level is finer than the Fourier level. -/
def haarBandFactor (j k : ℕ) : ℝ≥0∞ :=
  if k ≤ j then ENNReal.dyadicWeight (-1) (j - k) else 1

/-- The existing almost-diagonal kernel is precisely the Haar interaction
kernel at zero Peetre growth. -/
theorem haarBandFactor_eq_samplingBandFactor (j k : ℕ) :
    haarBandFactor j k = samplingBandFactor 0 j k := by
  by_cases h : k ≤ j
  · simp [haarBandFactor, h, samplingBandFactor_of_le h]
  · have hjk : j < k := Nat.lt_of_not_ge h
    simp [haarBandFactor, h, samplingBandFactor_of_lt hjk]

/-- The weighted sequence step in the positive-smoothness Haar estimate:
any pointwise Haar/Fourier block interaction with the standard one-power
gain obeys the required almost-diagonal `ℓ²` bound. -/
theorem haar_weighted_lqNorm_le {r : ℝ} (hr : 0 ≤ r) {C : ℝ≥0∞}
    {u v : (Fin 2 → ℕ) → ℝ≥0∞}
    (h : ∀ j, u j ≤ C ^ 2 * ∑' k,
      (∏ i, haarBandFactor (j i) (k i)) * v k) :
    ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j * u j) ≤
      (C * ENNReal.almostDiagonalConst r 1) ^ 2 *
        ENNReal.lqNorm 2 (fun k => Rd.mixedWeight r k * v k) := by
  have h' : ∀ j, u j ≤ C ^ 2 * ∑' k,
      (∏ i, samplingBandFactor 0 (j i) (k i)) * v k := by
    simpa only [haarBandFactor_eq_samplingBandFactor] using h
  have H := sampling_weighted_lqNorm_le (d := 2) (a := 0) (r := r) hr
    (q := 2) (C := C) (by norm_num) h'
  simpa only [sub_zero] using H

end
end SparseGridCertificate
