import SparseGridCertificate.TensorSamplingRate
import SparseGridCertificate.HaarAnalysisTensorOverlapFinset

open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

/-- The locally translated Faure reconstruction achieves the claimed
Haar error in every dimension and all admissible Haar exponents. -/
theorem tensorFaureHaarRecovery {d a : ℕ} (hd : 2 ≤ d + 1) (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a)
    {p r : ℝ} (hp : 1 < p) (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ HaarRecoveryBoundAt p r B (faureCorrectedSparseInterpolant a ha.ne' hda) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨(ofReal_one_lt hp).le⟩
  obtain ⟨C, hC, hbound⟩ := exists_torusTensorHaarFamily_finset_overlap_constant (d := d)
    (ofReal_one_lt hp) ENNReal.ofReal_ne_top
  exact tensorFaureHaarRecovery_of_overlap hd ha hda hp hr hr₁ hC hbound

/-- The dimension-uniform statement of the optimal sampling order in the
range of the Haar reconstruction. -/
theorem tensorHaarOptimalSamplingRate {d : ℕ} (hd : 2 ≤ d + 1) {p r : ℝ} (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) (hr₁ : r < 1) : TensorOptimalSamplingRate d p r := by
  have ha : 0 < d + 1 := Nat.succ_pos _
  have hda : d + 1 ≤ 2 ^ (d + 1) := (Nat.lt_two_pow_self (n := d + 1)).le
  have hr₀ : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ((le_max_right _ _).trans hr.le)
  obtain ⟨B, hB, hrec⟩ := tensorFaureHaarRecovery hd ha hda hp hr hr₁
  exact tensorFaureOptimalSamplingRate_of_haar hd ha hda hp.le hr₀ hB hrec

end SparseGridCertificate
