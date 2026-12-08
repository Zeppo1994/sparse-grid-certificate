import SparseGridCertificate.HaarAnalysisMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SparseGridCertificate
noncomputable section

set_option maxHeartbeats 1000000

/-- Upper Khintchine estimate for a finite independent sign sum, at every
exponent dominated by a positive even integer. -/
theorem signCube_eLpNorm_le_sqrt_energy (n m : ℕ) (hm : 0 < m) {p : ℝ≥0∞}
    (hp : p ≤ (2 * m : ℕ)) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) :
    eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) p (signCubeMeasure n) ≤
      (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ)) *
        ENNReal.ofReal (Real.sqrt (∑ i, ‖z i‖ ^ 2)) := by
  let r : ℝ := (2 * m : ℕ)
  let A := eLpNorm (fun ω : Fin n → ℝ => ∑ i, ω i • z i) (2 * m : ℕ) (signCubeMeasure n)
  let S : ℝ := ∑ i, ‖z i‖ ^ 2
  have hr : 0 < r := by dsimp [r]; exact_mod_cast (show 0 < 2 * m by omega)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmoment : A ^ r ≤ ENNReal.ofReal ((m : ℝ) ^ m * S ^ m) := by
    have h := (signCube_sum_memLp n z (2 * m : ℕ)).eLpNorm_rpow_toReal_eq_enorm_integral
      (𝕜 := ℝ) (by exact_mod_cast (show (2 * m : ℕ) ≠ 0 by omega)) (ENNReal.natCast_ne_top _)
    have he : (∫ ω, ‖∑ i, ω i • z i‖ ^ r ∂signCubeMeasure n) ≤ (m : ℝ) ^ m * S ^ m := by
      simpa only [r, Real.rpow_natCast, S] using signCube_even_moment n m z
    rw [show A ^ r = ‖∫ ω, (‖∑ i, ω i • z i‖ ^ r : ℝ) ∂signCubeMeasure n‖ₑ by
      simpa only [A, r, ENNReal.toReal_natCast, RCLike.ofReal_real_eq_id, id_eq] using h]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal he
  have hroot := ENNReal.rpow_le_rpow hmoment (le_of_lt (one_div_pos.mpr hr))
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one] at hroot
  have htarget : (ENNReal.ofReal ((m : ℝ) ^ m * S ^ m)) ^ (1 / r) =
      (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / r) * ENNReal.ofReal (Real.sqrt S) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    rw [ENNReal.ofReal_pow hS, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have hpow : (m : ℝ) * (1 / r) = 2⁻¹ := by
      dsimp [r]
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      push_cast
      field_simp
    rw [hpow, ENNReal.ofReal_rpow_of_nonneg hS (by norm_num)]
    simp [Real.sqrt_eq_rpow, one_div]
  calc
    _ ≤ A := eLpNorm_le_eLpNorm_of_exponent_le hp
    _ ≤ _ := by simpa [r, S] using hroot.trans_eq htarget

end
end SparseGridCertificate
