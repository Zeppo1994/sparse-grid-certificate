import SparseGridCertificate.HaarAnalysisPointwiseCell
import SparseGridCertificate.PeriodicPeetreDifference

open MeasureTheory
open scoped ENNReal unitInterval
namespace SparseGridCertificate
noncomputable section

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private def linePoint (u : ℝ) : Line := WithLp.toLp 2 fun _ => u
private theorem norm_linePoint (u : ℝ) : ‖linePoint u‖ = |u| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [linePoint, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- The pointwise zero-level Haar cell Peetre bound. -/
theorem enorm_intervalHaarCellValue_zero_le_peetre
    (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (g : Line → ℂ) (x : I) :
    ‖intervalHaarCellValue 0 (fun y : I => g (linePoint y)) x‖ₑ ≤
      ((2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ k) ^ a *
        periodicPeetre k a g (linePoint x) := by
  change ‖intervalCellValue 0 (fun y : I => g (linePoint y)) x‖ₑ ≤ _
  apply enorm_intervalCellValue_le 0 _ x
    (((2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ k) ^ a *
      periodicPeetre k a g (linePoint x))
  intro y hxy
  let j : ℕ := 0
  have hjk : j ≤ k := Nat.zero_le _
  let t := linePoint (x : ℝ)
  let l := linePoint (y : ℝ)
  have hd : ‖t - l‖ₑ ≤ ((2 : ℝ≥0∞) ^ j)⁻¹ := by
    have hl : |(x : ℝ) - (y : ℝ)| ≤ ((2 : ℝ) ^ j)⁻¹ := by
      simpa only [Subtype.dist_eq, Real.dist_eq, Nat.cast_pow, Nat.cast_ofNat, one_div] using hxy
    have hh := ENNReal.ofReal_le_ofReal hl
    have he : t - l = linePoint ((x : ℝ) - (y : ℝ)) := by ext i; simp [t, l, linePoint]
    rw [he, ← ofReal_norm, norm_linePoint]
    simpa only [ENNReal.ofReal_inv_of_pos (by positivity : 0 < (2 : ℝ) ^ j),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] using hh
  have hscale : (2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ j)⁻¹ = 2 ^ (k - j) := by
    have he : (2 : ℝ≥0∞) ^ k = 2 ^ (k - j) * 2 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjk]
    rw [he, mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mul_one]
  have hw : (1 + (2 : ℝ≥0∞) ^ k * ‖t - l‖ₑ) ≤ 2 * 2 ^ (k - j) := by
    have hu : (1 : ℝ≥0∞) ≤ 2 ^ (k - j) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ 1 + (2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ j)⁻¹ :=
        add_le_add_right (mul_le_mul_right hd _) _
      _ = 1 + (2 : ℝ≥0∞) ^ (k - j) := by rw [hscale]
      _ ≤ _ := by rw [two_mul]; exact add_le_add_left hu _
  let b := ((2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ (k - j)) ^ a
  let P := periodicPeetre k a g t
  have hy : ‖g l‖ₑ ≤ b * P := by
    have H := eNorm_le_periodicPeetre_mul k a ha g t l
    have Hpow := ENNReal.rpow_le_rpow hw ha
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha] at Hpow
    calc
      _ ≤ P * ((1 + (2 : ℝ≥0∞) ^ k * ‖t - l‖ₑ) ^ a) := H
      _ ≤ P * b := by simpa [b] using mul_le_mul_right Hpow P
      _ = b * P := mul_comm _ _
  simpa only [j, Nat.sub_zero, l, t, b, P] using hy

end
end SparseGridCertificate
