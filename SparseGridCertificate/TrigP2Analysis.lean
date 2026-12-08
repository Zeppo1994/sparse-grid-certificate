import SparseGridCertificate.TrigAlias
import ApproximationSpaces.Sequences.Hardy

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- The half-order input weight absorbs the growth of dyadic aliasing. -/
theorem trig_halfWeight_balance (j k : ℕ) :
    ENNReal.dyadicWeight (1 / 2) j * (2 : ℝ≥0∞) ^ (((k : ℝ) - j) / 2) =
      ENNReal.dyadicWeight (1 / 2) k := by
  unfold ENNReal.dyadicWeight
  rw [← ENNReal.rpow_add _ _ (by norm_num) ENNReal.ofNat_ne_top]
  congr 1
  ring

/-- The one-level overlap indicator is controlled by an almost-diagonal
coefficient with an arbitrary positive integer decay parameter. -/
theorem trig_one_le_scaledCoeff (L j k : ℕ) (hjk : j ≤ k + 1) :
    1 ≤ (2 : ℝ≥0∞) ^ L *
      (if k ≤ j then ENNReal.dyadicWeight (-(L : ℝ)) (j - k) else 1) := by
  by_cases hkj : k ≤ j
  · simp only [hkj, ite_true]
    apply ENNReal.one_le_two_pow_mul_dyadicWeight_neg L
    omega
  · simp only [hkj, ite_false, mul_one]
    exact one_le_pow₀ (by norm_num)

/-- The half-order weighted sampling of one band is bounded by the
correspondingly weighted input band on the overlap region. -/
theorem trig_halfWeight_band_bound (j k : ℕ) (c : ℤ → ℂ) (hjk : j ≤ k + 1) :
    ENNReal.dyadicWeight (1 / 2) j *
      ‖trigDifferencePolynomialLp j (∑ m ∈ frequencyBand k,
        c m • (AddCircle.fourier m : UnitAddCircle → ℂ))‖ₑ ≤
      4 * (ENNReal.dyadicWeight (1 / 2) k * ‖trigPolynomialLp (frequencyBand k) c‖ₑ) := by
  have h := trigDifference_frequencyBand_enorm_geometric j k c hjk
  calc
    _ ≤ ENNReal.dyadicWeight (1 / 2) j *
        (4 * (2 : ℝ≥0∞) ^ (((k : ℝ) - j) / 2) * ‖trigPolynomialLp (frequencyBand k) c‖ₑ) := by
      gcongr
    _ = 4 * (ENNReal.dyadicWeight (1 / 2) j * (2 : ℝ≥0∞) ^ (((k : ℝ) - j) / 2)) *
        ‖trigPolynomialLp (frequencyBand k) c‖ₑ := by ring
    _ = _ := by rw [trig_halfWeight_balance]; ring

/-- The weighted hierarchy output of a finite band decomposition is bounded
termwise by an almost-diagonal convolution of the input band energies. -/
theorem trig_halfWeight_finite_analysis_pointwise (L : ℕ) (K : Finset ℕ)
    (c : ℕ → ℤ → ℂ) (j : ℕ) :
    ENNReal.dyadicWeight (1 / 2) j *
      ‖trigDifferencePolynomialLp j (∑ k ∈ K, ∑ m ∈ frequencyBand k,
        c k m • (AddCircle.fourier m : UnitAddCircle → ℂ))‖ₑ ≤
      (4 * (2 : ℝ≥0∞) ^ L) * ∑' k,
        (if k ≤ j then ENNReal.dyadicWeight (-(L : ℝ)) (j - k) else 1) *
          ((↑K : Set ℕ).indicator (fun k => ENNReal.dyadicWeight (1 / 2) k *
            ‖trigPolynomialLp (frequencyBand k) (c k)‖ₑ) k) := by
  classical
  rw [trigDifferencePolynomialLp_sum]
  calc
    _ ≤ ENNReal.dyadicWeight (1 / 2) j * ∑ k ∈ K,
        ‖trigDifferencePolynomialLp j (∑ m ∈ frequencyBand k,
          c k m • (AddCircle.fourier m : UnitAddCircle → ℂ))‖ₑ := by
      gcongr
      exact eNorm_sum_le _ _
    _ = ∑ k ∈ K, ENNReal.dyadicWeight (1 / 2) j *
        ‖trigDifferencePolynomialLp j (∑ m ∈ frequencyBand k,
          c k m • (AddCircle.fourier m : UnitAddCircle → ℂ))‖ₑ := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ K, (4 * (2 : ℝ≥0∞) ^ L) *
        ((if k ≤ j then ENNReal.dyadicWeight (-(L : ℝ)) (j - k) else 1) *
          ((↑K : Set ℕ).indicator (fun k => ENNReal.dyadicWeight (1 / 2) k *
            ‖trigPolynomialLp (frequencyBand k) (c k)‖ₑ) k)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Set.indicator_of_mem hk]
      by_cases hjk : j ≤ k + 1
      · have hb := trig_halfWeight_band_bound j k (c k) hjk
        have hc := trig_one_le_scaledCoeff L j k hjk
        calc
          _ ≤ 4 * (ENNReal.dyadicWeight (1 / 2) k *
              ‖trigPolynomialLp (frequencyBand k) (c k)‖ₑ) := hb
          _ = 4 * (1 * (ENNReal.dyadicWeight (1 / 2) k *
              ‖trigPolynomialLp (frequencyBand k) (c k)‖ₑ)) := by simp
          _ ≤ 4 * (((2 : ℝ≥0∞) ^ L *
              (if k ≤ j then ENNReal.dyadicWeight (-(L : ℝ)) (j - k) else 1)) *
                (ENNReal.dyadicWeight (1 / 2) k * ‖trigPolynomialLp (frequencyBand k) (c k)‖ₑ)) := by
            gcongr
          _ = _ := by ring
      · have hzero := trigDifferencePolynomialLp_frequencyBand_eq_zero j k (c k) (by omega)
        simp [hzero]
    _ = (4 * (2 : ℝ≥0∞) ^ L) * ∑ k ∈ K,
        (if k ≤ j then ENNReal.dyadicWeight (-(L : ℝ)) (j - k) else 1) *
          ((↑K : Set ℕ).indicator (fun k => ENNReal.dyadicWeight (1 / 2) k *
            ‖trigPolynomialLp (frequencyBand k) (c k)‖ₑ) k) := by rw [Finset.mul_sum]
    _ ≤ _ := by gcongr; exact sum_le_tsum K

/-- One-dimensional `p=2` sampling analysis for finite sharp-band
polynomials. The integer `L` is chosen strictly larger than `r - 1/2` so the
constant is finite. -/
theorem trig_P2_finite_analysis (r : ℝ) (L : ℕ) (K : Finset ℕ)
    (c : ℕ → ℤ → ℂ) :
    ENNReal.lqNorm 2 (fun j => ENNReal.dyadicWeight r j *
      ‖trigDifferencePolynomialLp j (∑ k ∈ K, ∑ m ∈ frequencyBand k,
        c k m • (AddCircle.fourier m : UnitAddCircle → ℂ))‖ₑ) ≤
      ((4 * (2 : ℝ≥0∞) ^ L) * ENNReal.almostDiagonalConst (r - 1 / 2) L) *
        ENNReal.lqNorm 2 (fun k => (↑K : Set ℕ).indicator
          (fun k => ENNReal.dyadicWeight r k * ‖trigPolynomialLp (frequencyBand k) (c k)‖ₑ) k) := by
  let a : ℕ → ℝ≥0∞ := (↑K : Set ℕ).indicator (fun k =>
    ENNReal.dyadicWeight (1 / 2) k * ‖trigPolynomialLp (frequencyBand k) (c k)‖ₑ)
  let C : ℝ≥0∞ := 4 * (2 : ℝ≥0∞) ^ L
  have hw (n : ℕ) : ENNReal.dyadicWeight r n =
      ENNReal.dyadicWeight (r - 1 / 2) n * ENNReal.dyadicWeight (1 / 2) n := by
    rw [← ENNReal.dyadicWeight_add]
    congr 1
    ring
  have ha : (fun k => ENNReal.dyadicWeight (r - 1 / 2) k * a k) =
      (fun k => (↑K : Set ℕ).indicator
        (fun k => ENNReal.dyadicWeight r k * ‖trigPolynomialLp (frequencyBand k) (c k)‖ₑ) k) := by
    funext k
    by_cases hk : k ∈ K
    · simp [a, hk, hw, mul_assoc]
    · simp [a, hk]
  calc
    _ ≤ ENNReal.lqNorm 2 (fun j => C * (ENNReal.dyadicWeight (r - 1 / 2) j *
        ∑' k, (if k ≤ j then ENNReal.dyadicWeight (-(L : ℝ)) (j - k) else 1) * a k)) := by
      apply ENNReal.lqNorm_mono
      intro j
      rw [hw j, mul_assoc]
      calc
        _ ≤ ENNReal.dyadicWeight (r - 1 / 2) j *
            (C * ∑' k, (if k ≤ j then ENNReal.dyadicWeight (-(L : ℝ)) (j - k) else 1) * a k) := by
          apply mul_le_mul_right
          simpa [a, C] using trig_halfWeight_finite_analysis_pointwise L K c j
        _ = _ := by ring
    _ = C * ENNReal.lqNorm 2 (fun j => ENNReal.dyadicWeight (r - 1 / 2) j *
        ∑' k, (if k ≤ j then ENNReal.dyadicWeight (-(L : ℝ)) (j - k) else 1) * a k) :=
      ENNReal.lqNorm_const_mul _ _
    _ ≤ C * (ENNReal.almostDiagonalConst (r - 1 / 2) L *
        ENNReal.lqNorm 2 (fun k => ENNReal.dyadicWeight (r - 1 / 2) k * a k)) := by
      gcongr
      exact ENNReal.lqNorm_almostDiagonal_le (by norm_num) (r - 1 / 2) L a
    _ = _ := by rw [ha]; dsimp [C]; ring

/-- The finite-analysis constant is finite in the manuscript's Hilbert
smoothness range. -/
theorem trig_P2_analysis_const_ne_top (r : ℝ) (L : ℕ)
    (hr : 1 / 2 < r) (hL : r - 1 / 2 < L) :
    ((4 * (2 : ℝ≥0∞) ^ L) * ENNReal.almostDiagonalConst (r - 1 / 2) L) ≠ ∞ := by
  apply ENNReal.mul_ne_top
  · exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  · exact ENNReal.almostDiagonalConst_ne_top (by linarith) hL

end SparseGridCertificate
