import FunctionSpaces.Rd.MixedSmoothness.MixedSequences

open MeasureTheory
open scoped ENNReal

namespace SparseGridCertificate

open ENNReal (dyadicWeight lqNorm)

/-- The unweighted sampling comparison grows at rate (a) below the
input frequency level, and gains one dyadic power above it. -/
noncomputable def samplingBandFactor (a : ℝ) (j k : ℕ) : ℝ≥0∞ :=
  dyadicWeight (-a) j * Rd.almostDiagCoeff (1 - a) j k * dyadicWeight a k

theorem samplingBandFactor_of_le {a : ℝ} {j k : ℕ} (h : k ≤ j) :
    samplingBandFactor a j k = dyadicWeight (-1) (j - k) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [samplingBandFactor, Rd.almostDiagCoeff, ite_eq_left (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, ENNReal.dyadicWeight_add_nat]
  calc
    _ = (dyadicWeight (-a) k * dyadicWeight a k) *
        (dyadicWeight (-a) l * dyadicWeight (-(1 - a)) l) := by ring
    _ = _ := by
      rw [ENNReal.dyadicWeight_neg_mul_self, one_mul, ← ENNReal.dyadicWeight_add]
      congr 1
      ring

theorem samplingBandFactor_of_lt {a : ℝ} {j k : ℕ} (h : j < k) :
    samplingBandFactor a j k = dyadicWeight a (k - j) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [samplingBandFactor, Rd.almostDiagCoeff, ite_eq_right (not_le_of_gt h),
    Nat.add_sub_cancel_left, mul_one, ENNReal.dyadicWeight_add_nat, ← mul_assoc,
    ENNReal.dyadicWeight_neg_mul_self, one_mul]

private theorem mixedWeight_add {d : ℕ} (s t : ℝ) (k : Fin d → ℕ) :
    Rd.mixedWeight (s + t) k = Rd.mixedWeight s k * Rd.mixedWeight t k := by
  simp only [Rd.mixedWeight, ENNReal.dyadicWeight_add, Finset.prod_mul_distrib]

/-- Comparison of weighted tensor sampling pieces by the existing mixed
Schur estimate, after removing the per-coordinate low-level growth. -/
theorem sampling_weighted_lqNorm_le {d : ℕ} {a r : ℝ} (ha : a ≤ r) {q C : ℝ≥0∞}
    (hq : 1 ≤ q) {u v : (Fin d → ℕ) → ℝ≥0∞}
    (h : ∀ j, u j ≤ C ^ d * ∑' k, (∏ i, samplingBandFactor a (j i) (k i)) * v k) :
    lqNorm q (fun j => Rd.mixedWeight r j * u j) ≤
      (C * ENNReal.almostDiagonalConst (r - a) (1 - a)) ^ d *
        lqNorm q (fun k => Rd.mixedWeight r k * v k) := by
  have hh (j : Fin d → ℕ) :
      Rd.mixedWeight a j * u j ≤ C ^ d * ∑' k,
        (∏ i, Rd.almostDiagCoeff (1 - a) (j i) (k i)) * (Rd.mixedWeight a k * v k) := by
    refine (mul_le_mul_right (h j) _).trans_eq ?_
    rw [← mul_assoc, mul_comm (Rd.mixedWeight a j), mul_assoc, ← ENNReal.tsum_mul_left]
    congr 1
    apply tsum_congr
    intro k
    simp only [samplingBandFactor, Finset.prod_mul_distrib]
    change Rd.mixedWeight a j * ((Rd.mixedWeight (-a) j *
      (∏ i, Rd.almostDiagCoeff (1 - a) (j i) (k i)) * Rd.mixedWeight a k) * v k) = _
    calc
      _ = (Rd.mixedWeight (-a) j * Rd.mixedWeight a j) *
          ((∏ i, Rd.almostDiagCoeff (1 - a) (j i) (k i)) * (Rd.mixedWeight a k * v k)) := by ring
      _ = _ := by rw [Rd.mixedWeight_neg_mul_self, one_mul]
  have hw (k : Fin d → ℕ) (b : ℝ≥0∞) :
      Rd.mixedWeight (r - a) k * (Rd.mixedWeight a k * b) = Rd.mixedWeight r k * b := by
    rw [← mul_assoc, ← mixedWeight_add, sub_add_cancel]
  have H := Rd.lqNorm_le_of_le_almostDiagonal_pi hq (sub_nonneg.mpr ha) hh
  simpa only [hw] using H

end SparseGridCertificate
