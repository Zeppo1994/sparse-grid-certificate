import SparseGridCertificate.TensorResidualPartition
import SparseGridCertificate.NearPairWeights
import SparseGridCertificate.SamplingFourierAnalysis

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

/-- The near coefficients are weighted by the squared decay in the excess
sampling depth. -/
noncomputable def tensorNearWeight {d : ℕ} (r : ℝ) (N : ℕ) (v : Fin d → ℕ) : ℝ :=
  (2 : ℝ) ^ (-2 * r * ((∑ i, v i) - N : ℕ))

theorem tensorNearWeight_pos {d : ℕ} (r : ℝ) (N : ℕ) (v : Fin d → ℕ) : 0 < tensorNearWeight r N v := by
  unfold tensorNearWeight
  positivity

theorem tensorNearWeight_overlap {d N : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    (s : Finset (Fin d → ℕ)) (u : Fin d → ℕ) :
    ∑ v ∈ s.filter (fun v => u ∈ tensorNearHaarLevels N v), tensorNearWeight r N v ≤
      ((1 - (2 : ℝ) ^ (-(r / ((d : ℝ) * (d + 1)))))⁻¹) ^ d := by
  apply nearPair_weight_sum_le hd hr u _
  · intro v hv
    exact mem_tensorHaarLevelsBelow.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).1
  · intro v hv
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2

private theorem tensorNearWeight_inv {d : ℕ} (r : ℝ) (N : ℕ) (v : Fin d → ℕ)
    (hN : N ≤ ∑ i, v i) :
    (tensorNearWeight r N v)⁻¹ =
      ((2 : ℝ) ^ (-r * N) * (2 : ℝ) ^ (r * (∑ i, v i : ℕ))) ^ 2 := by
  unfold tensorNearWeight
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  rw [Nat.cast_sub hN]
  ring

/-- Taking the real square root of the squared real values of a finite
subfamily is bounded by the full `ℓ²` norm. -/
theorem ofReal_sqrt_sum_toReal_sq_le_lqNorm {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (s : Finset I) (B : I → ℝ≥0∞) (hf : ∀ i ∈ s, B i ≠ ∞) :
    ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (B i).toReal ^ 2)) ≤ ENNReal.lqNorm 2 B := by
  let S := ∑ i ∈ s, (B i).toReal ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ENNReal.ofReal (Real.sqrt S) ≤ ENNReal.lqNorm 2 B
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hS (by norm_num),
    ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  unfold S
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact (Finset.sum_congr rfl fun v hv => by rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf v hv)]).le.trans
    (ENNReal.sum_le_tsum s)

/-- The finite near-weighted energy is bounded by the full sampling square
function with its expected factor `2^(-r N)`. -/
theorem tensorNearWeightedSquare_pointwise {d : ℕ} (r : ℝ) (N : ℕ)
    (s : Finset (Fin d → ℕ)) (hN : ∀ v ∈ s, N ≤ ∑ i, v i) (U : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    ENNReal.ofReal (Real.sqrt (∑ v ∈ s, ‖U v x‖ ^ 2 / tensorNearWeight r N v)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-r * N)) * ENNReal.lqNorm 2 (fun v => Rd.mixedWeight r v * ‖U v x‖ₑ) := by
  let A : ℝ := (2 : ℝ) ^ (-r * N)
  let T (v : Fin d → ℕ) := (2 : ℝ) ^ (r * (∑ i, v i : ℕ)) * ‖U v x‖
  let B (v : Fin d → ℕ) := Rd.mixedWeight r v * ‖U v x‖ₑ
  have hA : 0 ≤ A := by unfold A; positivity
  have hT (v : Fin d → ℕ) : (B v).toReal = T v := by
    rw [show B v = Rd.mixedWeight r v * ‖U v x‖ₑ from rfl, ENNReal.toReal_mul, trig_mixedWeight_eq_ofReal,
      ENNReal.toReal_ofReal (by positivity), toReal_enorm]
  have hsum : (∑ v ∈ s, ‖U v x‖ ^ 2 / tensorNearWeight r N v) = A ^ 2 * ∑ v ∈ s, T v ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [div_eq_mul_inv, tensorNearWeight_inv r N v (hN v hv)]
    unfold A T
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA, ENNReal.ofReal_mul hA]
  simp_rw [← hT]
  exact mul_le_mul_right (ofReal_sqrt_sum_toReal_sq_le_lqNorm s B (fun v _ =>
    ENNReal.mul_ne_top (Rd.mixedWeight_ne_top _ _) eNorm_ne_top)) _

end SparseGridCertificate
