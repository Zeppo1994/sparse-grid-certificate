import SparseGridCertificate.TensorDyadicMaximal
import SparseGridCertificate.TensorSamplingSquare
import SparseGridCertificate.DyadicTablePower

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- The strong maximal majorant for the weighted sampling piece in any
positive number of variables. -/
noncomputable def tensorSamplingStrongMajorant {d : ℕ} (r σ : ℝ) (f : X d → ℂ)
    (v : Fin (d + 1) → ℕ) : X d → ℝ≥0∞ :=
  torusAxesMaxPower (List.finRange (d + 1)) σ
    (fun y => Rd.mixedWeight r v * ‖coordinateSamplingPieceList (List.finRange (d + 1)) v f y‖ₑ)

theorem measurable_tensorSamplingStrongMajorant {d : ℕ} (r σ : ℝ) (f : X d → ℂ)
    (v : Fin (d + 1) → ℕ) : Measurable (tensorSamplingStrongMajorant r σ f v) :=
  measurable_torusAxesMaxPower _ _ ((measurable_coordinateSamplingPieceList v f).eNorm.const_mul _)

theorem tensorSamplingStrongMajorant_ne_top {d : ℕ} (r σ : ℝ) (hσ : 0 < σ)
    (f : X d → ℂ) (v : Fin (d + 1) → ℕ) (x : X d) :
    tensorSamplingStrongMajorant r σ f v x ≠ ∞ := by
  let T := tensorSamplingPieceTable v f
  let B := ∑ k : DyadicIndex v, ‖T k‖ₑ
  have hB : B ≠ ∞ := ENNReal.sum_ne_top.mpr (fun k _ => eNorm_ne_top)
  have hU (y : X d) : ‖coordinateSamplingPieceList (List.finRange (d + 1)) v f y‖ₑ ≤ B := by
    rw [tensorSamplingPieceList_eq_dyadicTableFunction]
    let k : DyadicIndex v := fun i => dyadicCellIndex (v i) (y i)
    change ‖T k‖ₑ ≤ ∑ j : DyadicIndex v, ‖T j‖ₑ
    exact Finset.single_le_sum (f := fun j : DyadicIndex v => ‖T j‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ k)
  let C := (Rd.mixedWeight r v * B) ^ σ
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hσ.le (ENNReal.mul_ne_top (Rd.mixedWeight_ne_top _ _) hB)
  apply ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hσ.le) hC)
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hσ.le)
  exact torusAxesMax_le_const _ _ (fun y => ENNReal.rpow_le_rpow (mul_le_mul_right (hU y) _) hσ.le) x

/-- The powered strong maximal estimate controls the sampling-piece
majorants at the same square-function norm. -/
theorem tensorSamplingStrongMajorant_vector_bound {d : ℕ} {p r σ : ℝ}
    (hσ : 0 < σ) (hσp : σ < p) (hσ₂ : σ < 2) (f : X d → ℂ) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun v => tensorSamplingStrongMajorant r σ f v x))
        (ENNReal.ofReal p) volume ≤
      tensorStrongFactor (d + 1) p σ *
        trigSquareNorm p r (fun v => coordinateSamplingPieceList (List.finRange (d + 1)) v f) := by
  let is := List.finRange (d + 1)
  let V (v : Fin (d + 1) → ℕ) := coordinateSamplingPieceList is v f
  let B (v : Fin (d + 1) → ℕ) (x : X d) := Rd.mixedWeight r v * ‖V v x‖ₑ
  have hV (v : Fin (d + 1) → ℕ) : Measurable (V v) := measurable_coordinateSamplingPieceList v f
  letI : Infinite (Fin (d + 1) → ℕ) := Infinite.of_injective (fun n _ => n) (fun _ _ h => congrFun h 0)
  rw [trigSquareNorm_eq_vectorLp p r (hσ.trans hσp) V hV]
  simpa only [is, List.length_finRange, tensorSamplingStrongMajorant, B, V] using torusAxesMaxPower_two_sequence_bound is hσ hσp hσ₂ B
    (fun v => (hV v).eNorm.const_mul _)

/-- Pointwise real power-mean estimate in the form used for the normalized
means of sampling pieces over the parent rectangles. -/
theorem tensorSamplingPiece_cell_power_le_majorant {d : ℕ} (r σ : ℝ) (hσ : 0 < σ)
    (j v : Fin (d + 1) → ℕ) (f : X d → ℂ) (x : X d) :
    (2 : ℝ) ^ (r * (∑ i, v i : ℕ)) *
      dyadicCellPowerMean j (coordinateSamplingPieceList (List.finRange (d + 1)) v f) σ x ≤
      (tensorSamplingStrongMajorant r σ f v x).toReal := by
  let is := List.finRange (d + 1)
  let V := coordinateSamplingPieceList is v f
  have h := dyadicTensorCell_mean_le_torusAxesMax j (fun y => ‖V y‖ₑ ^ σ)
    ((measurable_coordinateSamplingPieceList v f).eNorm.pow_const _) x
  have hh := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hσ.le)
  have hdom : Rd.mixedWeight r v *
      ((2 : ℝ≥0∞) ^ (∑ i, j i) * ∫⁻ y in Set.pi Set.univ (fun i => torusDyadicCell (j i) (dyadicCellIndex (j i) (x i))),
        ‖V y‖ₑ ^ σ) ^ σ⁻¹ ≤ tensorSamplingStrongMajorant r σ f v x := by
    unfold tensorSamplingStrongMajorant
    rw [torusAxesMaxPower_const_mul _ hσ (Rd.mixedWeight_ne_top _ _)]
    exact mul_le_mul_right hh _
  have hb := ENNReal.toReal_mono (tensorSamplingStrongMajorant_ne_top r σ hσ f v x) hdom
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, trig_mixedWeight_eq_ofReal,
    ENNReal.toReal_ofReal (by positivity)] at hb
  exact hb

end SparseGridCertificate
