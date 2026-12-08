import SparseGridCertificate.TensorCellAverages
import SparseGridCertificate.HaarTableBox

open MeasureTheory Set
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

private theorem torusPartialCellAverage_table_eq_sum {d : ℕ} (is : List (Fin (d + 1)))
    (j v : Fin (d + 1) → ℕ) (a : DyadicTable v) (x : X d) :
    torusPartialCellAverage is j (dyadicTableFunction a) x =
      ∑ k : DyadicIndex v,
        (∏ i, dyadicPartialCoordinateMeasure is j x i (torusDyadicCell (v i) (k i))).toReal • a k := by
  let μ := Measure.pi (dyadicPartialCoordinateMeasure is j x)
  let C (k : DyadicIndex v) := Set.pi Set.univ (fun i => torusDyadicCell (v i) (k i))
  have hC (k : DyadicIndex v) : MeasurableSet (C k) := MeasurableSet.univ_pi (fun i => measurableSet_torusDyadicCell _ _)
  change ∫ y, dyadicTableFunction a y ∂μ = _
  rw [dyadicTableFunction_eq_sum]
  change (∫ y, ∑ k : DyadicIndex v, (C k).indicator (fun _ => a k) y ∂μ) = _
  rw [integral_finsetSum _ (fun k _ => (integrable_const (a k)).indicator (hC k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_indicator_const _ (hC k), measureReal_def]
  change (Measure.pi (dyadicPartialCoordinateMeasure is j x) (C k)).toReal • a k = _
  rw [Measure.pi_pi]

/-- The partial means of a step table at coarser shapes are still a step
function on the original fine grid. -/
theorem torusPartialCellAverage_stepTable {d : ℕ} (is : List (Fin (d + 1)))
    (j v : Fin (d + 1) → ℕ) (hj : ∀ i ∈ is, j i ≤ v i) (a : DyadicTable v) :
    torusPartialCellAverage is j (dyadicTableFunction a) =
      dyadicTableFunction (fun k => torusPartialCellAverage is j (dyadicTableFunction a) (tensorDyadicNode v k)) := by
  funext x
  let kx : DyadicIndex v := fun i => dyadicCellIndex (v i) (x i)
  let y := tensorDyadicNode v kx
  change torusPartialCellAverage is j (dyadicTableFunction a) x =
    torusPartialCellAverage is j (dyadicTableFunction a) y
  rw [torusPartialCellAverage_table_eq_sum, torusPartialCellAverage_table_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ is
  · have hcell : dyadicCellIndex (j i) (x i) = dyadicCellIndex (j i) (y i) := by
      apply Fin.ext
      change dyadicCellNumber (j i) (x i) = dyadicCellNumber (j i) (dyadicNode (v i) (kx i))
      rw [dyadicCellNumber_coarsen (hj i hi), dyadicCellNumber_node_coarsen (hj i hi)]
      rfl
    simp only [dyadicPartialCoordinateMeasure, ite_eq_left hi, dyadicCellProbability, hcell]
  · have hcell : dyadicCellNumber (v i) (x i) = dyadicCellNumber (v i) (y i) := by
      change dyadicCellNumber (v i) (x i) = dyadicCellNumber (v i) (dyadicNode (v i) (kx i))
      exact (congrArg Fin.val (dyadicCellIndex_node (v i) (kx i))).symm
    rw [dyadicPartialCoordinateMeasure, dyadicPartialCoordinateMeasure, ite_eq_right hi, ite_eq_right hi,
      Measure.dirac_apply' _ (measurableSet_torusDyadicCell _ _), Measure.dirac_apply' _ (measurableSet_torusDyadicCell _ _)]
    classical
    simp only [Set.indicator, torusDyadicCell, Set.mem_ofPred_eq, hcell]
    by_cases h : dyadicCellNumber (v i) (y i) = (k i).val <;> simp [h]

/-- Any partial dyadic mean of a step table, at levels no finer than the
source table, belongs to every Lp. -/
theorem memLp_torusPartialCellAverage_stepTable {d : ℕ} (is : List (Fin (d + 1)))
    (j v : Fin (d + 1) → ℕ) (hj : ∀ i ∈ is, j i ≤ v i) (a : DyadicTable v) (p : ℝ≥0∞) :
    MemLp (torusPartialCellAverage is j (dyadicTableFunction a)) p volume := by
  rw [torusPartialCellAverage_stepTable is j v hj a]
  exact memLp_dyadicTableFunction _ _

theorem tensorCellAverage_stepTable {d : ℕ} (j v : Fin d → ℕ) (hj : ∀ i, j i ≤ v i) (a : DyadicTable v) :
    tensorCellAverage j (dyadicTableFunction a) = averageDyadicTable j a :=
  funext (fun x => (averageDyadicTable_eq_setAverage j hj a x).symm)

end SparseGridCertificate
