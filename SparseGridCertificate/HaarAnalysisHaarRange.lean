import SparseGridCertificate.HaarAnalysisSparseNodes
import SparseGridCertificate.HaarAnalysisAxesMaximal

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 600000

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

private theorem dyadicCellIndex_coarse_eq_of_fine_eq {l j : ℕ} (h : l ≤ j)
    {x y : UnitAddCircle} (he : dyadicCellIndex j x = dyadicCellIndex j y) :
    dyadicCellIndex l x = dyadicCellIndex l y := by
  apply Fin.ext
  change dyadicCellNumber l x = dyadicCellNumber l y
  rw [dyadicCellNumber_coarsen h, dyadicCellNumber_coarsen h]
  exact congrArg (fun z => z / 2 ^ (j - l)) (congrArg Fin.val he)

/-- A folded tensor Haar cell depends on processed coordinates only through
their finite dyadic cell indices. -/
theorem torusAxesHaarCellValue_eq_of_indices {d : ℕ} (is : List (Fin (d + 1)))
    (j : Fin (d + 1) → ℕ) (g : X d → ℂ) (x y : X d)
    (hcell : ∀ i ∈ is, dyadicCellIndex (j i) (x i) = dyadicCellIndex (j i) (y i))
    (hout : ∀ i, i ∉ is → x i = y i) :
    torusAxesHaarCellValue is j g x = torusAxesHaarCellValue is j g y := by
  induction is generalizing x y with
  | nil =>
    change g x = g y
    apply congrArg g
    funext i
    exact hout i (by simp)
  | cons i is ih =>
    change torusAxisHaarCellValue i (j i) (torusAxesHaarCellValue is j g) x =
      torusAxisHaarCellValue i (j i) (torusAxesHaarCellValue is j g) y
    have hj : dyadicCellIndex (j i) (x i) = dyadicCellIndex (j i) (y i) := hcell i (by simp)
    have hsec : (fun z => torusAxesHaarCellValue is j g (Function.update x i z)) =
        (fun z => torusAxesHaarCellValue is j g (Function.update y i z)) := by
      funext z
      apply ih
      · intro q hq
        by_cases hqi : q = i
        · subst q; simp
        · simp only [Function.update_of_ne hqi]
          exact hcell q (by simp [hq])
      · intro q hq
        by_cases hqi : q = i
        · subst q; simp
        · simp only [Function.update_of_ne hqi]
          exact hout q (by simp [hqi, hq])
    cases hji : j i with
    | zero =>
      rw [hji] at hj
      simp only [torusAxisHaarCellValue, hji, torusHaarCellValue, torusCellAverage]
      rw [show (fun z : UnitAddCircle => torusAxesHaarCellValue is j g (Function.update x i z)) =
        (fun z : UnitAddCircle => torusAxesHaarCellValue is j g (Function.update y i z)) from hsec]
      rw [hj]
    | succ n =>
      rw [hji] at hj
      have hj' : dyadicCellIndex n (x i) = dyadicCellIndex n (y i) :=
        dyadicCellIndex_coarse_eq_of_fine_eq (show n ≤ n + 1 by omega) hj
      simp only [torusAxisHaarCellValue, hji, torusHaarCellValue, torusCellAverage]
      rw [show (fun z : UnitAddCircle => torusAxesHaarCellValue is j g (Function.update x i z)) =
        (fun z : UnitAddCircle => torusAxesHaarCellValue is j g (Function.update y i z)) from hsec,
        hj,
        hj']

/-- Every retained tensor Haar block has an actual finite dyadic table
representative at its own level. -/
theorem torusTensorHaarProjection_ae_stepTable {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (j : Fin (d + 1) → ℕ)
    (f : Lp ℂ p (volume : Measure (X d))) :
    ∃ a : DyadicTable j, torusTensorHaarProjection hp (List.finRange (d + 1)) j f =ᵐ[volume]
      dyadicTableFunction a := by
  let g : X d → ℂ := f
  let H := torusAxesHaarCellValue (List.finRange (d + 1)) j g
  let a : DyadicTable j := fun k => H (tensorDyadicNode j k)
  refine ⟨a, (torusTensorHaarProjection_ae_cells hp _ j f (Lp.stronglyMeasurable f).measurable (Filter.Eventually.of_forall fun x => rfl)).trans ?_⟩
  apply Filter.Eventually.of_forall
  intro x
  change H x = H (tensorDyadicNode j (fun i => dyadicCellIndex (j i) (x i)))
  apply torusAxesHaarCellValue_eq_of_indices
  · intro i hi
    simp [tensorDyadicNode, dyadicCellIndex_node]
  · intro i hi
    exact (hi (List.mem_finRange i)).elim

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
noncomputable section

/-- The rectangular endpoint interpolant fixes every table on that rectangle. -/
theorem tensorLeftEndpointInterpolant_dyadicTable {d : ℕ} (j : Fin d → ℕ)
    (a : DyadicTable j) : tensorLeftEndpointInterpolant j (dyadicTableFunction a) = dyadicTableFunction a := by
  funext x
  change a (fun i => dyadicCellIndex (j i) (dyadicLeftEndpoint (j i) (x i))) = _
  congr 1
  funext i
  simp [dyadicLeftEndpoint, dyadicCellIndex_node]

/-- The sparse interpolant fixes any rectangular table whose total level is
within the hyperbolic triangle. -/
theorem tensorSparseInterpolant_dyadicTable {d N : ℕ} (j : Fin d → ℕ)
    (hj : (∑ i, j i) ≤ N) (a : DyadicTable j) :
    tensorSparseInterpolant d N (dyadicTableFunction a) = dyadicTableFunction a := by
  let S := Fintype.piFinset (fun i : Fin d => Finset.range (j i + 1))
  let U (v : Fin d → ℕ) := coordinateSamplingPieceList (List.finRange d) v (dyadicTableFunction a)
  have he : (∑ v ∈ S, U v) = dyadicTableFunction a := by
    rw [sum_coordinateSamplingPieceList_piFinset_eq_tensorInterpolant,
      tensorLeftEndpointInterpolant_dyadicTable]
  calc
    _ = tensorSparseInterpolant d N (∑ v ∈ S, U v) := congrArg (tensorSparseInterpolant d N) he.symm
    _ = ∑ v ∈ S, tensorSparseInterpolant d N (U v) := by
      simpa only [tensorSparseInterpolantLinear_apply] using
        map_sum (tensorSparseInterpolantLinear d N) U S
    _ = ∑ v ∈ S, U v := by
      apply Finset.sum_congr rfl
      intro v hv
      have hvj (i : Fin d) : v i ≤ j i := by
        have hi := (Fintype.mem_piFinset.mp hv) i
        simp only [Finset.mem_range] at hi
        omega
      have hvN : ∑ i, v i ≤ N := (Finset.sum_le_sum (fun i _ => hvj i)).trans hj
      simp only [U, tensorSparseInterpolant_filter_piece, ite_eq_left hvN]
    _ = _ := he

end
end SparseGridCertificate
