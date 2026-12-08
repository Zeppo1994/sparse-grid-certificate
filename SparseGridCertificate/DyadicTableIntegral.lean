import SparseGridCertificate.CorrectedSampling
import SparseGridCertificate.DyadicCellMeasure
import Mathlib.MeasureTheory.Integral.Average

open MeasureTheory Set
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

variable {d : ℕ} {shape : Fin d → ℕ}

/-- The step function taking the prescribed value on each half-open tensor cell. -/
noncomputable def dyadicTableFunction (table : DyadicTable shape) (x : UnitAddTorus (Fin d)) : ℂ :=
  table (fun i => dyadicCellIndex (shape i) (x i))

private abbrev cell (level : Fin d → ℕ) (k : DyadicIndex level) : Set (UnitAddTorus (Fin d)) :=
  Set.pi univ (fun i => torusDyadicCell (level i) (k i))

private theorem measurableSet_cell (level : Fin d → ℕ) (k : DyadicIndex level) :
    MeasurableSet (cell level k) :=
  MeasurableSet.pi (toFinite _).countable fun i _ => measurableSet_torusDyadicCell (level i) (k i)

theorem mem_cell_iff (level : Fin d → ℕ) (k : DyadicIndex level)
    (x : UnitAddTorus (Fin d)) : x ∈ cell level k ↔ ∀ i, dyadicCellIndex (level i) (x i) = k i := by
  simp only [cell, Set.mem_pi, mem_univ, forall_const, torusDyadicCell, mem_ofPred_eq, Fin.ext_iff]
  rfl

theorem dyadicTableFunction_eq_sum (table : DyadicTable shape) :
    dyadicTableFunction table = fun x => ∑ k : DyadicIndex shape, (cell shape k).indicator (fun _ => table k) x := by
  funext x
  let kx := fun i : Fin d => dyadicCellIndex (shape i) (x i)
  symm
  rw [Finset.sum_eq_single kx]
  · exact indicator_of_mem ((mem_cell_iff shape kx x).mpr fun _ => rfl) _
  · intro k _ hne
    exact indicator_of_notMem (fun hk => hne (funext fun i => ((mem_cell_iff shape k x).mp hk i).symm)) _
  · simp

theorem restriction_of_cell (level : Fin d → ℕ) (hlevel : ∀ i, level i ≤ shape i)
    (x : UnitAddTorus (Fin d)) (k : DyadicIndex shape) :
    cell shape k ∩ cell level (fun i => dyadicCellIndex (level i) (x i)) =
      if ∀ i, dyadicCellIndex (level i) (tensorDyadicNode shape k i) = dyadicCellIndex (level i) (x i)
      then cell shape k else ∅ := by
  classical
  have hcoarsen : ∀ y ∈ cell shape k, ∀ i, dyadicCellIndex (level i) (y i) =
      dyadicCellIndex (level i) (tensorDyadicNode shape k i) := by
    intro y hy i
    apply Fin.ext
    change dyadicCellNumber (level i) (y i) = dyadicCellNumber (level i) (dyadicNode (shape i) (k i))
    rw [dyadicCellNumber_coarsen (hlevel i), dyadicCellNumber_node_coarsen (hlevel i)]
    exact congrArg (· / 2 ^ (shape i - level i)) (congrArg Fin.val ((mem_cell_iff shape k y).mp hy i))
  split_ifs with hc
  · apply inter_eq_left.mpr
    intro y hy
    exact (mem_cell_iff level _ y).mpr fun i => (hcoarsen y hy i).trans (hc i)
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hc fun i => (hcoarsen y hy.1 i).symm.trans ((mem_cell_iff level _ y).mp hy.2 i)

theorem integral_cell_dyadicTableFunction (level : Fin d → ℕ) (hlevel : ∀ i, level i ≤ shape i)
    (table : DyadicTable shape) (x : UnitAddTorus (Fin d)) :
    ∫ y in cell level (fun i => dyadicCellIndex (level i) (x i)), dyadicTableFunction table y =
      (((2 : ℝ≥0∞) ^ (∑ i, shape i))⁻¹).toReal •
        ∑ k ∈ (Finset.univ : Finset (DyadicIndex shape)).filter (fun k =>
          ∀ i, dyadicCellIndex (level i) (tensorDyadicNode shape k i) = dyadicCellIndex (level i) (x i)),
            table k := by
  classical
  rw [dyadicTableFunction_eq_sum, integral_finsetSum _ (fun k _ =>
    (integrable_const (table k)).indicator (measurableSet_cell shape k))]
  rw [Finset.smul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_indicator_const _ (measurableSet_cell shape k),
    measureReal_restrict_apply (measurableSet_cell shape k), restriction_of_cell level hlevel x]
  split_ifs
  · rw [measureReal_def, volume_tensorDyadicCell]
  · simp

/-- The finite table average agrees exactly with the normalized Haar integral
on the coarser cell containing the evaluation point. -/
theorem averageDyadicTable_eq_setAverage (level : Fin d → ℕ) (hlevel : ∀ i, level i ≤ shape i)
    (table : DyadicTable shape) (x : UnitAddTorus (Fin d)) :
    averageDyadicTable level table x =
      ⨍ y in cell level (fun i => dyadicCellIndex (level i) (x i)), dyadicTableFunction table y := by
  classical
  rw [setAverage_eq, integral_cell_dyadicTableFunction level hlevel]
  let F : Finset (DyadicIndex shape) := Finset.univ.filter fun k =>
    ∀ i, dyadicCellIndex (level i) (tensorDyadicNode shape k i) = dyadicCellIndex (level i) (x i)
  let a := (((2 : ℝ≥0∞) ^ (∑ i, shape i))⁻¹).toReal
  let c := cell level (fun i => dyadicCellIndex (level i) (x i))
  have h := integral_cell_dyadicTableFunction level hlevel (fun _ : DyadicIndex shape => (1 : ℂ)) x
  change (∫ y in c, (1 : ℂ)) = a • ∑ _ ∈ F, (1 : ℂ) at h
  rw [setIntegral_const] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.real_smul] at h
  have hreal : volume.real c = a * (F.card : ℝ) := by exact_mod_cast h
  have ha : a ≠ 0 := by
    dsimp [a]
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    positivity
  change (F.card : ℂ)⁻¹ * (∑ k ∈ F, table k) = (volume.real c)⁻¹ • (a • ∑ k ∈ F, table k)
  rw [hreal, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Averaging on the table's own grid returns the value of the cell. -/
theorem averageDyadicTable_self (table : DyadicTable shape) (x : UnitAddTorus (Fin d)) :
    averageDyadicTable shape table x = dyadicTableFunction table x := by
  classical
  let kₓ : DyadicIndex shape := fun i => dyadicCellIndex (shape i) (x i)
  have he : (Finset.univ.filter fun k : DyadicIndex shape =>
      ∀ i, dyadicCellIndex (shape i) (tensorDyadicNode shape k i) = dyadicCellIndex (shape i) (x i)) = {kₓ} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tensorDyadicNode, dyadicCellIndex_node,
      Finset.mem_singleton]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  unfold averageDyadicTable
  rw [he]
  simp [kₓ, dyadicTableFunction]

end SparseGridCertificate
