import SparseGridCertificate.CorrectedSampling
import SparseGridCertificate.PlacedDigitalNets

namespace SparseGridCertificate

/-- The local rational coordinate of a Hammersley point in a dyadic parent. -/
def parentHammersleyLocalCoordinate {n : ℕ} (word : Fin n → Bool) (i : Fin 2) : ℚ :=
  if i = 0 then (hammersleyPoint word).1 else (hammersleyPoint word).2

/-- The manuscript's parent placement is exactly the dyadic affine placement
of its local Hammersley coordinate. -/
theorem parentHammersleyPoint_eq_dyadicAffinePoint {n : ℕ}
    (shape : Fin 2 → ℕ) (parent : DyadicIndex shape) (word : Fin n → Bool) :
    parentHammersleyPoint shape parent word = fun i =>
      dyadicAffinePoint (shape i) (parent i)
        (parentHammersleyLocalCoordinate word i : ℝ) := by
  funext i
  fin_cases i <;> simp [parentHammersleyPoint, dyadicAffinePoint,
    parentHammersleyLocalCoordinate]

private theorem parentHammersleyLocalCoordinate_mem_unit {n : ℕ}
    (word : Fin n → Bool) (i : Fin 2) :
    0 ≤ (parentHammersleyLocalCoordinate word i : ℝ) ∧
      (parentHammersleyLocalCoordinate word i : ℝ) < 1 := by
  have h := hammersleyPoint_mem_unitSquare word
  rcases h with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  fin_cases i <;> simp [parentHammersleyLocalCoordinate] at * <;> exact ⟨by norm_cast, by norm_cast⟩

/-- Fine-cell indices of a placed Hammersley coordinate are its parent index
followed by the corresponding binary prefix of the local point. -/
theorem parentHammersleyPoint_cellNumber_iff_binaryCell {n : ℕ}
    (shape : Fin 2 → ℕ) (parent : DyadicIndex shape) (word : Fin n → Bool)
    (i : Fin 2) (ell : ℕ) (head : Fin ell → Bool) :
    dyadicCellNumber (shape i + ell) (parentHammersleyPoint shape parent word i) =
        (parent i).val * 2 ^ ell + binaryWordCode (List.ofFn head) ↔
      parentHammersleyLocalCoordinate word i ∈ binaryCell head := by
  rw [parentHammersleyPoint_eq_dyadicAffinePoint]
  exact dyadicAffinePoint_cellNumber_binaryCell_iff (parent i) head
    (parentHammersleyLocalCoordinate_mem_unit word i).1
    (parentHammersleyLocalCoordinate_mem_unit word i).2

/-- The two coordinate cell labels of a placed point recover the standard
Hammersley fine-cell label. -/
theorem parentHammersleyPoint_fineCell_iff {n a b : ℕ}
    (word : Fin n → Bool) (left : Fin a → Bool) (right : Fin b → Bool) :
    (parentHammersleyLocalCoordinate word 0 ∈ binaryCell left ∧
      parentHammersleyLocalCoordinate word 1 ∈ binaryCell right) ↔
      hammersleyFineCell word a b = (left, right) := by
  simpa [parentHammersleyLocalCoordinate, Set.mem_prod] using
    (hammersley_fine_cell_eq_of_mem word left right)

end SparseGridCertificate
