import SparseGridCertificate.SamplingGeometry
import SparseGridCertificate.TensorOperatorSum

namespace SparseGridCertificate

noncomputable section

private def coordinateSamplingPieceAddHom {d : ℕ} (i : Fin d) (j : ℕ) :
    (UnitAddTorus (Fin d) → ℂ) →+ (UnitAddTorus (Fin d) → ℂ) where
  toFun := coordinateSamplingPiece i j
  map_zero' := by
    funext x
    cases j <;> simp [coordinateSamplingPiece, coordinateInterpolant]
  map_add' := coordinateSamplingPiece_add i j

private theorem list_foldr_finRange_eq_finFoldr {n : ℕ} {V : Type*}
    (A : Fin n → V → V) (x : V) :
    (List.finRange n).foldr A x = Fin.foldr n A x := by
  induction n with
  | zero => simp [Fin.foldr_zero]
  | succ n ih =>
      rw [List.finRange_succ]
      simp only [List.foldr_cons, List.foldr_map]
      rw [Fin.foldr_succ]
      change A 0 ((List.finRange n).foldr (fun i z => A i.succ z) x) =
        A 0 (Fin.foldr n (fun i z => A i.succ z) x)
      rw [ih]

private theorem coordinateSamplingPieceList_finRange_eq_finFoldr {d : ℕ}
    (levels : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateSamplingPieceList (List.finRange d) levels f =
      Fin.foldr d (fun i z => coordinateSamplingPieceAddHom i (levels i) z) f := by
  simpa [coordinateSamplingPieceList, coordinateSamplingPieceAddHom] using
    (list_foldr_finRange_eq_finFoldr
      (fun i z => coordinateSamplingPieceAddHom i (levels i) z) f)

private theorem coordinateInterpolantList_finRange_eq_finFoldr {d : ℕ}
    (levels : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolantList (List.finRange d) levels f =
      Fin.foldr d (fun i z => coordinateInterpolant i (levels i) z) f := by
  simpa [coordinateInterpolantList] using
    (list_foldr_finRange_eq_finFoldr
      (fun i z => coordinateInterpolant i (levels i) z) f)

private theorem finFoldr_coordinateInterpolants_eq_tensorLeftEndpointInterpolant {d : ℕ}
    (levels : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    Fin.foldr d (fun i z => coordinateInterpolant i (levels i) z) f =
      tensorLeftEndpointInterpolant levels f := by
  rw [← coordinateInterpolantList_finRange_eq_finFoldr]
  exact coordinateInterpolantList_finRange_eq_tensorInterpolant levels f

/-- The arbitrary dimensional rectangular sum over the actual `piFinset`
of dyadic levels is the tensor left-endpoint interpolant. -/
theorem sum_coordinateSamplingPieceList_piFinset_eq_tensorInterpolant
    {d : ℕ} (levels : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    (∑ source ∈ Fintype.piFinset (fun i : Fin d => Finset.range (levels i + 1)),
      coordinateSamplingPieceList (List.finRange d) source f) =
        tensorLeftEndpointInterpolant levels f := by
  classical
  calc
    _ = ∑ source ∈ Fintype.piFinset (fun i : Fin d => Finset.range (levels i + 1)),
        Fin.foldr d (fun i z => coordinateSamplingPieceAddHom i (source i) z) f := by
          apply Finset.sum_congr rfl
          intro source hsource
          exact coordinateSamplingPieceList_finRange_eq_finFoldr source f
    _ = Fin.foldr d (fun i z =>
        ∑ a ∈ Finset.range (levels i + 1), coordinateSamplingPieceAddHom i a z) f :=
          sum_fin_foldr_addHom _ _ _
    _ = Fin.foldr d (fun i z => coordinateInterpolant i (levels i) z) f := by
          congr 1
          funext i z
          change (∑ a ∈ Finset.range (levels i + 1), coordinateSamplingPiece i a z) = _
          exact sum_coordinateSamplingPiece_eq_interpolant i (levels i) z
    _ = _ := finFoldr_coordinateInterpolants_eq_tensorLeftEndpointInterpolant levels f

end

end SparseGridCertificate
