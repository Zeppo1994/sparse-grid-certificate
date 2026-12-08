import SparseGridCertificate.SamplingBlockFilter
import SparseGridCertificate.DyadicTableIntegral

open MeasureTheory Set
open scoped BigOperators

namespace SparseGridCertificate

noncomputable section

private theorem dyadicLeftEndpoint_eq_of_index_eq {j : ℕ}
    {x y : UnitAddCircle} (h : dyadicCellIndex j x = dyadicCellIndex j y) :
    dyadicLeftEndpoint j x = dyadicLeftEndpoint j y := by
  simp [dyadicLeftEndpoint, h]

private theorem dyadicLeftEndpoint_eq_of_fine_index_eq {l j : ℕ} (hlj : l ≤ j)
    {x y : UnitAddCircle} (h : dyadicCellIndex j x = dyadicCellIndex j y) :
    dyadicLeftEndpoint l x = dyadicLeftEndpoint l y := by
  apply dyadicLeftEndpoint_eq_of_index_eq
  apply Fin.ext
  have hval := congrArg Fin.val h
  have hnum : dyadicCellNumber j x = dyadicCellNumber j y := by
    change dyadicCellNumber j x = dyadicCellNumber j y at hval
    exact hval
  change dyadicCellNumber l x = dyadicCellNumber l y
  rw [dyadicCellNumber_coarsen hlj x, dyadicCellNumber_coarsen hlj y, hnum]

/-- A tensor difference depends on a point only through the dyadic cell indices
of its listed coordinates. -/
private theorem coordinateSamplingPieceList_eq_of_same_cells {d : ℕ}
    (is : List (Fin d)) (hnodup : is.Nodup) (source : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (x y : UnitAddTorus (Fin d))
    (hcell : ∀ i ∈ is, dyadicCellIndex (source i) (x i) =
      dyadicCellIndex (source i) (y i))
    (hrest : ∀ i, i ∉ is → x i = y i) :
    coordinateSamplingPieceList is source f x = coordinateSamplingPieceList is source f y := by
  induction is generalizing x y with
  | nil =>
      have hxy : x = y := funext fun i => hrest i (by simp)
      simp [coordinateSamplingPieceList, hxy]
  | cons i is ih =>
      simp only [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hine, htailnodup⟩
      have hcellTail : ∀ k ∈ is, dyadicCellIndex (source k) (x k) =
          dyadicCellIndex (source k) (y k) := by
        intro k hk
        exact hcell k (by simp [hk])
      have hcellI : dyadicCellIndex (source i) (x i) =
          dyadicCellIndex (source i) (y i) := hcell i (by simp)
      have hcellUpd (l : ℕ) (v w : UnitAddCircle) :
          ∀ k ∈ is,
            dyadicCellIndex (source k) ((Function.update x i v) k) =
              dyadicCellIndex (source k) ((Function.update y i w) k) := by
        intro k hk
        have hki : k ≠ i := by
          intro hki
          subst k
          exact hine hk
        simpa [Function.update_of_ne hki] using hcellTail k hk
      have hrestUpd (v w : UnitAddCircle) (heq : v = w) :
          ∀ k, k ∉ is →
            (Function.update x i v) k = (Function.update y i w) k := by
        intro k hk
        by_cases hki : k = i
        · subst k
          simp [heq]
        · have hnot : k ∉ i :: is := by simp [hki, hk]
          simpa [Function.update_of_ne hki] using hrest k hnot
      have hcoarse (l : ℕ) (hl : l ≤ source i) :
          dyadicLeftEndpoint l (x i) = dyadicLeftEndpoint l (y i) :=
        dyadicLeftEndpoint_eq_of_fine_index_eq hl hcellI
      change coordinateSamplingPiece i (source i)
          (coordinateSamplingPieceList is source f) x =
        coordinateSamplingPiece i (source i)
          (coordinateSamplingPieceList is source f) y
      cases hs : source i with
      | zero =>
          change coordinateInterpolant i 0 (coordinateSamplingPieceList is source f) x =
            coordinateInterpolant i 0 (coordinateSamplingPieceList is source f) y
          simp only [coordinateInterpolant]
          have heq := hcoarse 0 (Nat.zero_le _)
          rw [heq]
          exact ih htailnodup _ _ (hcellUpd 0 _ _) (hrestUpd _ _ rfl)
      | succ j =>
          change (coordinateInterpolant i (j + 1)
              (coordinateSamplingPieceList is source f) x -
            coordinateInterpolant i j (coordinateSamplingPieceList is source f) x) =
            (coordinateInterpolant i (j + 1)
              (coordinateSamplingPieceList is source f) y -
            coordinateInterpolant i j (coordinateSamplingPieceList is source f) y)
          simp only [coordinateInterpolant]
          have hhigh := hcoarse (j + 1) (by omega)
          have hlow := hcoarse j (by omega)
          rw [hhigh, hlow]
          rw [ih htailnodup _ _ (hcellUpd (j + 1) _ _)
              (hrestUpd _ _ rfl),
            ih htailnodup _ _ (hcellUpd j _ _)
              (hrestUpd _ _ rfl)]

/-- The table of a tensor sampling piece is its value at the fine left
endpoints. -/
def tensorSamplingPieceTable {d : ℕ} (source : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) : DyadicTable source :=
  fun indices => coordinateSamplingPieceList (List.finRange d) source f
    (tensorDyadicNode source indices)

/-- Tensor sampling pieces are exactly finite dyadic table step functions. -/
theorem tensorSamplingPieceList_eq_dyadicTableFunction {d : ℕ}
    (source : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateSamplingPieceList (List.finRange d) source f =
      dyadicTableFunction (tensorSamplingPieceTable source f) := by
  funext x
  let indices : DyadicIndex source := fun i => dyadicCellIndex (source i) (x i)
  have hcell : ∀ i ∈ List.finRange d,
      dyadicCellIndex (source i) (x i) =
        dyadicCellIndex (source i) (tensorDyadicNode source indices i) := by
    intro i hi
    simp [indices, tensorDyadicNode, dyadicCellIndex_node]
  have hrest : ∀ i, i ∉ List.finRange d →
      x i = tensorDyadicNode source indices i := by
    intro i hi
    have : i ∈ List.finRange d := by simp
    exact (hi this).elim
  have h := coordinateSamplingPieceList_eq_of_same_cells
      (List.finRange d) (List.nodup_finRange d) source f x
      (tensorDyadicNode source indices) hcell hrest
  simpa [dyadicTableFunction, tensorSamplingPieceTable, indices] using h

/-- Pointwise cell constancy of a tensor sampling piece. -/
theorem coordinateSamplingPieceList_eq_of_same_cellIndices {d : ℕ}
    (source : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (x y : UnitAddTorus (Fin d))
    (hcell : ∀ i, dyadicCellIndex (source i) (x i) =
      dyadicCellIndex (source i) (y i)) :
    coordinateSamplingPieceList (List.finRange d) source f x =
      coordinateSamplingPieceList (List.finRange d) source f y := by
  rw [tensorSamplingPieceList_eq_dyadicTableFunction]
  simp [dyadicTableFunction, tensorSamplingPieceTable, hcell]

/-- Dyadic table functions are measurable, by their finite measurable cell
partition. -/
theorem measurable_dyadicTableFunction {d : ℕ} {shape : Fin d → ℕ}
    (table : DyadicTable shape) : Measurable (dyadicTableFunction table) := by
  classical
  let cellSet : DyadicIndex shape → Set (UnitAddTorus (Fin d)) := fun k =>
    Set.pi Set.univ (fun i => torusDyadicCell (shape i) (k i))
  have hmeas (k : DyadicIndex shape) : MeasurableSet (cellSet k) :=
    MeasurableSet.pi (toFinite _).countable fun i _ => measurableSet_torusDyadicCell _ _
  have hrepr : dyadicTableFunction table = fun x =>
      ∑ k : DyadicIndex shape, (cellSet k).indicator (fun _ => table k) x := by
    funext x
    let kx := fun i : Fin d => dyadicCellIndex (shape i) (x i)
    symm
    rw [Finset.sum_eq_single kx]
    · apply indicator_of_mem
      simp [cellSet, kx, torusDyadicCell, dyadicCellIndex]
    · intro k hk hne
      apply indicator_of_notMem
      intro hmem
      apply hne
      funext i
      have := Set.mem_pi.mp hmem i (by simp)
      have hidx : k i = kx i := by
        apply Fin.ext
        change (k i).val = dyadicCellNumber (shape i) (x i)
        exact this.symm
      exact hidx
    · simp
  rw [hrepr]
  apply Finset.measurable_sum
  intro k hk
  exact (measurable_const : Measurable fun _ : UnitAddTorus (Fin d) => table k).indicator (hmeas k)

/-- Every tensor sampling piece is measurable in the spatial variable. -/
theorem measurable_coordinateSamplingPieceList {d : ℕ}
    (source : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    Measurable (coordinateSamplingPieceList (List.finRange d) source f) := by
  rw [tensorSamplingPieceList_eq_dyadicTableFunction]
  exact measurable_dyadicTableFunction (tensorSamplingPieceTable source f)

/-- The two-dimensional tensor piece used in the paper has the table-step
representation and is measurable. -/
theorem tensorSamplingPiece2_eq_dyadicTableFunction (j k : ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) :
    tensorSamplingPiece2 j k f =
      dyadicTableFunction (tensorSamplingPieceTable ![j, k] f) := by
  simpa [coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2] using
    (tensorSamplingPieceList_eq_dyadicTableFunction ![j, k] f)

theorem measurable_tensorSamplingPiece2 (j k : ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) : Measurable (tensorSamplingPiece2 j k f) := by
  simpa [coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2] using
    (measurable_coordinateSamplingPieceList ![j, k] f)

/-- A rectangular tensor expansion, nested in the finite coordinate list. -/
def coordinateRectangularPieceExpansion {d : ℕ} (is : List (Fin d))
    (levels : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    UnitAddTorus (Fin d) → ℂ :=
  is.foldr (fun i g => ∑ j ∈ Finset.range (levels i + 1), coordinateSamplingPiece i j g) f

/-- The nested finite tensor-piece expansion telescopes exactly to the
coordinate interpolation operator. -/
theorem coordinateRectangularPieceExpansion_eq_interpolantList {d : ℕ}
    (is : List (Fin d)) (levels : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateRectangularPieceExpansion is levels f =
      coordinateInterpolantList is levels f := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      change (∑ j ∈ Finset.range (levels i + 1),
        coordinateSamplingPiece i j (coordinateRectangularPieceExpansion is levels f)) = _
      rw [ih, sum_coordinateSamplingPiece_eq_interpolant]
      rfl

/-- Coordinate interpolation on all axes is the rectangular left-endpoint
interpolant. -/
theorem coordinateInterpolantList_finRange_eq_tensorInterpolant {d : ℕ}
    (levels : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolantList (List.finRange d) levels f =
      tensorLeftEndpointInterpolant levels f := by
  funext x
  let endpoints : Fin d → InterpolationEndpoint := fun i => .level (levels i)
  change endpointInterpolantList (List.finRange d) endpoints f x = _
  rw [endpointInterpolantList_apply (List.finRange d) (List.nodup_finRange d)
    endpoints f x]
  have hnode : endpointListNode (List.finRange d) endpoints x =
      fun i => dyadicLeftEndpoint (levels i) (x i) := by
    funext i
    simp [endpointListNode, endpointNodeValue, endpoints, InterpolationEndpoint.node]
  simp [hnode, endpoints, InterpolationEndpoint.node, tensorLeftEndpointInterpolant]

/-- The finite rectangular tensor-piece expansion in nested-sum form equals
the exact interpolant used in Section 2. -/
theorem coordinateRectangularPieceExpansion_finRange_eq_tensorInterpolant {d : ℕ}
    (levels : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateRectangularPieceExpansion (List.finRange d) levels f =
      tensorLeftEndpointInterpolant levels f := by
  rw [coordinateRectangularPieceExpansion_eq_interpolantList,
    coordinateInterpolantList_finRange_eq_tensorInterpolant]

/-- In dimension two the full rectangular tensor expansion is the explicit
`Fintype.piFinset` finite sum over coordinate level ranges. -/
theorem sum_tensorSamplingPieceList_piFinset_eq_tensorInterpolant2
    (m n : ℕ) (f : UnitAddTorus (Fin 2) → ℂ) :
    (∑ source ∈ Fintype.piFinset (fun i : Fin 2 =>
        Finset.range ((![m, n] : Fin 2 → ℕ) i + 1)),
      coordinateSamplingPieceList (List.finRange 2) source f) =
      tensorLeftEndpointInterpolant ![m, n] f := by
  classical
  let e : ℕ × ℕ → (Fin 2 → ℕ) := fun p => ![p.1, p.2]
  have he : Function.Bijective e := by
    constructor
    · intro a b hab
      have h0 := congrFun hab 0
      have h1 := congrFun hab 1
      simp [e] at h0 h1
      exact Prod.ext h0 h1
    · intro v
      refine ⟨(v 0, v 1), ?_⟩
      funext i
      fin_cases i <;> simp [e]
  have hst (p : ℕ × ℕ) :
      p ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1) ↔
        e p ∈ Fintype.piFinset (fun i : Fin 2 =>
          Finset.range ((![m, n] : Fin 2 → ℕ) i + 1)) := by
    simp [e, Fintype.mem_piFinset]
  have hterm (p : ℕ × ℕ) :
      tensorSamplingPiece2 p.1 p.2 f =
        coordinateSamplingPieceList (List.finRange 2) (e p) f := by
    symm
    simpa [e] using coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2
      (source := e p) f
  calc
    (∑ source ∈ Fintype.piFinset (fun i : Fin 2 =>
        Finset.range ((![m, n] : Fin 2 → ℕ) i + 1)),
      coordinateSamplingPieceList (List.finRange 2) source f) =
      ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1),
        tensorSamplingPiece2 p.1 p.2 f := by
          symm
          exact Finset.sum_bijective e he hst (fun p hp => (hterm p).symm)
    _ = (∑ j ∈ Finset.range (m + 1),
          ∑ k ∈ Finset.range (n + 1), tensorSamplingPiece2 j k f) := by
          rw [Finset.sum_product]
    _ = tensorLeftEndpointInterpolant ![m, n] f := by
          simpa using sum_tensorSamplingPiece2_eq_tensorInterpolant m n f

end

end SparseGridCertificate
