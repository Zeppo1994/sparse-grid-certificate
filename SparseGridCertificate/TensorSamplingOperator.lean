import SparseGridCertificate.CorrectedSamplingLp

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

/-- The linear hierarchical sampling difference in a fixed coordinate. -/
noncomputable def coordinateSamplingLinear {d : ℕ} (i : Fin d) (j : ℕ) : (X d → ℂ) →ₗ[ℂ] (X d → ℂ) where
  toFun := coordinateSamplingPiece i j
  map_add' := coordinateSamplingPiece_add i j
  map_smul' := coordinateSamplingPiece_smul i j

/-- The linear tensor difference on the ordered coordinate list. -/
noncomputable def coordinateSamplingLinearList {d : ℕ} (is : List (Fin d)) (j : Fin d → ℕ) : (X d → ℂ) →ₗ[ℂ] (X d → ℂ) :=
  is.foldr (fun i S => (coordinateSamplingLinear i (j i)).comp S) LinearMap.id

theorem coordinateSamplingLinearList_apply {d : ℕ} (is : List (Fin d)) (j : Fin d → ℕ) (f : X d → ℂ) :
    coordinateSamplingLinearList is j f = coordinateSamplingPieceList is j f := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change coordinateSamplingPiece i (j i) (coordinateSamplingLinearList is j f) = _
    rw [ih]
    rfl

/-- The sparse-grid reconstruction acting linearly on pointwise functions. -/
noncomputable def tensorSparseInterpolantLinear (d N : ℕ) : (X d → ℂ) →ₗ[ℂ] (X d → ℂ) :=
  ∑ j ∈ tensorSparseLevels d N, coordinateSamplingLinearList (List.finRange d) j

theorem tensorSparseInterpolantLinear_apply {d : ℕ} (N : ℕ) (f : X d → ℂ) :
    tensorSparseInterpolantLinear d N f = tensorSparseInterpolant d N f := by
  unfold tensorSparseInterpolantLinear tensorSparseInterpolant
  simp only [LinearMap.sum_apply, coordinateSamplingLinearList_apply]

private theorem coordinateSamplingPieceList_congr_grid {d : ℕ} (is : List (Fin d)) (v : Fin d → ℕ)
    (f g : X d → ℂ) (h : ∀ x ∈ tensorDyadicGridNodes v, f x = g x) (x : X d)
    (hx : ∀ i, i ∉ is → ∃ k : Fin (2 ^ v i), x i = dyadicNode (v i) k) :
    coordinateSamplingPieceList is v f x = coordinateSamplingPieceList is v g x := by
  classical
  induction is generalizing x with
  | nil =>
    choose k hk using (fun i => hx i (by simp))
    have he : x = tensorDyadicNode v k := funext hk
    apply h x
    rw [he]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  | cons i is ih =>
    let y (a : ℕ) : X d := Function.update x i (dyadicLeftEndpoint a (x i))
    have hy (a : ℕ) (ha : a ≤ v i) : ∀ l, l ∉ is → ∃ k : Fin (2 ^ v l), y a l = dyadicNode (v l) k := by
      intro l hl
      by_cases hi : l = i
      · subst l
        rw [show y a i = dyadicNode a (dyadicCellIndex a (x i)) by simp [y, dyadicLeftEndpoint]]
        exact dyadicNode_eq_finer ha _
      · rw [show y a l = x l from Function.update_of_ne hi _ _]
        exact hx l (by simp [hi, hl])
    change coordinateSamplingPiece i (v i) (coordinateSamplingPieceList is v f) x =
      coordinateSamplingPiece i (v i) (coordinateSamplingPieceList is v g) x
    cases hv : v i with
    | zero => exact ih (y 0) (hy 0 (Nat.zero_le _))
    | succ k => exact congrArg₂ (· - ·) (ih (y (k + 1)) (hy (k + 1) hv.ge)) (ih (y k) (hy k (by omega)))

/-- The actual tensor sparse interpolant only uses its sparse-grid sites. -/
theorem tensorSparseInterpolant_eq_of_eqOn_nodes {d N : ℕ} (f g : X d → ℂ)
    (h : ∀ x ∈ tensorSparseGridNodes d N, f x = g x) :
    tensorSparseInterpolant d N f = tensorSparseInterpolant d N g := by
  unfold tensorSparseInterpolant
  apply Finset.sum_congr rfl
  intro v hv
  funext x
  exact coordinateSamplingPieceList_congr_grid (List.finRange d) v f g
    (fun y hy => h y (Finset.mem_biUnion.mpr ⟨v, hv, hy⟩)) x
    (fun i hi => (hi (List.mem_finRange i)).elim)

/-- Arbitrary finite tensor sample data reconstruct into every torus Lp. -/
theorem memLp_tensorSparseInterpolant {d : ℕ} (N : ℕ) (f : X d → ℂ) (p : ℝ≥0∞) :
    MemLp (tensorSparseInterpolant d N f) p volume := by
  have he : tensorSparseInterpolant d N f =
      fun x => ∑ j ∈ tensorSparseLevels d N, coordinateSamplingPieceList (List.finRange d) j f x := by
    funext x
    simp only [tensorSparseInterpolant, Finset.sum_apply]
  rw [he]
  apply memLp_finsetSum
  intro j _
  rw [tensorSamplingPieceList_eq_dyadicTableFunction]
  exact memLp_dyadicTableFunction _ _

/-- Extend finite sample data by zero to the domain. -/
noncomputable def extendFiniteSamples {X : Type*} (nodes : Finset X) : (nodes → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f x := if hx : x ∈ nodes then f ⟨x, hx⟩ else 0
  map_add' _ _ := by funext x; by_cases hx : x ∈ nodes <;> simp [hx]
  map_smul' _ _ := by funext x; by_cases hx : x ∈ nodes <;> simp [hx]

theorem extendFiniteSamples_apply_mem {X : Type*} (nodes : Finset X) (f : X → ℂ) (x : X) (hx : x ∈ nodes) :
    extendFiniteSamples nodes (fun s => f s.val) x = f x := by
  simp [extendFiniteSamples, hx]

end SparseGridCertificate
