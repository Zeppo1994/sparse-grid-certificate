import SparseGridCertificate.Sampling

namespace SparseGridCertificate

noncomputable section

private theorem coordinateSamplingPiece_zero {d : ℕ} (i : Fin d) (j : ℕ) :
    coordinateSamplingPiece i j (0 : UnitAddTorus (Fin d) → ℂ) = 0 := by
  funext x
  cases j <;> simp [coordinateSamplingPiece, coordinateInterpolant]

/-- Interpolation and a sampling difference on distinct coordinates commute. -/
theorem coordinateInterpolant_commute_samplingPiece {d : ℕ}
    (i i' : Fin d) (hii : i ≠ i') (l j : ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolant i l (coordinateSamplingPiece i' j f) =
      coordinateSamplingPiece i' j (coordinateInterpolant i l f) := by
  cases j with
  | zero => exact coordinateInterpolant_commute i i' hii l 0 f
  | succ j =>
      simp only [coordinateSamplingPiece, coordinateInterpolant_sub]
      rw [coordinateInterpolant_commute i i' hii l (j + 1) f,
        coordinateInterpolant_commute i i' hii l j f]

/-- Apply a finite ordered list of coordinate interpolation operators. -/
def coordinateInterpolantList {d : ℕ} (is : List (Fin d))
    (levels : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    UnitAddTorus (Fin d) → ℂ :=
  is.foldr (fun i g => coordinateInterpolant i (levels i) g) f

/-- Apply a finite ordered list of coordinate hierarchical differences. -/
def coordinateSamplingPieceList {d : ℕ} (is : List (Fin d))
    (levels : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    UnitAddTorus (Fin d) → ℂ :=
  is.foldr (fun i g => coordinateSamplingPiece i (levels i) g) f

/-- Tensor differences distribute over finite sums. -/
theorem coordinateSamplingPieceList_sum {d : ℕ} (is : List (Fin d))
    (levels : Fin d → ℕ) {α : Type*} (s : Finset α)
    (g : α → UnitAddTorus (Fin d) → ℂ) :
    coordinateSamplingPieceList is levels (∑ a ∈ s, g a) =
      ∑ a ∈ s, coordinateSamplingPieceList is levels (g a) := by
  induction is with
  | nil => simp [coordinateSamplingPieceList]
  | cons i is ih =>
      change coordinateSamplingPiece i (levels i)
        (coordinateSamplingPieceList is levels (∑ a ∈ s, g a)) = _
      rw [ih]
      exact coordinateSamplingPiece_sum i (levels i) s
        (fun a => coordinateSamplingPieceList is levels (g a))

/-- Hierarchical differences in a single coordinate are disjoint projections. -/
private theorem coordinateInterpolant_comp_min {d : ℕ} (i : Fin d)
    (l j : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolant i l (coordinateInterpolant i j f) =
      coordinateInterpolant i (min l j) f := by
  by_cases h : l ≤ j
  · simpa [Nat.min_eq_left h] using coordinateInterpolant_comp_coarsen i h f
  · have h' : j ≤ l := by omega
    simpa [Nat.min_eq_right h'] using coordinateInterpolant_comp_refine i h' f

theorem coordinateSamplingPiece_filter_same {d : ℕ} (i : Fin d)
    (target source : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateSamplingPiece i target (coordinateSamplingPiece i source f) =
      if target = source then coordinateSamplingPiece i source f else 0 := by
  cases target with
  | zero =>
      cases source with
      | zero =>
          simp only [coordinateSamplingPiece]
          rw [coordinateInterpolant_comp_min]
          simp
      | succ source =>
          simp only [coordinateSamplingPiece, coordinateInterpolant_sub]
          rw [coordinateInterpolant_comp_min, coordinateInterpolant_comp_min]
          simp
  | succ target =>
      cases source with
      | zero =>
          simp only [coordinateSamplingPiece, coordinateInterpolant_sub]
          rw [coordinateInterpolant_comp_min, coordinateInterpolant_comp_min]
          simp
      | succ source =>
          simp only [coordinateSamplingPiece, coordinateInterpolant_sub]
          rw [coordinateInterpolant_comp_min, coordinateInterpolant_comp_min,
            coordinateInterpolant_comp_min, coordinateInterpolant_comp_min]
          by_cases h : target = source
          · subst source
            simp [Nat.min_self, Nat.min_eq_left (Nat.le_succ target),
              Nat.min_eq_right (Nat.le_succ target)]
          · rcases lt_or_gt_of_ne h with hlt | hgt
            · have hst : target + 1 ≤ source := by omega
              simp [h, Nat.min_eq_left (show target ≤ source by omega),
                Nat.min_eq_left hst,
                Nat.min_eq_left (show target ≤ source + 1 by omega)]
            · have hts : source + 1 ≤ target := by omega
              simp [h, Nat.min_eq_right (show source ≤ target by omega),
                Nat.min_eq_right (show source ≤ target + 1 by omega),
                Nat.min_eq_right hts]

/-- An interpolation list commutes through a sampling difference on an axis
which is absent from that list. -/
theorem coordinateInterpolantList_commute_samplingPiece {d : ℕ}
    (is : List (Fin d)) (target source : Fin d → ℕ) (i : Fin d)
    (hi : ∀ k ∈ is, k ≠ i) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolantList is target (coordinateSamplingPiece i (source i) f) =
      coordinateSamplingPiece i (source i) (coordinateInterpolantList is target f) := by
  induction is with
  | nil => rfl
  | cons k ks ih =>
      have hki : k ≠ i := hi k (by simp)
      have htail : ∀ t ∈ ks, t ≠ i := by
        intro t ht
        exact hi t (by simp [ht])
      change coordinateInterpolant k (target k)
        (coordinateInterpolantList ks target
          (coordinateSamplingPiece i (source i) f)) = _
      rw [ih htail]
      exact coordinateInterpolant_commute_samplingPiece k i hki
        (target k) (source i) (coordinateInterpolantList ks target f)

/-- Filtering a tensor product difference by the matching tensor interpolant.
The list is required to contain no repeated coordinate. -/
theorem coordinateInterpolantList_filter_coordinateSamplingPieceList
    {d : ℕ} (is : List (Fin d)) (hnodup : is.Nodup)
    (target source : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolantList is target (coordinateSamplingPieceList is source f) =
      if ∀ i ∈ is, source i ≤ target i then
        coordinateSamplingPieceList is source f else 0 := by
  induction is with
  | nil => simp [coordinateInterpolantList, coordinateSamplingPieceList]
  | cons i is ih =>
      simp only [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hine, htailnodup⟩
      have hcomm : ∀ k ∈ is, k ≠ i := by
        intro k hk hki
        subst k
        exact hine hk
      change coordinateInterpolant i (target i)
        (coordinateInterpolantList is target
          (coordinateSamplingPiece i (source i)
            (coordinateSamplingPieceList is source f))) = _
      rw [coordinateInterpolantList_commute_samplingPiece is target source i hcomm
        (coordinateSamplingPieceList is source f)]
      rw [coordinateInterpolant_samplingPiece i (target i) (source i)
        (coordinateInterpolantList is target (coordinateSamplingPieceList is source f))]
      by_cases hi : source i ≤ target i
      · rw [if_pos hi]
        rw [ih htailnodup]
        by_cases htail : ∀ k ∈ is, source k ≤ target k
        · have hall : ∀ k ∈ i :: is, source k ≤ target k := by
            intro k hk
            simp only [List.mem_cons] at hk
            rcases hk with hki | hk
            · simpa [hki] using hi
            · exact htail k hk
          rw [if_pos htail, if_pos hall]
          rfl
        · simp [coordinateSamplingPiece_zero, htail]
      · rw [if_neg hi]
        simp [hi]

/-- A list of sampling differences on axes disjoint from a given axis commutes
through the difference on that axis. -/
private theorem coordinateSamplingPieceList_commute_samplingPiece {d : ℕ}
    (is : List (Fin d)) (levels : Fin d → ℕ) (i : Fin d)
    (hi : ∀ k ∈ is, k ≠ i) (j : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateSamplingPieceList is levels (coordinateSamplingPiece i j f) =
      coordinateSamplingPiece i j (coordinateSamplingPieceList is levels f) := by
  induction is with
  | nil => rfl
  | cons k ks ih =>
      have hki : k ≠ i := hi k (by simp)
      have htail : ∀ t ∈ ks, t ≠ i := by
        intro t ht
        exact hi t (by simp [ht])
      change coordinateSamplingPiece k (levels k)
        (coordinateSamplingPieceList ks levels
          (coordinateSamplingPiece i j f)) = _
      rw [ih htail]
      exact coordinateSamplingPiece_commute k i hki (levels k) j
        (coordinateSamplingPieceList ks levels f)

/-- Tensor hierarchical pieces form a coordinatewise disjoint family. -/
theorem coordinateSamplingPieceList_filter_same {d : ℕ}
    (is : List (Fin d)) (hnodup : is.Nodup)
    (target source : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateSamplingPieceList is target (coordinateSamplingPieceList is source f) =
      if ∀ i ∈ is, target i = source i then
        coordinateSamplingPieceList is source f else 0 := by
  classical
  induction is with
  | nil => simp [coordinateSamplingPieceList]
  | cons i is ih =>
      simp only [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hine, htailnodup⟩
      have hcomm : ∀ k ∈ is, k ≠ i := by
        intro k hk hki
        subst k
        exact hine hk
      change coordinateSamplingPiece i (target i)
        (coordinateSamplingPieceList is target
          (coordinateSamplingPiece i (source i)
            (coordinateSamplingPieceList is source f))) = _
      rw [coordinateSamplingPieceList_commute_samplingPiece is target i hcomm
        (source i) (coordinateSamplingPieceList is source f)]
      rw [ih htailnodup]
      by_cases htail : ∀ k ∈ is, target k = source k
      · rw [if_pos htail]
        by_cases hi : target i = source i
        · have hall : ∀ k ∈ i :: is, target k = source k := by
            intro k hk
            simp only [List.mem_cons] at hk
            rcases hk with hki | hk
            · simpa [hki] using hi
            · exact htail k hk
          rw [if_pos hall]
          simp [coordinateSamplingPieceList, coordinateSamplingPiece_filter_same, hi]
        · have hnot : ¬ (∀ k ∈ i :: is, target k = source k) := by
            intro hall
            exact hi (hall i (by simp))
          rw [if_neg hnot]
          simp [coordinateSamplingPieceList, coordinateSamplingPiece_filter_same, hi]
      · have hnot : ¬ (∀ k ∈ i :: is, target k = source k) := by
          intro hall
          exact htail (by
            intro k hk
            exact hall k (by simp [hk]))
        rw [if_neg htail, if_neg hnot]
        simp [coordinateSamplingPieceList, coordinateSamplingPiece_zero]

/-- A tensor difference applied to another tensor difference keeps only the
matching multi-index. -/
theorem coordinateSamplingPieceList_filter_same_eq {d : ℕ}
    (target source : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateSamplingPieceList (List.finRange d) target
        (coordinateSamplingPieceList (List.finRange d) source f) =
      if target = source then coordinateSamplingPieceList (List.finRange d) target f else 0 := by
  rw [coordinateSamplingPieceList_filter_same (List.finRange d)
    (List.nodup_finRange d) target source f]
  have hEq : (∀ i ∈ List.finRange d, target i = source i) ↔ target = source := by
    simp [funext_iff]
  simp only [hEq]
  by_cases h : target = source <;> simp [h]

/-- In dimension two the coordinate-list tensor piece is the manuscript's
named `tensorSamplingPiece2`. -/
theorem coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2
    (source : Fin 2 → ℕ) (f : UnitAddTorus (Fin 2) → ℂ) :
    coordinateSamplingPieceList (List.finRange 2) source f =
      tensorSamplingPiece2 (source 0) (source 1) f := by
  simp [coordinateSamplingPieceList, tensorSamplingPiece2, List.finRange]

/-- The d-dimensional tensor kernel-filter identity. -/
theorem tensorSamplingPiece_filter (d : ℕ) (target source : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolantList (List.finRange d) target
        (coordinateSamplingPieceList (List.finRange d) source f) =
      if ∀ i, source i ≤ target i then
        coordinateSamplingPieceList (List.finRange d) source f else 0 := by
  have hnodup : (List.finRange d).Nodup := List.nodup_finRange d
  simpa using coordinateInterpolantList_filter_coordinateSamplingPieceList
    (List.finRange d) hnodup target source f

/-- The multidimensional tensor sparse-grid interpolant, summed over all
admissible total levels. -/
def tensorSparseInterpolant (d N : ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  ∑ levels ∈ tensorSparseLevels d N,
    coordinateSamplingPieceList (List.finRange d) levels f

/-- Membership in the tensor sparse level set is exactly the total-level
constraint. -/
theorem mem_tensorSparseLevels_iff_sum_le {d N : ℕ} (levels : Fin d → ℕ) :
    levels ∈ tensorSparseLevels d N ↔ ∑ i, levels i ≤ N := by
  classical
  rw [tensorSparseLevels, Finset.mem_filter]
  constructor
  · intro h
    exact h.2
  · intro hsum
    refine ⟨?_, hsum⟩
    rw [Finset.mem_image]
    refine ⟨fun i => ⟨levels i, ?_⟩, Finset.mem_univ _, ?_⟩
    · have hle : levels i ≤ ∑ j, levels j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · funext i
      rfl

/-- The sparse interpolant retains a tensor hierarchical piece exactly when
its total level is in the sparse triangle. -/
theorem tensorSparseInterpolant_filter_piece {d N : ℕ}
    (source : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    tensorSparseInterpolant d N (coordinateSamplingPieceList (List.finRange d) source f) =
      if ∑ i, source i ≤ N then
        coordinateSamplingPieceList (List.finRange d) source f else 0 := by
  classical
  unfold tensorSparseInterpolant
  have hinner (target : Fin d → ℕ) :
      coordinateSamplingPieceList (List.finRange d) target
        (coordinateSamplingPieceList (List.finRange d) source f) =
        if target = source then coordinateSamplingPieceList (List.finRange d) source f else 0 := by
    rw [coordinateSamplingPieceList_filter_same (List.finRange d)
      (List.nodup_finRange d) target source f]
    have hEq : (∀ i ∈ List.finRange d, target i = source i) ↔ target = source := by
      simp [funext_iff]
    simp only [hEq]
  calc
    (∑ target ∈ tensorSparseLevels d N,
        coordinateSamplingPieceList (List.finRange d) target
          (coordinateSamplingPieceList (List.finRange d) source f)) =
      ∑ target ∈ tensorSparseLevels d N,
        if target = source then coordinateSamplingPieceList (List.finRange d) source f else 0 := by
          apply Finset.sum_congr rfl
          intro target htarget
          exact hinner target
    _ = if source ∈ tensorSparseLevels d N then
          coordinateSamplingPieceList (List.finRange d) source f else 0 := by
          rw [Finset.sum_ite_eq']
    _ = if ∑ i, source i ≤ N then
          coordinateSamplingPieceList (List.finRange d) source f else 0 := by
          simp only [mem_tensorSparseLevels_iff_sum_le]

/-- A finite sum of tensor sampling pieces is mapped by the sparse interpolant
to the subsum of levels of total degree at most `N`. -/
theorem tensorSparseInterpolant_filter_partialSum {d N : ℕ}
    (sources : Finset (Fin d → ℕ)) (f : UnitAddTorus (Fin d) → ℂ) :
    tensorSparseInterpolant d N
        (∑ source ∈ sources, coordinateSamplingPieceList (List.finRange d) source f) =
      ∑ source ∈ sources,
        if ∑ i, source i ≤ N then coordinateSamplingPieceList (List.finRange d) source f else 0 := by
  classical
  unfold tensorSparseInterpolant
  calc
    (∑ target ∈ tensorSparseLevels d N,
        coordinateSamplingPieceList (List.finRange d) target
          (∑ source ∈ sources, coordinateSamplingPieceList (List.finRange d) source f)) =
      ∑ target ∈ tensorSparseLevels d N,
        ∑ source ∈ sources,
          coordinateSamplingPieceList (List.finRange d) target
            (coordinateSamplingPieceList (List.finRange d) source f) := by
          apply Finset.sum_congr rfl
          intro target htarget
          exact coordinateSamplingPieceList_sum (List.finRange d) target sources
            (fun source => coordinateSamplingPieceList (List.finRange d) source f)
    _ = ∑ source ∈ sources,
          ∑ target ∈ tensorSparseLevels d N,
            coordinateSamplingPieceList (List.finRange d) target
              (coordinateSamplingPieceList (List.finRange d) source f) := by
          rw [Finset.sum_comm]
    _ = ∑ source ∈ sources,
          if source ∈ tensorSparseLevels d N then
            coordinateSamplingPieceList (List.finRange d) source f else 0 := by
          apply Finset.sum_congr rfl
          intro source hsource
          rw [Finset.sum_congr rfl]
          · rw [Finset.sum_ite_eq']
          · intro target htarget
            exact coordinateSamplingPieceList_filter_same_eq target source f
    _ = ∑ source ∈ sources,
          if ∑ i, source i ≤ N then
            coordinateSamplingPieceList (List.finRange d) source f else 0 := by
          simp only [mem_tensorSparseLevels_iff_sum_le]

end

end SparseGridCertificate
