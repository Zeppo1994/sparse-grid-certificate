import SparseGridCertificate.TrigSampling
import SparseGridCertificate.TrigAlias
import SparseGridCertificate.SamplingTensorExpansion

namespace SparseGridCertificate

open scoped BigOperators

private noncomputable def trigCoordinateDifferenceAddHom {d : ℕ} (i : Fin d) (j : ℕ) :
    (UnitAddTorus (Fin d) → ℂ) →+ (UnitAddTorus (Fin d) → ℂ) where
  toFun := trigCoordinateDifference j i
  map_zero' := by
    funext x
    cases j <;> simp [trigCoordinateDifference, trigCoordinate, trigInterpolant, trigSampleCoeff]
  map_add' := by simp

private noncomputable def trigCoordinateAddHom {d : ℕ} (i : Fin d) (j : ℕ) :
    (UnitAddTorus (Fin d) → ℂ) →+ (UnitAddTorus (Fin d) → ℂ) where
  toFun := trigCoordinate j i
  map_zero' := by funext x; simp [trigCoordinate, trigInterpolant, trigSampleCoeff]
  map_add' := by simp [trigCoordinate_add]

private def evalAt {X Y : Type*} [AddZeroClass Y] [Add Y] (x : X) : (X → Y) →+ Y where
  toFun := fun f => f x
  map_zero' := rfl
  map_add' := by intros; rfl

private def addHomEval {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    (f : X) (eval : X →+ Y) : ((X →+ X) →+ Y) where
  toFun := fun T => eval (T f)
  map_zero' := by simp
  map_add' := by intros; simp

private theorem list_foldl_finRange_eq_finFoldl {n : ℕ} {V : Type*}
    (A : Fin n → V → V) (x : V) :
    (List.finRange n).foldl (fun z i => A i z) x = Fin.foldl n (fun z i => A i z) x := by
  induction n generalizing x with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
      rw [List.finRange_succ]
      simp only [List.foldl_cons, List.foldl_map]
      rw [Fin.foldl_succ]
      change (List.finRange n).foldl (fun z i => A i.succ z) (A 0 x) =
        Fin.foldl n (fun z i => A i.succ z) (A 0 x)
      exact ih (fun i z => A i.succ z) (A 0 x)

private theorem finFoldl_map_sum {V : Type*} [AddCommMonoid V] {n : ℕ}
    (A : (i : Fin n) → V →+ V) {α : Type*} (s : Finset α)
    (g : α → V) :
    Fin.foldl n (fun z i => A i z) (∑ a ∈ s, g a) =
      ∑ a ∈ s, Fin.foldl n (fun z i => A i z) (g a) := by
  induction n generalizing s g with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
      rw [Fin.foldl_succ]
      change Fin.foldl n (fun z i => A i.succ z)
          (A 0 (∑ a ∈ s, g a)) = _
      rw [map_sum]
      rw [ih (fun i => A i.succ) s (fun a => A 0 (g a))]
      simp only [Fin.foldl_succ]

theorem sum_fin_foldl_addHom {V : Type*} [AddCommMonoid V] {n : ℕ} {I : Fin n → Type*}
    (s : (i : Fin n) → Finset (I i)) (A : (i : Fin n) → I i → V →+ V) (x : V) :
    ∑ k ∈ Fintype.piFinset s, Fin.foldl n (fun z i => A i (k i) z) x =
      Fin.foldl n (fun z i => ∑ a ∈ s i, A i a z) x := by
  classical
  induction n generalizing x with
  | zero =>
      rw [show Fintype.piFinset s = {default} from by simp, Finset.sum_singleton]
      simp [Fin.foldl_zero]
  | succ n ih =>
      have he := Finset.filter_piFinset_eq_map_consEquiv s (fun _ => True)
      simp only [Finset.filter_true] at he
      rw [he, Finset.sum_map, Finset.sum_product]
      simp only [Fin.foldl_succ]
      change (∑ a ∈ s 0, ∑ k ∈ Fintype.piFinset (Fin.tail s),
        Fin.foldl n (fun z i => A i.succ (k i) z) (A 0 a x)) = _
      let B : (i : Fin n) → V →+ V := fun i => ∑ a ∈ s i.succ, A i.succ a
      have htail (a : I 0) :
          (∑ k ∈ Fintype.piFinset (Fin.tail s),
            Fin.foldl n (fun z i => A i.succ (k i) z) (A 0 a x)) =
          Fin.foldl n (fun z i => B i z) (A 0 a x) := by
        simpa [B, Fin.tail] using ih (Fin.tail s) (fun i b => A i.succ b) (A 0 a x)
      rw [Finset.sum_congr rfl (fun a ha => htail a)]
      rw [← finFoldl_map_sum (fun i => B i) (s 0) (fun a => A 0 a x)]
      simp [B]

private theorem trigCoordinate_reproduces_of_node {d : ℕ} (j : ℕ) (i : Fin d)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (hx : x i ∈ trigNodes j) : trigCoordinate j i f x = f x := by
  obtain ⟨k, hk⟩ := hx
  unfold trigCoordinate
  rw [← hk]
  simpa [hk] using trigInterpolant_apply_node j
    (fun t => f (Function.update x i t)) k

private theorem trigCoordinateDifference_zero_of_finerNode {d : ℕ} {i : Fin d}
    {j w : ℕ} (hwj : w < j) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) (hx : x i ∈ trigNodes w) :
    trigCoordinateDifference j i f x = 0 := by
  have hcur := trigCoordinate_reproduces_of_node j i f x
    ((trigNodes_mono (Nat.le_of_lt hwj)) hx)
  have hprev : w ≤ j - 1 := by omega
  have hprior := trigCoordinate_reproduces_of_node (j - 1) i f x
    ((trigNodes_mono hprev) hx)
  have hj : j ≠ 0 := by omega
  simp [trigCoordinateDifference, hj, hcur, hprior]

private theorem trigCoordinateDifference_preserves_nodeZero {d : ℕ}
    {i i' : Fin d} (hii : i ≠ i') (j w : ℕ)
    (g : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (hx : x i ∈ trigNodes w)
    (hg : ∀ y, y i ∈ trigNodes w → g y = 0) :
    trigCoordinateDifference j i' g x = 0 := by
  have hz (m : ℕ) : trigCoordinate m i' g x = 0 := by
    let q : UnitAddCircle → ℂ := fun t => g (Function.update x i' t)
    have hq : ∀ k : Fin (2 ^ m), q (trigNode m k) = 0 := by
      intro k
      apply hg
      simpa [q, Function.update_of_ne hii] using hx
    have h := trigInterpolant_congr_samples m q 0 hq
    have hz' := congrFun h (x i')
    change trigInterpolant m q (x i') = 0
    rw [trigInterpolant_congr_samples m q 0 hq]
    simp [trigInterpolant, trigSampleCoeff]
  by_cases hj : j = 0
  · simp [trigCoordinateDifference, hj, hz 0]
  · simp [trigCoordinateDifference, hj, hz j, hz (j - 1)]

private theorem trigFold_preserves_nodeZero {d : ℕ} (l : List (Fin d))
    {i : Fin d} (hi : ∀ q ∈ l, q ≠ i) (v : Fin d → ℕ) (w : ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (hx : x i ∈ trigNodes w)
    (hf : ∀ y, y i ∈ trigNodes w → f y = 0) :
    l.foldl (fun g q => trigCoordinateDifference (v q) q g) f x = 0 := by
  induction l generalizing f with
  | nil => exact hf x hx
  | cons q l ih =>
      simp only [List.foldl_cons] at ⊢
      have hq : q ≠ i := hi q (by simp)
      have htail : ∀ r ∈ l, r ≠ i := by
        intro r hr
        exact hi r (by simp [hr])
      apply ih htail
      intro y hy
      exact trigCoordinateDifference_preserves_nodeZero (i := i) (i' := q)
        hq.symm (v q) w f y hy hf

private theorem trigFold_zero_of_nodeSlice {d : ℕ} (l : List (Fin d))
    (hnodup : l.Nodup) (v w : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) (hx : ∀ i, x i ∈ trigNodes (w i))
    (hbad : ∃ i ∈ l, w i < v i) :
    l.foldl (fun g i => trigCoordinateDifference (v i) i g) f x = 0 := by
  induction l generalizing f with
  | nil => simp at hbad
  | cons i l ih =>
      simp only [List.nodup_cons] at hnodup
      rcases hbad with ⟨q, hq, hlevel⟩
      simp only [List.mem_cons] at hq
      simp only [List.foldl_cons]
      by_cases hqi : q = i
      · subst q
        have hslice : ∀ y, y i ∈ trigNodes (w i) →
            trigCoordinateDifference (v i) i f y = 0 := by
          intro y hy
          exact trigCoordinateDifference_zero_of_finerNode hlevel (f := f) (x := y) hy
        apply trigFold_preserves_nodeZero (i := i) l (fun q hq => by
          intro hqi'
          exact hnodup.1 (hqi' ▸ hq)) v (w i)
          (trigCoordinateDifference (v i) i f) x (hx i) hslice
      · rcases hq with hhead | htailmem
        · exact (hqi hhead).elim
        · have htailbad : ∃ q ∈ l, w q < v q := ⟨q, htailmem, hlevel⟩
          have htail := ih hnodup.2 (trigCoordinateDifference (v i) i f) htailbad
          exact htail

private theorem trigCoordinateDifference_sum_eq_coordinate {d : ℕ}
    (i : Fin d) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), trigCoordinateDifferenceAddHom (d := d) i j) =
      trigCoordinateAddHom (d := d) i m := by
  ext f x
  calc
    (∑ j ∈ Finset.range (m + 1), trigCoordinateDifferenceAddHom i j) f x =
        ∑ j ∈ Finset.range (m + 1), trigCoordinateDifference j i f x := by
      simpa [addHomEval, evalAt, trigCoordinateDifferenceAddHom] using
        (map_sum (addHomEval f (evalAt x)) (Finset.range (m + 1))
          (fun j => trigCoordinateDifferenceAddHom i j))
    _ = trigCoordinate m i f x := by
      have hpoint (j : ℕ) :
          trigCoordinateDifference j i f x =
            trigDifference j (fun t => f (Function.update x i t)) (x i) := by
        cases j <;> simp [trigCoordinateDifference, trigCoordinate, trigDifference]
      rw [Finset.sum_congr rfl (fun j hj => hpoint j)]
      simpa [trigCoordinate] using
        (trigDifference_telescope m (fun t => f (Function.update x i t)) (x i))

private theorem finFoldl_fix_eval {V : Type*} {n : ℕ}
    (A : Fin n → V → V) (eval : V → ℂ)
    (hfix : ∀ i g, eval (A i g) = eval g) (f : V) :
    eval (Fin.foldl n (fun g i => A i g) f) = eval f := by
  induction n generalizing f with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
      rw [Fin.foldl_succ]
      change eval (Fin.foldl n (fun g i => A i.succ g) (A 0 f)) = eval f
      rw [ih (fun i => A i.succ) (fun i g => hfix i.succ g) (A 0 f)]
      exact hfix 0 f

/-- Trigonometric sparse-grid interpolation reproduces the data at every
node in the matching dyadic sparse grid, in arbitrary finite dimension. -/
theorem trigSparseGrid_apply_tensorSparseGridNode {d N : ℕ}
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (hx : x ∈ tensorSparseGridNodes d N) : trigSparseGrid N f x = f x := by
  classical
  obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hx
  have hsumw : (∑ i, w i) ≤ N := by
    have hw' : w ∈ tensorSparseLevels d N := hw
    simp only [tensorSparseLevels, Finset.mem_filter] at hw'
    exact hw'.2
  rcases Finset.mem_image.mp hxw with ⟨ks, _, rfl⟩
  have hnodes : ∀ i : Fin d, (tensorDyadicNode w ks) i ∈ trigNodes (w i) := by
    intro i
    exact ⟨ks i, (trigNode_eq_dyadicNode (w i) (ks i)).symm⟩
  let rect : Finset (Fin d → ℕ) := Fintype.piFinset fun i => Finset.range (w i + 1)
  have hrect : rect ⊆ trigIndexSet d N := by
    intro v hv
    have hle : ∀ i, v i ≤ w i := by
      intro i
      have hi := (Fintype.mem_piFinset.mp hv) i
      simp only [Finset.mem_range] at hi
      omega
    apply (mem_trigIndexSet v).2
    calc
      (∑ i, v i) ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => hle i
      _ ≤ N := hsumw
  have hterms (v : Fin d → ℕ) (hv : v ∈ trigIndexSet d N)
      (hnot : v ∉ rect) : trigTensorDifference v f (tensorDyadicNode w ks) = 0 := by
    have hbad : ∃ i, w i < v i := by
      by_contra hn
      have hle : ∀ i, v i ≤ w i := by
        intro i
        by_contra h
        exact hn ⟨i, Nat.lt_of_not_ge h⟩
      have hmem : v ∈ rect := by
        apply Fintype.mem_piFinset.mpr
        intro i
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i))
      exact hnot hmem
    obtain ⟨i, hi⟩ := hbad
    unfold trigTensorDifference
    apply trigFold_zero_of_nodeSlice (List.ofFn fun i : Fin d => i)
      (List.nodup_ofFn.mpr Function.injective_id) v w f (tensorDyadicNode w ks)
      hnodes
    exact ⟨i, by simp, hi⟩
  have hsum_subset :
      (∑ v ∈ trigIndexSet d N, trigTensorDifference v f (tensorDyadicNode w ks)) =
      ∑ v ∈ rect, trigTensorDifference v f (tensorDyadicNode w ks) := by
    symm
    apply Finset.sum_subset hrect
    intro v hv hnot
    exact hterms v hv hnot
  rw [trigSparseGrid, hsum_subset]
  have hrect_eval :
      (∑ v ∈ rect, trigTensorDifference v f) (tensorDyadicNode w ks) = f (tensorDyadicNode w ks) := by
    let A : (i : Fin d) → (j : ℕ) →
        (UnitAddTorus (Fin d) → ℂ) →+ (UnitAddTorus (Fin d) → ℂ) :=
      fun i j => trigCoordinateDifferenceAddHom i j
    have hsumop :
        (∑ v ∈ rect, Fin.foldl d (fun g i => A i (v i) g) f) =
          Fin.foldl d (fun g i => ∑ j ∈ Finset.range (w i + 1), A i j g) f := by
      simpa [rect, A] using
        (sum_fin_foldl_addHom (s := fun i => Finset.range (w i + 1))
          (A := fun i j => trigCoordinateDifferenceAddHom i j) f)
    have hcoord (i : Fin d) :
        (∑ j ∈ Finset.range (w i + 1), A i j) = trigCoordinateAddHom i (w i) := by
      simpa [A] using trigCoordinateDifference_sum_eq_coordinate i (w i)
    have hops :
        (fun g i => ∑ j ∈ Finset.range (w i + 1), A i j g) =
          (fun g i => trigCoordinateAddHom i (w i) g) := by
      funext g i
      funext x
      simpa [addHomEval, evalAt] using
        congrArg (addHomEval g (evalAt x)) (hcoord i)
    have hfold :
        (Fin.foldl d (fun g i => ∑ j ∈ Finset.range (w i + 1), A i j g) f)
            (tensorDyadicNode w ks) = f (tensorDyadicNode w ks) := by
      have hfix : ∀ i g,
          (trigCoordinate (w i) i g) (tensorDyadicNode w ks) =
            g (tensorDyadicNode w ks) := by
        intro i g
        exact trigCoordinate_reproduces_of_node (w i) i g (tensorDyadicNode w ks) (hnodes i)
      simpa [hops, trigCoordinateAddHom] using finFoldl_fix_eval
        (fun i g => trigCoordinate (w i) i g)
        (fun g => g (tensorDyadicNode w ks)) hfix f
    have hsumop_eval := congrArg (fun g : UnitAddTorus (Fin d) → ℂ => g (tensorDyadicNode w ks)) hsumop
    have hterm_rewrite :
        (∑ v ∈ rect, trigTensorDifference v f) =
          (∑ v ∈ rect, Fin.foldl d (fun g i => A i (v i) g) f) := by
      apply Finset.sum_congr rfl
      intro v hv
      funext y
      unfold trigTensorDifference
      change (List.ofFn (fun i : Fin d => i)).foldl
          (fun g i => trigCoordinateDifference (v i) i g) f y =
        Fin.foldl d (fun g i => trigCoordinateDifference (v i) i g) f y
      have hlist : List.ofFn (fun i : Fin d => i) = List.finRange d := List.ofFn_id d
      rw [hlist]
      exact congrFun (list_foldl_finRange_eq_finFoldl
        (A := fun i g => trigCoordinateDifference (v i) i g) f) y
    have hterm_rewrite_eval := congrFun hterm_rewrite (tensorDyadicNode w ks)
    exact hterm_rewrite_eval.trans (hsumop_eval.trans hfold)
  simpa using hrect_eval

end SparseGridCertificate
