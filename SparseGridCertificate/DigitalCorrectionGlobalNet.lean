import SparseGridCertificate.DigitalCorrectionQuadratureActual
import SparseGridCertificate.TensorCorrectionSampling

namespace SparseGridCertificate

open Polynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
noncomputable local instance globalNetFaureFintype (a : ℕ) :
    Fintype (FaureField a) := Fintype.ofFinite (FaureField a)

/-- Polynomial indices of the global Faure net lying in a prescribed binary
parent box. -/
abbrev faureGlobalParentFiberAt {d a m : ℕ} (ell : Fin d → ℕ)
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (hbits : ∀ i, ell i ≤ m * a)
    (parent : DyadicIndex ell) :=
  {p : Polynomial.degreeLT (FaureField a) m //
    faureHeadCellEquiv ell (faureBinarySampleHead ha hd ell hbits p) = parent}

/-- Exact parent occupancy of the global Faure net. -/
theorem faureGlobalParentFiber_card {d a m : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (ell : Fin d → ℕ)
    (hbudget : (∑ i, ell i) + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, ell i ≤ m * a) (parent : DyadicIndex ell) :
    Fintype.card (faureGlobalParentFiberAt ell ha hd hbits parent) =
      2 ^ (a * m - ∑ i, ell i) := by
  classical
  let e := faureHeadCellEquiv ell
  let head := e.symm parent
  have hiff (p : Polynomial.degreeLT (FaureField a) m) :
      e (faureBinarySampleHead ha hd ell hbits p) = parent ↔
        faureBinarySampleHead ha hd ell hbits p = head := by
    constructor
    · intro h
      apply e.injective
      simpa [head] using h
    · intro h
      calc
        e (faureBinarySampleHead ha hd ell hbits p) = e (e.symm parent) := by simpa [head] using congrArg e h
        _ = parent := e.apply_symm_apply parent
  rw [Fintype.card_congr (subtypeIffEquiv hiff)]
  exact faureBinarySampleHead_fiber_card ha hd ell hbudget hbits head

/-- A global digital-net point on the torus. -/
noncomputable def faureGlobalDigitalPoint {d a m : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (p : Polynomial.degreeLT (FaureField a) m) : UnitAddTorus (Fin d) :=
  fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
    (faureFieldEncoding ha) p (fun _ => 0) (fun _ => 0) i

/-- Absolute binary cell numbers of the unplaced global Faure net. -/
noncomputable def faureGlobalCellNumbers {d a m : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (ell : Fin d → ℕ)
    (p : Polynomial.degreeLT (FaureField a) m) : Fin d → ℕ :=
  fun i => dyadicCellNumber (ell i) (faureGlobalDigitalPoint ha hd p i)

/-- Every global dyadic box of total level within the Faure budget has exactly
the same number of polynomial points. -/
theorem faureGlobalCellNumbers_fiber_card {d a m : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (ell : Fin d → ℕ)
    (hbudget : (∑ i, ell i) + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, ell i ≤ m * a) (target : LocalDyadicChildren ell) :
    Fintype.card {p : Polynomial.degreeLT (FaureField a) m //
      faureGlobalCellNumbers ha hd ell p = (fun i => (target i).val)} =
      2 ^ (a * m - ∑ i, ell i) := by
  classical
  let e := faureHeadCellEquiv ell
  let head := e.symm target
  have hcode : placedBinaryCellNumber ell (fun _ => 0) (fun _ => 0) head =
      fun i => (target i).val := by
    funext i
    have hi := congrArg (fun child : LocalDyadicChildren ell => (child i).val)
      (e.apply_symm_apply target)
    change binaryWordCode (List.ofFn (head i)) = (target i).val at hi
    simpa [placedBinaryCellNumber] using hi
  have hiff (p : Polynomial.degreeLT (FaureField a) m) :
      faureGlobalCellNumbers ha hd ell p = (fun i => (target i).val) ↔
        faureBinarySampleHead ha hd ell hbits p = head := by
    have hb := placedFaureCell_eq_binaryHead_iff ha hd (fun _ => 0)
      (fun _ => 0) ell p head hbits
    have hglobal : faureGlobalCellNumbers ha hd ell p =
        placedPolynomialDigitalCellNumbers (faureNodes ha hd) a m
          (faureFieldEncoding ha) p (fun _ => 0) (fun _ => 0) ell := by
      funext i
      simp [faureGlobalCellNumbers, faureGlobalDigitalPoint,
        placedPolynomialDigitalCellNumbers, placedPolynomialDigitalPoint]
    constructor
    · intro h
      apply (hb).1
      rw [← hglobal]
      exact h.trans hcode.symm
    · intro h
      have h' := (hb).2 h
      rw [hglobal]
      exact h'.trans hcode
  rw [Fintype.card_congr (subtypeIffEquiv hiff)]
  exact faureBinarySampleHead_fiber_card ha hd ell hbudget hbits head

/-- Polynomial indices whose global net point lies in a fixed dyadic parent. -/
abbrev FaureGlobalCellParentFiber {d a m : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (level : Fin d → ℕ) (parent : DyadicIndex level) :=
  {p : Polynomial.degreeLT (FaureField a) m //
    faureGlobalCellNumbers ha hd level p = fun i => (parent i).val}

/-- The exact number of global Faure points in each dyadic parent. -/
theorem faureGlobalCellParentFiber_card {d a m : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (level : Fin d → ℕ)
    (hbudget : (∑ i, level i) + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, level i ≤ m * a) (parent : DyadicIndex level) :
    Fintype.card (FaureGlobalCellParentFiber (m := m) ha hd level parent) =
      2 ^ (a * m - ∑ i, level i) :=
  faureGlobalCellNumbers_fiber_card ha hd level hbudget hbits parent

/-- Pivot rounding preserves the global net's dyadic labels whenever the
additional coordinate levels sum to at most its rounding budget. -/
theorem faureGlobalPivotRound_cellNumbers_eq {d a m N n : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (extra : Fin d → ℕ) (hextra : (∑ i, extra i) ≤ n)
    (p : Polynomial.degreeLT (FaureField a) m) :
    ∀ i, dyadicCellNumber (block.shape N i + extra i)
        (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p) i) =
      faureGlobalCellNumbers ha hd (fun i => block.shape N i + extra i) p i := by
  intro i
  by_cases hi : i = block.pivot
  · subst i
    have hsingle : extra block.pivot ≤ ∑ j, extra j :=
      Finset.single_le_sum (f := fun j => extra j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    have hlevel : block.shape N block.pivot + extra block.pivot ≤
        block.shape N block.pivot + n := Nat.add_le_add_left (hsingle.trans hextra) _
    simpa [faurePivotRound, faureGlobalCellNumbers, faureGlobalDigitalPoint] using
      dyadicCellNumber_leftEndpoint_coarsen hlevel
        (faureGlobalDigitalPoint ha hd p block.pivot)
  · simp [faurePivotRound, faureGlobalCellNumbers, faureGlobalDigitalPoint,
      Function.update_of_ne hi]

/-- Quotient of a parent-local absolute cell index recovers its parent label. -/
theorem dyadicParentLocalIndex_div {d : ℕ} (level ell : Fin d → ℕ)
    (parent : DyadicIndex level) (child : LocalDyadicChildren ell) (i : Fin d) :
    (dyadicParentLocalIndex level ell parent child i).val / 2 ^ ell i =
      (parent i).val := by
  change ((parent i).val * 2 ^ ell i + (child i).val) / 2 ^ ell i = _
  rw [Nat.mul_comm, Nat.add_comm]
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  simp [Nat.div_eq_of_lt (child i).isLt]

/-- The point obtained by rounding the global net's pivot remains in its
parent box. -/
theorem faureGlobalRounded_parentCell {d a m N n : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N))
    (p : FaureGlobalCellParentFiber (m := m) ha hd (block.shape N) parent) :
    ∀ i, dyadicCellNumber (block.shape N i)
      (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p.1) i) = (parent i).val := by
  have hr := faureGlobalPivotRound_cellNumbers_eq (N := N) (n := n) ha hd block (fun _ => 0)
    (by simp) p.1
  intro i
  have h := p.2
  have hi := congrFun h i
  simpa [faureGlobalCellNumbers] using (hr i).trans hi

/-- The subset of the global parent fiber that lands in one relative child. -/
abbrev FaureGlobalParentChildFiber {d a m N n : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N)) (ell : Fin d → ℕ)
    (child : LocalDyadicChildren ell) :=
  {p : Polynomial.degreeLT (FaureField a) m //
    faureGlobalCellNumbers ha hd (block.shape N) p = (fun i => (parent i).val) ∧
    dyadicParentLocalCellIndex (block.shape N) ell parent
      (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p)) = child}

/-- Every child of a selected global parent contains the same number of
rounded Faure points, as long as its total extra resolution is at most n. -/
theorem faureGlobalParentChildFiber_card {d a m N n : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N)) (ell : Fin d → ℕ)
    (hlevel : (∑ i, ell i) ≤ n)
    (hbudget : (∑ i : Fin d, (block.shape N i + ell i)) + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, block.shape N i + ell i ≤ m * a)
    (child : LocalDyadicChildren ell) :
    Fintype.card (FaureGlobalParentChildFiber (m := m) (n := n) ha hd block parent ell child) =
      2 ^ (a * m - ∑ i : Fin d, (block.shape N i + ell i)) := by
  classical
  let level := block.shape N
  let fine := fun i => level i + ell i
  let target := dyadicParentLocalIndex level ell parent child
  have hiff (p : Polynomial.degreeLT (FaureField a) m) :
      (faureGlobalCellNumbers ha hd level p = (fun i => (parent i).val) ∧
        dyadicParentLocalCellIndex level ell parent
          (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p)) = child) ↔
      faureGlobalCellNumbers ha hd fine p = (fun i => (target i).val) := by
    constructor
    · rintro ⟨hp, hc⟩
      have hround := faureGlobalPivotRound_cellNumbers_eq (N := N) (n := n)
        ha hd block ell hlevel p
      have hparent : ∀ i, dyadicCellNumber (level i)
          (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p) i) = (parent i).val := by
        have hr0 := faureGlobalPivotRound_cellNumbers_eq (N := N) (n := n)
          ha hd block (fun _ => 0) (by simp) p
        intro i
        have hi := congrFun hp i
        simpa [faureGlobalCellNumbers] using (hr0 i).trans hi
      have hlocal := (dyadicParentLocalCellIndex_eq_iff level ell parent
        (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p)) hparent child).mp hc
      funext i
      have hi := congrFun hlocal i
      have hr := hround i
      simpa [faureGlobalCellNumbers, fine, target, dyadicParentLocalIndex] using hr.symm.trans hi
    · intro hf
      have hquot : ∀ i, dyadicCellNumber (level i)
          (faureGlobalDigitalPoint ha hd p i) = (parent i).val := by
        intro i
        have hcoarsen := dyadicCellNumber_coarsen (l := level i)
          (j := fine i) (by dsimp [fine]; omega) (faureGlobalDigitalPoint ha hd p i)
        have hi := congrFun hf i
        change dyadicCellNumber (fine i) (faureGlobalDigitalPoint ha hd p i) =
          (target i).val at hi
        have hdiff : fine i - level i = ell i := by simp [fine, level]
        rw [hdiff, hi] at hcoarsen
        calc
          dyadicCellNumber (level i) (faureGlobalDigitalPoint ha hd p i) =
              (target i).val / 2 ^ ell i := hcoarsen
          _ = (parent i).val := dyadicParentLocalIndex_div level ell parent child i
      have hp : faureGlobalCellNumbers ha hd level p = (fun i => (parent i).val) := by
        funext i
        simpa [faureGlobalCellNumbers] using hquot i
      have hround := faureGlobalPivotRound_cellNumbers_eq (N := N) (n := n)
        ha hd block ell hlevel p
      have hparent : ∀ i, dyadicCellNumber (level i)
          (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p) i) = (parent i).val := by
        have hr0 := faureGlobalPivotRound_cellNumbers_eq (N := N) (n := n)
          ha hd block (fun _ => 0) (by simp) p
        intro i
        have hi := congrFun hp i
        simpa [faureGlobalCellNumbers] using (hr0 i).trans hi
      have hlocal : dyadicParentLocalCellIndex level ell parent
          (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p)) = child := by
        apply (dyadicParentLocalCellIndex_eq_iff level ell parent
          (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p)) hparent child).2
        funext i
        have hi := congrFun hf i
        have hr := hround i
        simpa [faureGlobalCellNumbers, fine, target, dyadicParentLocalIndex] using hr.trans hi
      exact ⟨hp, hlocal⟩
  rw [Fintype.card_congr (subtypeIffEquiv hiff)]
  exact faureGlobalCellNumbers_fiber_card ha hd fine hbudget hbits target

/-- Exact step-function averaging on one parent using the shared global net,
filtered by that parent. -/
theorem faureGlobalParentStep_average_exact {d a m N n : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N)) (ell : Fin d → ℕ)
    (hlevel : (∑ i, ell i) ≤ n)
    (hbudget : (∑ i : Fin d, (block.shape N i + ell i)) + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, block.shape N i + ell i ≤ m * a)
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : LocalDyadicChildren ell → E) :
    (1 / (Fintype.card (FaureGlobalCellParentFiber (m := m) ha hd
        (block.shape N) parent) : ℝ)) •
      ∑ p : FaureGlobalCellParentFiber (m := m) ha hd (block.shape N) parent,
        g (dyadicParentLocalCellIndex (block.shape N) ell parent
          (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p.1))) =
      (1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) • ∑ child, g child := by
  classical
  let level := block.shape N
  let I := FaureGlobalCellParentFiber (m := m) ha hd level parent
  let C := LocalDyadicChildren ell
  let sampleCell (p : I) := dyadicParentLocalCellIndex level ell parent
    (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p.1))
  have hcard (child : C) : Fintype.card {p : I // sampleCell p = child} =
      2 ^ (a * m - ∑ i : Fin d, (level i + ell i)) := by
    let childFiber := FaureGlobalParentChildFiber (m := m) (n := n) ha hd block parent ell child
    have hcardEq : Fintype.card {p : I // sampleCell p = child} = Fintype.card childFiber := by
      apply Fintype.card_congr
      refine Equiv.mk ?_ ?_ ?_ ?_
      · intro p
        exact ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      · intro p
        exact ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      · intro p
        rfl
      · intro p
        rfl
    rw [hcardEq]
    exact faureGlobalParentChildFiber_card ha hd block parent ell hlevel hbudget hbits child
  have hparentBudget : (∑ i, level i) + d * (a - 1) ≤ a * m := by
    have hsum : (∑ i, level i) ≤ ∑ i : Fin d, (level i + ell i) := by
      calc
        _ ≤ ∑ i, (level i + ell i) := Finset.sum_le_sum fun i _ => Nat.le_add_right _ _
        _ = _ := rfl
    calc
      (∑ i, level i) + d * (a - 1) ≤
          (∑ i : Fin d, (level i + ell i)) + d * (a - 1) := Nat.add_le_add_right hsum _
      _ ≤ a * m := hbudget
  have hlevelTotal : (∑ i, level i) ≤ a * m := by
    have hsum : (∑ i, level i) ≤ ∑ i : Fin d, (level i + ell i) := by
      calc
        _ ≤ ∑ i, (level i + ell i) := Finset.sum_le_sum fun i _ => Nat.le_add_right _ _
        _ = _ := rfl
    omega
  have hparentBits : ∀ i, level i ≤ m * a := by
    intro i
    have hsingle : level i ≤ ∑ j, level j := Finset.single_le_sum
      (f := fun j => level j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    calc
      level i ≤ ∑ j, level j := hsingle
      _ ≤ a * m := hlevelTotal
      _ = m * a := Nat.mul_comm _ _
  have hIcard : Fintype.card I = 2 ^ (a * m - ∑ i, level i) := by
    exact faureGlobalCellParentFiber_card ha hd level hparentBudget hparentBits parent
  have hIcardReal : (Fintype.card I : ℝ) = (2 : ℝ) ^ (a * m - ∑ i, level i) := by
    exact_mod_cast hIcard
  have hI : Nonempty I := Fintype.card_pos_iff.mp (by rw [hIcard]; positivity)
  letI : Nonempty I := hI
  letI : Nonempty C := inferInstance
  have havg := average_comp_of_constant_fiber_card sampleCell
    (2 ^ (a * m - ∑ i : Fin d, (level i + ell i))) hcard g
  have hcoef : ((2 : ℝ) ^ (a * m - ∑ i, level i))⁻¹ =
      1 / (Fintype.card I : ℝ) := by
    rw [hIcardReal]
    simp [one_div]
  rw [← hcoef] at havg
  rw [hIcardReal]
  simpa [I, C, sampleCell, Finset.sum_add_distrib] using havg

/-- Exact cell average of an actual fine dyadic table using the shared global
Faure net filtered by the parent box. -/
theorem faureGlobalParentDyadicTable_average_exact {d a m N n : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N)) (ell : Fin d → ℕ)
    (hlevel : (∑ i, ell i) ≤ n)
    (hbudget : (∑ i : Fin d, (block.shape N i + ell i)) + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, block.shape N i + ell i ≤ m * a)
    (table : DyadicTable (fun i => block.shape N i + ell i)) :
    (1 / (Fintype.card (FaureGlobalCellParentFiber (m := m) ha hd
        (block.shape N) parent) : ℝ)) •
      ∑ p : FaureGlobalCellParentFiber (m := m) ha hd (block.shape N) parent,
        dyadicTableFunction table
          (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p.1)) =
      averageDyadicTable (block.shape N) table (tensorDyadicNode (block.shape N) parent) := by
  classical
  let level := block.shape N
  let roundedPoint (p : Polynomial.degreeLT (FaureField a) m) :=
    faurePivotRound N block n (faureGlobalDigitalPoint ha hd p)
  let sampleCell (p : FaureGlobalCellParentFiber (m := m) ha hd level parent) :=
    dyadicParentLocalCellIndex level ell parent (roundedPoint p.1)
  let step (child : LocalDyadicChildren ell) :=
    table (dyadicParentLocalIndex level ell parent child)
  have hparent (p : FaureGlobalCellParentFiber (m := m) ha hd level parent) :
      ∀ i, dyadicCellNumber (level i) (roundedPoint p.1 i) = (parent i).val :=
    faureGlobalRounded_parentCell ha hd block parent p
  have hsample (p : FaureGlobalCellParentFiber (m := m) ha hd level parent) :
      step (sampleCell p) = dyadicTableFunction table (roundedPoint p.1) := by
    dsimp [step, sampleCell, roundedPoint, dyadicTableFunction]
    congr 1
    funext i
    apply Fin.ext
    have hlocal := (dyadicParentLocalCellIndex_eq_iff level ell parent
      (roundedPoint p.1) (hparent p) (sampleCell p)).mp rfl
    rw [← congrFun hlocal i]
    rfl
  have hlocal := faureGlobalParentStep_average_exact ha hd block parent ell
    hlevel hbudget hbits step
  have harray :
      (∑ p : FaureGlobalCellParentFiber (m := m) ha hd level parent,
          dyadicTableFunction table (roundedPoint p.1)) =
        ∑ p, step (sampleCell p) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact (hsample p).symm
  have hC : Fintype.card (LocalDyadicChildren ell) = 2 ^ (∑ i, ell i) := by
    simp [LocalDyadicChildren, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum]
  have hcoeff : (↑(1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) : ℂ) =
      ((2 : ℂ) ^ (∑ i, ell i))⁻¹ := by
    have hcard : (Fintype.card (LocalDyadicChildren ell) : ℝ) =
        (2 : ℝ) ^ (∑ i, ell i) := by exact_mod_cast hC
    rw [hcard, one_div]
    norm_cast
    simp
  have hmean :
      (1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) • ∑ child, step child =
        averageDyadicTable level table (tensorDyadicNode level parent) := by
    rw [Complex.real_smul, hcoeff]
    symm
    exact averageDyadicTable_eq_dyadicParentLocalMean level ell parent table
  calc
    _ = (1 / (Fintype.card (FaureGlobalCellParentFiber (m := m) ha hd level parent) : ℝ)) •
          ∑ p : FaureGlobalCellParentFiber (m := m) ha hd level parent, step (sampleCell p) := by
      rw [harray]
    _ = (1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) • ∑ child, step child := hlocal
    _ = _ := hmean

/-- Coarse child label obtained by deleting the finest additional bits. -/
def faureGlobalChildCoarsen {d : ℕ} (ell coarse : Fin d → ℕ)
    (hcoarse : ∀ i, coarse i ≤ ell i) (child : LocalDyadicChildren ell) :
    LocalDyadicChildren coarse := fun i =>
  ⟨(child i).val / 2 ^ (ell i - coarse i), by
    have hpow : 2 ^ (ell i - coarse i) * 2 ^ coarse i = 2 ^ ell i := by
      calc
        _ = 2 ^ (coarse i + (ell i - coarse i)) := by rw [pow_add, Nat.mul_comm]
        _ = 2 ^ ell i := by rw [Nat.add_sub_of_le (hcoarse i)]
    have hlt : (child i).val < 2 ^ (ell i - coarse i) * 2 ^ coarse i := by
      simpa [hpow] using (child i).isLt
    exact Nat.div_lt_of_lt_mul hlt⟩

private theorem faureGlobalParentLocalIndex_div {d : ℕ} (level ell coarse : Fin d → ℕ)
    (hcoarse : ∀ i, coarse i ≤ ell i) (parent : DyadicIndex level)
    (child : LocalDyadicChildren ell) (i : Fin d) :
    (dyadicParentLocalIndex level ell parent child i).val / 2 ^ (ell i - coarse i) =
      (dyadicParentLocalIndex level coarse parent
        (faureGlobalChildCoarsen ell coarse hcoarse child) i).val := by
  have hpow : 2 ^ ell i = 2 ^ coarse i * 2 ^ (ell i - coarse i) := by
    calc
      _ = 2 ^ (coarse i + (ell i - coarse i)) := by rw [Nat.add_sub_of_le (hcoarse i)]
      _ = _ := by rw [pow_add]
  let c := (child i).val
  have hnum : (parent i).val * 2 ^ ell i + c =
      c + 2 ^ (ell i - coarse i) * ((parent i).val * 2 ^ coarse i) := by
    rw [hpow]
    ring
  change ((parent i).val * 2 ^ ell i + c) / 2 ^ (ell i - coarse i) =
    (parent i).val * 2 ^ coarse i +
      c / 2 ^ (ell i - coarse i)
  rw [hnum]
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  simp [faureGlobalChildCoarsen, c, Nat.add_comm]

/-- A fine global parent-child fiber injects into the corresponding coarser
parent-child fiber. -/
theorem faureGlobalParentChildFiber_card_le_finer {d a m N n : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N)) (ell coarse : Fin d → ℕ)
    (hcoarse : ∀ i, coarse i ≤ ell i)
    (hcoarseTotal : (∑ i, coarse i) ≤ n)
    (hbudget : (∑ i : Fin d, (block.shape N i + coarse i)) + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, block.shape N i + coarse i ≤ m * a)
    (child : LocalDyadicChildren ell) :
    Fintype.card (FaureGlobalParentChildFiber (m := m) (n := n)
      ha hd block parent ell child) ≤
      2 ^ (a * m - ∑ i : Fin d, (block.shape N i + coarse i)) := by
  classical
  let level := block.shape N
  let projected := faureGlobalChildCoarsen ell coarse hcoarse child
  let coarseFiber := FaureGlobalParentChildFiber (m := m) (n := n)
    ha hd block parent coarse projected
  let inj : FaureGlobalParentChildFiber (m := m) (n := n) ha hd block parent ell child → coarseFiber :=
    fun p => ⟨p.1, by
      refine ⟨p.2.1, ?_⟩
      have hparent := faureGlobalRounded_parentCell (n := n) ha hd block parent
        ⟨p.1, p.2.1⟩
      have hlocal := (dyadicParentLocalCellIndex_eq_iff level ell parent
        (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p.1)) hparent child).mp p.2.2
      apply (dyadicParentLocalCellIndex_eq_iff level coarse parent
        (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p.1)) hparent projected).2
      funext i
      have hcoarsen := dyadicCellNumber_coarsen
        (l := level i + coarse i) (j := level i + ell i)
        (Nat.add_le_add_left (hcoarse i) _) (faurePivotRound N block n
          (faureGlobalDigitalPoint ha hd p.1) i)
      have hdiff : (level i + ell i) - (level i + coarse i) = ell i - coarse i := by omega
      rw [hdiff] at hcoarsen
      have hi := congrFun hlocal i
      have hdiv := faureGlobalParentLocalIndex_div level ell coarse hcoarse parent child i
      calc
        dyadicCellNumber (level i + coarse i)
            (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p.1) i) =
            dyadicCellNumber (level i + ell i)
              (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p.1) i) /
                2 ^ (ell i - coarse i) := hcoarsen
        _ = (dyadicParentLocalIndex level ell parent child i).val /
              2 ^ (ell i - coarse i) := by rw [hi]
        _ = (dyadicParentLocalIndex level coarse parent projected i).val := hdiv
    ⟩
  have hinj : Function.Injective inj := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun z => z.1) hpq
  have hcoarseExact := faureGlobalParentChildFiber_card ha hd block parent coarse
    hcoarseTotal hbudget hbits projected
  exact (Fintype.card_le_of_injective inj hinj).trans_eq hcoarseExact

/-- Quantitative higher-resolution quadrature for one parent filtered from a
single shared global Faure net. -/
theorem faureGlobalParentStep_finer_quadrature_error_bound {d a m N q n : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N)) (ell : Fin d → ℕ)
    (hq : q = ∑ i, ell i) (hnq : n < q)
    (hbudget : (∑ i : Fin d, (block.shape N i + faureCoarseLevels ell n q hq i)) +
        d * (a - 1) ≤ a * m)
    (hbits : ∀ i, block.shape N i + faureCoarseLevels ell n q hq i ≤ m * a)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (g : LocalDyadicChildren ell → E) {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖(1 / (Fintype.card (FaureGlobalCellParentFiber (m := m) ha hd
        (block.shape N) parent) : ℝ)) •
        ∑ p : FaureGlobalCellParentFiber (m := m) ha hd (block.shape N) parent,
          g (dyadicParentLocalCellIndex (block.shape N) ell parent
            (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p.1))) -
      (1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) • ∑ child, g child‖ ≤
      2 * ((2 : ℝ) ^ (q - n + d)) ^ (1 / σ) *
        ((∑ child, ‖g child‖ ^ σ) /
          (Fintype.card (LocalDyadicChildren ell) : ℝ)) ^ (1 / σ) := by
  classical
  let level := block.shape N
  let coarse := faureCoarseLevels ell n q hq
  let I := FaureGlobalCellParentFiber (m := m) ha hd level parent
  let C := LocalDyadicChildren ell
  let sampleCell (p : I) := dyadicParentLocalCellIndex level ell parent
    (faurePivotRound N block n (faureGlobalDigitalPoint ha hd p.1))
  let fiberBound := 2 ^ (a * m - ∑ i : Fin d, (level i + coarse i))
  have hqpos : 0 < q := by omega
  have hlevels := faureCoarseLevels_sum_bounds ell n q hq (by omega) hqpos
  have hcoarse (i : Fin d) : coarse i ≤ ell i := by
    have hnum : ell i * n ≤ ell i * q := Nat.mul_le_mul_left _ (by omega)
    have hdiv := Nat.div_mul_le_self (ell i * n) q
    have hmul : q * (ell i * n / q) ≤ q * ell i := by
      calc
        _ = (ell i * n / q) * q := by ring
        _ ≤ ell i * n := hdiv
        _ ≤ ell i * q := hnum
        _ = q * ell i := by ring
    exact Nat.le_of_mul_le_mul_left (by simpa [coarse, faureCoarseLevels] using hmul) hqpos
  have hfineCoarse :
      (∑ i : Fin d, (level i + coarse i)) = (∑ i, level i) + ∑ i, coarse i := by
    rw [Finset.sum_add_distrib]
  have hparentBudget : (∑ i, level i) + d * (a - 1) ≤ a * m := by
    have hsum : (∑ i, level i) ≤ ∑ i : Fin d, (level i + coarse i) := by
      calc
        _ ≤ ∑ i, (level i + coarse i) := Finset.sum_le_sum fun i _ => Nat.le_add_right _ _
        _ = _ := rfl
    calc
      (∑ i, level i) + d * (a - 1) ≤
          (∑ i : Fin d, (level i + coarse i)) + d * (a - 1) := Nat.add_le_add_right hsum _
      _ ≤ a * m := hbudget
  have hparentBits : ∀ i, level i ≤ m * a := by
    intro i
    have hsingle : level i ≤ ∑ j, level j := Finset.single_le_sum
      (f := fun j => level j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hsum : (∑ j, level j) ≤ ∑ j : Fin d, (level j + coarse j) := by
      calc
        _ ≤ ∑ j, (level j + coarse j) := Finset.sum_le_sum fun j _ => Nat.le_add_right _ _
        _ = _ := rfl
    calc
      level i ≤ ∑ j, level j := hsingle
      _ ≤ ∑ j : Fin d, (level j + coarse j) := hsum
      _ ≤ (∑ j : Fin d, (level j + coarse j)) + d * (a - 1) :=
        Nat.le_add_right _ _
      _ ≤ a * m := hbudget
      _ = m * a := Nat.mul_comm _ _
  have hcardI : Fintype.card I = 2 ^ (a * m - ∑ i, level i) :=
    faureGlobalCellParentFiber_card ha hd level hparentBudget hparentBits parent
  have hcardIReal : (Fintype.card I : ℝ) = (2 : ℝ) ^ (a * m - ∑ i, level i) := by
    exact_mod_cast hcardI
  have hcardC : (Fintype.card C : ℝ) = (2 : ℝ) ^ q := by
    exact_mod_cast (by
      simp [C, LocalDyadicChildren, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, hq])
  have hfiber (child : C) : Fintype.card {p : I // sampleCell p = child} ≤ fiberBound := by
    let childFiber := FaureGlobalParentChildFiber (m := m) (n := n) ha hd block parent ell child
    have hcardEq : Fintype.card {p : I // sampleCell p = child} = Fintype.card childFiber := by
      apply Fintype.card_congr
      refine Equiv.mk ?_ ?_ ?_ ?_
      · intro p
        exact ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      · intro p
        exact ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      · intro p
        rfl
      · intro p
        rfl
    rw [hcardEq]
    exact faureGlobalParentChildFiber_card_le_finer ha hd block parent ell coarse
      hcoarse (by simpa [coarse, faureCoarseLevels] using hlevels.2)
      hbudget hbits child
  have hfactor :
      ((fiberBound : ℝ) * (2 : ℝ) ^ q) / (2 : ℝ) ^ (a * m - ∑ i, level i) ≤
        (2 : ℝ) ^ (q - ∑ i, coarse i) := by
    have hsumcoarse : (∑ i, coarse i) ≤ q := hlevels.2.trans (Nat.le_of_lt hnq)
    have hbudgetSub : (∑ i, level i) + ∑ i, coarse i ≤ a * m := by
      have h : (∑ i : Fin d, (level i + coarse i)) + d * (a - 1) ≤ a * m := by
        simpa [level, coarse] using hbudget
      rw [hfineCoarse] at h
      omega
    have hexp :
        (a * m - ((∑ i, level i) + ∑ i, coarse i)) + q =
          (a * m - ∑ i, level i) + (q - ∑ i, coarse i) := by omega
    have hpow : ((2 : ℝ) ^ (a * m - ((∑ i, level i) + ∑ i, coarse i)) *
        (2 : ℝ) ^ q) / (2 : ℝ) ^ (a * m - ∑ i, level i) =
        (2 : ℝ) ^ (q - ∑ i, coarse i) := by
      rw [← pow_add, hexp, pow_add]
      field_simp
    have hcast : (fiberBound : ℝ) =
        (2 : ℝ) ^ (a * m - ∑ i : Fin d, (level i + coarse i)) := by
      dsimp [fiberBound]
      norm_cast
    rw [hcast]
    simpa only [hfineCoarse] using hpow.le
  have hIpos : 0 < Fintype.card I := by rw [hcardI]; positivity
  letI : Nonempty I := Fintype.card_pos_iff.mp hIpos
  letI : Nonempty C := inferInstance
  have herror := finite_quadrature_error_bound_normed_fiber sampleCell fiberBound
    hfiber (a * m - ∑ i, level i) q (q - ∑ i, coarse i)
    hcardIReal hcardC hfactor g hσ
  have hexponent : q - ∑ i, coarse i ≤ q - n + d := by
    have hlow := hlevels.1
    dsimp [coarse, faureCoarseLevels] at hlow ⊢
    omega
  have hpowle : (2 : ℝ) ^ (q - ∑ i, coarse i) ≤ (2 : ℝ) ^ (q - n + d) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hexponent
  have hrpow := Real.rpow_le_rpow
    (by positivity : 0 ≤ (2 : ℝ) ^ (q - ∑ i, coarse i)) hpowle
    (by positivity : 0 ≤ 1 / σ)
  calc
    _ ≤ 2 * ((2 : ℝ) ^ (q - ∑ i, coarse i)) ^ (1 / σ) *
          ((∑ child, ‖g child‖ ^ σ) /
            (Fintype.card C : ℝ)) ^ (1 / σ) := by
      simpa [sampleCell, I, C] using herror
    _ ≤ 2 * ((2 : ℝ) ^ (q - n + d)) ^ (1 / σ) *
          ((∑ child, ‖g child‖ ^ σ) /
            (Fintype.card C : ℝ)) ^ (1 / σ) := by
      gcongr

/-- Sites for the shared global net in one Whitney block. Each polynomial
point is assigned only to the unique parent box containing it; this differs
from translating a fresh net into every parent. -/
noncomputable def faureSharedGlobalBlockCorrectionSites {d a N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (hvalid : block.Valid N) : Finset (UnitAddTorus (Fin d)) := by
  classical
  let m := faurePolynomialDegree d a (block.exactnessLevel N)
  exact (Finset.univ : Finset (DyadicIndex (block.shape N))).biUnion fun parent =>
    (Finset.univ : Finset (FaureGlobalCellParentFiber (m := m) ha hd
      (block.shape N) parent)).biUnion fun p =>
        stencilSites N block (faurePivotRound N block (block.refinement N)
          (faureGlobalDigitalPoint ha hd p.1))

/-- The shared-net block footprint is at most one dimension-`d` stencil per
global polynomial point, independent of the number of dyadic parent boxes. -/
theorem faureSharedGlobalBlockCorrectionSites_card_le {d a N : ℕ}
    (ha : 0 < a) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (hvalid : block.Valid N) :
    (faureSharedGlobalBlockCorrectionSites (Nat.ne_of_gt ha) hd block hvalid).card ≤
      2 ^ d * 2 ^ (a * faurePolynomialDegree d a (block.exactnessLevel N)) := by
  classical
  letI : Fintype (FaureField a) := Fintype.ofFinite (FaureField a)
  let level := block.shape N
  let m := faurePolynomialDegree d a (block.exactnessLevel N)
  have hshape : (∑ i, level i) ≤ block.exactnessLevel N := by
    have h := block.shape_total_le hvalid
    exact h.trans (by
      unfold WhitneyBlock.exactnessLevel
      exact Nat.le_add_right N _)
  have hbudget : (∑ i, level i) + d * (a - 1) ≤ a * m := by
    have hdeg := (faurePolynomialDegree_budget (d := d) (a := a)
      (n := block.exactnessLevel N) ha).1
    exact (Nat.add_le_add_right hshape (d * (a - 1))).trans hdeg
  have hbits : ∀ i, level i ≤ m * a := by
    intro i
    have hsingle : level i ≤ ∑ j, level j := Finset.single_le_sum
      (f := fun j => level j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have htotal : (∑ j, level j) ≤ a * m := Nat.le_of_add_right_le hbudget
    calc
      level i ≤ ∑ j, level j := hsingle
      _ ≤ a * m := htotal
      _ = m * a := Nat.mul_comm _ _
  have hfiber (parent : DyadicIndex level) :
      Fintype.card (FaureGlobalCellParentFiber (m := m) (Nat.ne_of_gt ha) hd level parent) =
        2 ^ (a * m - ∑ i, level i) :=
    faureGlobalCellParentFiber_card (Nat.ne_of_gt ha) hd level hbudget hbits parent
  unfold faureSharedGlobalBlockCorrectionSites
  dsimp only
  calc
    _ ≤ ∑ parent : DyadicIndex level,
        ∑ p : FaureGlobalCellParentFiber (m := m) (Nat.ne_of_gt ha) hd level parent,
          2 ^ d := by
      exact Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun parent _ =>
        Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun p _ =>
          stencilSites_card_le N block _
    _ = 2 ^ (∑ i, level i) * 2 ^ (a * m - ∑ i, level i) * 2 ^ d := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hfiber,
        Fintype.card_pi, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
      push_cast
      ring
    _ = 2 ^ (a * m) * 2 ^ d := by
      have hsum : (∑ i, level i) ≤ a * m := Nat.le_of_add_right_le hbudget
      have hexp : (∑ i, level i) + (a * m - ∑ i, level i) = a * m := by omega
      rw [← pow_add]
      rw [hexp]
    _ = 2 ^ d * 2 ^ (a * m) := by ring

/-- Ceiling-degree budget for the shared-net block footprint, with the
dimension-only Faure overhead separated from the block resolution. -/
theorem faureSharedGlobalBlockCorrectionSites_card_le_budget {d a N : ℕ}
    (ha : 0 < a) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (hvalid : block.Valid N) :
    (faureSharedGlobalBlockCorrectionSites (Nat.ne_of_gt ha) hd block hvalid).card ≤
      2 ^ (d + (d + 1) * (a - 1)) *
        2 ^ (N + overResolutionFor d block.scaleTotal) := by
  have hsites := faureSharedGlobalBlockCorrectionSites_card_le ha hd block hvalid
  have hdegree := faurePolynomialDegree_budget (d := d) (a := a)
    (n := block.exactnessLevel N) ha
  have hexact : block.exactnessLevel N = N + overResolutionFor d block.scaleTotal := by
    simp [WhitneyBlock.exactnessLevel, overResolutionDigits_eq]
  calc
    _ ≤ 2 ^ d * 2 ^ (a * faurePolynomialDegree d a (block.exactnessLevel N)) := hsites
    _ = 2 ^ (d + a * faurePolynomialDegree d a (block.exactnessLevel N)) := by
      rw [← pow_add]
    _ ≤ 2 ^ (d + (d + 1) * (a - 1) +
        (N + overResolutionFor d block.scaleTotal)) := by
      apply Nat.pow_le_pow_right (by omega)
      rw [← hexact]
      omega
    _ = 2 ^ (d + (d + 1) * (a - 1)) *
        2 ^ (N + overResolutionFor d block.scaleTotal) := by
      rw [pow_add]

/-- Average the shared global Faure net over the polynomial points whose
unrounded global location lies in each parent box. -/
noncomputable def faureSharedGlobalAverageTable {d a : ℕ} (ha : a ≠ 0)
    (hd : d ≤ 2 ^ a) (N : ℕ) (block : WhitneyBlock d)
    (f : UnitAddTorus (Fin d) → ℂ) : DyadicTable (block.shape N) := by
  classical
  let m := faurePolynomialDegree d a (block.exactnessLevel N)
  exact fun parent =>
    (Fintype.card (FaureGlobalCellParentFiber (m := m) ha hd
      (block.shape N) parent) : ℂ)⁻¹ *
      ∑ p : FaureGlobalCellParentFiber (m := m) ha hd (block.shape N) parent,
        f (faurePivotRound N block (block.refinement N)
          (faureGlobalDigitalPoint ha hd p.1))

theorem faureSharedGlobalAverageTable_add {d a N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (f g : UnitAddTorus (Fin d) → ℂ) :
    faureSharedGlobalAverageTable ha hd N block (f + g) =
      faureSharedGlobalAverageTable ha hd N block f +
        faureSharedGlobalAverageTable ha hd N block g := by
  classical
  funext parent
  simp [faureSharedGlobalAverageTable, Finset.sum_add_distrib, mul_add]

theorem faureSharedGlobalAverageTable_smul {d a N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (c : ℂ) (f : UnitAddTorus (Fin d) → ℂ) :
    faureSharedGlobalAverageTable ha hd N block (c • f) =
      c • faureSharedGlobalAverageTable ha hd N block f := by
  classical
  funext parent
  simp [faureSharedGlobalAverageTable, ← Finset.mul_sum, mul_left_comm]

/-- Table-valued linear map for the manuscript's shared global Faure net. -/
noncomputable def faureSharedGlobalCellQuadrature {d a : ℕ}
    (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) : TensorCellQuadrature d := by
  intro N block
  refine ⟨⟨faureSharedGlobalAverageTable ha hd N block, ?_⟩, ?_⟩
  · intro f g
    exact faureSharedGlobalAverageTable_add ha hd block f g
  · intro c f
    exact faureSharedGlobalAverageTable_smul ha hd block c f

/-- The stencil sites used by the shared global net in a block. -/
noncomputable def faureSharedGlobalCorrectionSites {d a : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ) (block : WhitneyBlock d) :
    Finset (UnitAddTorus (Fin d)) := by
  classical
  by_cases hv : block.Valid N
  · exact faureSharedGlobalBlockCorrectionSites ha hd block hv
  · exact ∅

/-- Pivot rounding alone guarantees a final dyadic stencil for every base
point, independently of how that point was generated. -/
theorem faurePivotRoundedStencilSites_isDyadic {d N : ℕ}
    (block : WhitneyBlock d) (hvalid : block.Valid N)
    (base : UnitAddTorus (Fin d)) {x : UnitAddTorus (Fin d)}
    (hx : x ∈ stencilSites N block (faurePivotRound N block
      (block.refinement N) base)) :
    ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k := by
  classical
  obtain ⟨mask, _, hmask⟩ := Finset.mem_biUnion.mp hx
  have heq : block.stencilNode N mask
      (faurePivotRound N block (block.refinement N) base) = some x :=
    Option.mem_toFinset.mp hmask
  have hpointPivot : ∃ k : Fin (2 ^ N),
      (faurePivotRound N block (block.refinement N) base) block.pivot =
        dyadicNode N k := by
    have hshape : block.shape N block.pivot = block.cutoff N := by
      simp [WhitneyBlock.shape]
    have hbudget : block.shape N block.pivot + block.refinement N ≤ N := by
      rw [hshape]
      exact block.pivot_refined_level_le hvalid
    obtain ⟨k, hk⟩ := dyadicNode_eq_finer hbudget
      (dyadicCellIndex (block.shape N block.pivot + block.refinement N)
        (base block.pivot))
    exact ⟨k, by simpa [faurePivotRound, hshape, dyadicLeftEndpoint] using hk⟩
  unfold WhitneyBlock.stencilNode at heq
  split_ifs at heq with he
  · injection heq with hxe
    intro i
    rw [← hxe]
    have hi := he i
    let endpoint := block.stencilEndpoint N mask i
    by_cases hip : i = block.pivot
    · have hpoint : ∃ k : Fin (2 ^ N),
          (faurePivotRound N block (block.refinement N) base) i = dyadicNode N k := by
        simpa [hip] using hpointPivot
      change ∃ k, (endpoint.node ((faurePivotRound N block
        (block.refinement N) base) i)).getD
          ((faurePivotRound N block (block.refinement N) base) i) = dyadicNode N k
      change endpoint.node ((faurePivotRound N block (block.refinement N) base) i) ≠ none at hi
      generalize hend : endpoint = ep at hi ⊢
      cases ep with
      | zero => exact (hi rfl).elim
      | level j => exact dyadicLeftEndpoint_isDyadic N j _ hpoint
      | infinity => exact hpoint
    · let j : OtherCoordinate block.pivot := ⟨i, hip⟩
      have hbudget := block.nonpivot_level_le hvalid j
      change (block.tiles j).rightEnd ≤ N at hbudget
      change ∃ k, (endpoint.node ((faurePivotRound N block
        (block.refinement N) base) i)).getD
          ((faurePivotRound N block (block.refinement N) base) i) = dyadicNode N k
      change endpoint.node ((faurePivotRound N block (block.refinement N) base) i) ≠ none at hi
      have hend : endpoint = .zero ∨ ∃ l, l ≤ N ∧ endpoint = .level l := by
        by_cases hm : mask i = true
        · have hlo : (block.tiles j).rightIndex * (block.tiles j).length ≤
              (block.tiles j).rightEnd := by
            have hp : 0 < (block.tiles j).length := pow_pos (by decide) _
            unfold WhitneyTile.rightEnd
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have he : endpoint = beforeLevel
              ((block.tiles j).rightIndex * (block.tiles j).length) := by
            simp [endpoint, WhitneyBlock.stencilEndpoint,
              WhitneyBlock.lowerEndpoint, hm, hip, j]
          rw [he]
          cases hindex : (block.tiles j).rightIndex * (block.tiles j).length with
          | zero => exact Or.inl rfl
          | succ l => exact Or.inr ⟨l, by omega, rfl⟩
        · exact Or.inr ⟨(block.tiles j).rightEnd, hbudget, by
            simp [endpoint, WhitneyBlock.stencilEndpoint,
              WhitneyBlock.upperEndpoint, hm, hip, j]⟩
      rcases hend with hzero | ⟨l, hl, hlevel⟩
      · rw [hzero] at hi
        exact (hi rfl).elim
      · rw [hlevel]
        exact dyadicNode_eq_finer hl
          (dyadicCellIndex l ((faurePivotRound N block (block.refinement N) base) i))

/-- Every stencil site in the shared global block footprint lies on the
final level-`N` dyadic grid. -/
theorem faureSharedGlobalBlockCorrectionSites_isDyadic {d a N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (hvalid : block.Valid N) {x : UnitAddTorus (Fin d)}
    (hx : x ∈ faureSharedGlobalBlockCorrectionSites ha hd block hvalid) :
    ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k := by
  classical
  obtain ⟨parent, _, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
  exact faurePivotRoundedStencilSites_isDyadic block hvalid
    (faureGlobalDigitalPoint ha hd p.1) hx

/-- Every site in a shared global correction block is level-`N` dyadic. -/
theorem faureSharedGlobalCorrectionSites_isDyadic {d a N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (hvalid : block.Valid N) {x : UnitAddTorus (Fin d)}
    (hx : x ∈ faureSharedGlobalCorrectionSites ha hd N block) :
    ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k := by
  simp [faureSharedGlobalCorrectionSites, hvalid] at hx
  exact faureSharedGlobalBlockCorrectionSites_isDyadic ha hd block hvalid hx

/-- The shared global table depends only on the samples in its actual block
stencil. -/
theorem faureSharedGlobalCellQuadrature_stencil {d a : ℕ}
    (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) :
    TensorQuadratureStencilAt (faureSharedGlobalCellQuadrature ha hd)
      (fun N block => faureSharedGlobalCorrectionSites ha hd N block) := by
  classical
  intro N block hb f g hagree
  have hv : block.Valid N := mem_whitneyBlocks.mp hb
  funext parent
  change (Fintype.card (FaureGlobalCellParentFiber
      (m := faurePolynomialDegree (d + 1) a (block.exactnessLevel N)) ha hd
      (block.shape N) parent) : ℂ)⁻¹ *
      ∑ p : FaureGlobalCellParentFiber
        (m := faurePolynomialDegree (d + 1) a (block.exactnessLevel N)) ha hd
        (block.shape N) parent,
        samplingBoxFilter N block f
          (faurePivotRound N block (block.refinement N)
            (faureGlobalDigitalPoint ha hd p.1)) =
    (Fintype.card (FaureGlobalCellParentFiber
      (m := faurePolynomialDegree (d + 1) a (block.exactnessLevel N)) ha hd
      (block.shape N) parent) : ℂ)⁻¹ *
      ∑ p : FaureGlobalCellParentFiber
        (m := faurePolynomialDegree (d + 1) a (block.exactnessLevel N)) ha hd
        (block.shape N) parent,
        samplingBoxFilter N block g
          (faurePivotRound N block (block.refinement N)
            (faureGlobalDigitalPoint ha hd p.1))
  apply congrArg (fun z : ℂ =>
    (Fintype.card (FaureGlobalCellParentFiber
      (m := faurePolynomialDegree (d + 1) a (block.exactnessLevel N)) ha hd
      (block.shape N) parent) : ℂ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro p hp
  apply samplingBoxFilter_eq_of_eqOn_stencilSites N block
    (faurePivotRound N block (block.refinement N)
      (faureGlobalDigitalPoint ha hd p.1))
  intro x hx
  have hsite : x ∈ faureSharedGlobalBlockCorrectionSites ha hd block hv := by
    unfold faureSharedGlobalBlockCorrectionSites
    simp only [dif_pos hv]
    apply Finset.mem_biUnion.mpr
    refine ⟨parent, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨p, hp, hx⟩
  exact hagree x (by simpa [faureSharedGlobalCorrectionSites, hv] using hsite)

end SparseGridCertificate
