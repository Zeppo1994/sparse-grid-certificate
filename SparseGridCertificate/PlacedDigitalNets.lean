import SparseGridCertificate.DigitalNetsGeometry
import SparseGridCertificate.DigitalNetsFaure
import SparseGridCertificate.DyadicRectangles

namespace SparseGridCertificate

open Polynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
noncomputable local instance placedFaureFieldFintype (a : ℕ) : Fintype (FaureField a) :=
  Fintype.ofFinite (FaureField a)

/-- The torus point obtained by placing one coordinate of a digital point in a
dyadic parent cell. -/
noncomputable def placedPolynomialDigitalPoint {K : Type*} [Field K] {d : ℕ}
    (node : Fin d → K) (a m : ℕ) (encode : K ≃ (Fin a → Bool))
    (p : Polynomial.degreeLT K m) (level : Fin d → ℕ)
    (parent : (i : Fin d) → Fin (2 ^ level i)) (i : Fin d) : UnitAddCircle :=
  dyadicAffinePoint (level i) (parent i)
    (polynomialDigitalPoint node a m encode p i : ℝ)

/-- The child index prescribed by a local binary box inside each parent. -/
def placedBinaryCellNumber {d : ℕ} (ell level : Fin d → ℕ)
    (parent : (i : Fin d) → Fin (2 ^ level i))
    (head : (i : Fin d) → Fin (ell i) → Bool) (i : Fin d) : ℕ :=
  (parent i).val * 2 ^ ell i + binaryWordCode (List.ofFn (head i))

/-- A local dyadic box is equivalent to the corresponding torus child cell
after affine placement in any dyadic parent. -/
theorem dyadicAffinePoint_cellNumber_binaryCell_iff {j ell : ℕ}
    (parent : Fin (2 ^ j)) (head : Fin ell → Bool) {t : ℚ}
    (ht0 : 0 ≤ (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    dyadicCellNumber (j + ell) (dyadicAffinePoint j parent (t : ℝ)) =
        parent.val * 2 ^ ell + binaryWordCode (List.ofFn head) ↔
      t ∈ binaryCell head := by
  rw [dyadicAffinePoint_cellNumber j ell parent ht0 ht1]
  have hcancel :
      parent.val * 2 ^ ell + ⌊(2 : ℝ) ^ ell * (t : ℝ)⌋₊ =
        parent.val * 2 ^ ell + binaryWordCode (List.ofFn head) ↔
      ⌊(2 : ℝ) ^ ell * (t : ℝ)⌋₊ = binaryWordCode (List.ofFn head) :=
    Nat.add_left_cancel_iff
  rw [hcancel]
  have hp : (0 : ℝ) < 2 ^ ell := by positivity
  constructor
  · intro hf
    have hfloor := (Nat.floor_eq_iff (mul_nonneg hp.le ht0)).mp hf
    change binaryWordPoint (List.ofFn head) ≤ t ∧
      t < binaryWordPoint (List.ofFn head) + 1 / (2 ^ ell : ℚ)
    simp only [binaryWordPoint, List.length_ofFn]
    constructor
    · have hreal : ((binaryWordCode (List.ofFn head) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ell * (t : ℝ) := hfloor.1
      have hdiv : ((binaryWordCode (List.ofFn head) : ℕ) : ℝ) / (2 : ℝ) ^ ell ≤ (t : ℝ) :=
        (div_le_iff₀ hp).2 (by simpa [mul_comm] using hreal)
      have hdivQ : ((binaryWordCode (List.ofFn head) : ℕ) : ℚ) /
          (2 ^ ell : ℚ) ≤ t := by
        apply (Rat.cast_le (K := ℝ)).mp
        simpa [Rat.cast_div] using hdiv
      exact hdivQ
    · have hreal : (2 : ℝ) ^ ell * (t : ℝ) <
          ((binaryWordCode (List.ofFn head) : ℕ) : ℝ) + 1 := by
        simpa [Nat.cast_add] using hfloor.2
      have hdiv : (t : ℝ) <
          (((binaryWordCode (List.ofFn head) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ ell :=
        (lt_div_iff₀ hp).2 (by simpa [mul_comm] using hreal)
      have hdiv' : (t : ℝ) <
          ((binaryWordCode (List.ofFn head) : ℕ) : ℝ) / (2 : ℝ) ^ ell +
            1 / (2 : ℝ) ^ ell := by
        convert hdiv using 1 <;> push_cast <;> ring
      have hdivQ : t < ((binaryWordCode (List.ofFn head) : ℕ) : ℚ) /
          (2 ^ ell : ℚ) + 1 / (2 ^ ell : ℚ) := by
        apply (Rat.cast_lt (K := ℝ)).mp
        simpa [Rat.cast_div] using hdiv'
      exact hdivQ
  · intro hmem
    have hmem' :
        ((binaryWordCode (List.ofFn head) : ℕ) : ℚ) / (2 ^ ell : ℚ) ≤ t ∧
          t < ((binaryWordCode (List.ofFn head) : ℕ) : ℚ) / (2 ^ ell : ℚ) +
              1 / (2 ^ ell : ℚ) := by
      change binaryWordPoint (List.ofFn head) ≤ t ∧
        t < binaryWordPoint (List.ofFn head) + 1 / (2 ^ ell : ℚ) at hmem
      simpa only [binaryWordPoint, List.length_ofFn] using hmem
    have hreal' :
        ((binaryWordCode (List.ofFn head) : ℕ) : ℝ) / (2 : ℝ) ^ ell ≤ (t : ℝ) ∧
          (t : ℝ) < ((binaryWordCode (List.ofFn head) : ℕ) : ℝ) / (2 : ℝ) ^ ell +
              1 / (2 : ℝ) ^ ell := by
      constructor
      · have h := (Rat.cast_le (K := ℝ)).2 hmem'.1
        simpa [Rat.cast_div] using h
      · have h := (Rat.cast_lt (K := ℝ)).2 hmem'.2
        simpa [Rat.cast_div] using h
    have hlo : ((binaryWordCode (List.ofFn head) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ell * (t : ℝ) := by
      have h := (div_le_iff₀ hp).1 hreal'.1
      simpa [mul_comm] using h
    have hhiDiv : (t : ℝ) <
        (((binaryWordCode (List.ofFn head) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ ell := by
      calc
        (t : ℝ) < ((binaryWordCode (List.ofFn head) : ℕ) : ℝ) / (2 : ℝ) ^ ell +
            1 / (2 : ℝ) ^ ell := hreal'.2
        _ = _ := by ring
    have hhi : (2 : ℝ) ^ ell * (t : ℝ) <
        ((binaryWordCode (List.ofFn head) : ℕ) : ℝ) + 1 := by
      have h := (lt_div_iff₀ hp).1 hhiDiv
      simpa [mul_comm] using h
    exact (Nat.floor_eq_iff (mul_nonneg hp.le ht0)).mpr ⟨hlo, hhi⟩

/-- Coordinatewise torus child-cell indices of a placed polynomial digital
point. -/
noncomputable def placedPolynomialDigitalCellNumbers {K : Type*} [Field K]
    {d : ℕ} (node : Fin d → K) (a m : ℕ)
    (encode : K ≃ (Fin a → Bool)) (p : Polynomial.degreeLT K m)
    (level : Fin d → ℕ) (parent : (i : Fin d) → Fin (2 ^ level i))
    (ell : Fin d → ℕ) : Fin d → ℕ := fun i =>
  dyadicCellNumber (level i + ell i)
    (placedPolynomialDigitalPoint node a m encode p level parent i)

/-- Each placed child-cell condition is exactly its local binary rectangle
condition. -/
theorem placedPolynomialDigitalCellNumbers_eq_iff {K : Type*} [Field K]
    {d : ℕ} (node : Fin d → K) (a m : ℕ)
    (encode : K ≃ (Fin a → Bool)) (p : Polynomial.degreeLT K m)
    (level : Fin d → ℕ) (parent : (i : Fin d) → Fin (2 ^ level i))
    (ell : Fin d → ℕ) (head : (i : Fin d) → Fin (ell i) → Bool) :
    placedPolynomialDigitalCellNumbers node a m encode p level parent ell =
        placedBinaryCellNumber ell level parent head ↔
      ∀ i, polynomialDigitalPoint node a m encode p i ∈ binaryCell (head i) := by
  constructor
  · intro h i
    have hi := congrFun h i
    have hunit := polynomialDigitalPoint_mem_unitInterval node a m encode p i
    have ht0 : 0 ≤ (polynomialDigitalPoint node a m encode p i : ℝ) := by
      exact_mod_cast hunit.1
    have ht1 : (polynomialDigitalPoint node a m encode p i : ℝ) < 1 := by
      exact_mod_cast hunit.2
    exact (dyadicAffinePoint_cellNumber_binaryCell_iff (parent i) (head i)
      ht0 ht1).1 (by simpa [placedPolynomialDigitalCellNumbers,
        placedPolynomialDigitalPoint, placedBinaryCellNumber] using hi)
  · intro h
    funext i
    have hunit := polynomialDigitalPoint_mem_unitInterval node a m encode p i
    have ht0 : 0 ≤ (polynomialDigitalPoint node a m encode p i : ℝ) := by
      exact_mod_cast hunit.1
    have ht1 : (polynomialDigitalPoint node a m encode p i : ℝ) < 1 := by
      exact_mod_cast hunit.2
    exact (dyadicAffinePoint_cellNumber_binaryCell_iff (parent i) (head i)
      ht0 ht1).2 (h i) |>.trans (by
        simp [placedPolynomialDigitalCellNumbers, placedPolynomialDigitalPoint,
          placedBinaryCellNumber])

/-- Exact count of polynomial net samples in a prescribed torus child-cell
pattern inside an arbitrary dyadic parent rectangle. -/
theorem placedPolynomialDigitalCell_fiber_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (node : Fin d → K) (hnodes : Function.Injective node)
    (a m : ℕ) (encode : K ≃ (Fin a → Bool))
    (hcard : Fintype.card K = 2 ^ a)
    (level : Fin d → ℕ) (parent : (i : Fin d) → Fin (2 ^ level i))
    (h ell split : Fin d → ℕ)
    (hsplit : ∀ i, ell i + split i = h i * a)
    (hsum : (∑ i, h i) ≤ m)
    (hbound : ∀ i, h i ≤ m) (hbits : ∀ i, ell i ≤ m * a)
    (head : (i : Fin d) → Fin (ell i) → Bool) :
    Nat.card {p : Polynomial.degreeLT K m //
      placedPolynomialDigitalCellNumbers node a m encode p level parent ell =
        placedBinaryCellNumber ell level parent head} =
      2 ^ (a * m - ∑ i, ell i) := by
  classical
  let localPred (p : Polynomial.degreeLT K m) :=
    ∀ i, polynomialDigitalPoint node a m encode p i ∈ binaryCell (head i)
  letI : Fintype {p : Polynomial.degreeLT K m // localPred p} :=
    Fintype.ofFinite {p : Polynomial.degreeLT K m // localPred p}
  have hlocal : Fintype.card {p : Polynomial.degreeLT K m // localPred p} =
      2 ^ (a * m - ∑ i, ell i) := by
    simpa [localPred] using polynomialDigitalPoint_binaryRect_fiber_card
      node hnodes a m h ell split encode hcard hsplit hsum hbound hbits head
  have hiff : ∀ p : Polynomial.degreeLT K m,
      (placedPolynomialDigitalCellNumbers node a m encode p level parent ell =
        placedBinaryCellNumber ell level parent head) ↔ localPred p := by
    intro p
    simpa [localPred] using placedPolynomialDigitalCellNumbers_eq_iff
      node a m encode p level parent ell head
  let e := subtypeIffEquiv hiff
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact hlocal

/-- The left endpoint of the level-`N` cell containing a torus point. -/
noncomputable def dyadicLatticeRound (N : ℕ) (x : UnitAddCircle) : UnitAddCircle :=
  dyadicNode N (dyadicCellIndex N x)

/-- A polynomial digital point is itself a node at the resolution of its full
binary word after placement in its parent. -/
noncomputable def placedPolynomialDigitalNodeIndex {K : Type*} [Field K]
    {d : ℕ} (node : Fin d → K) (a m : ℕ)
    (encode : K ≃ (Fin a → Bool)) (p : Polynomial.degreeLT K m)
    (level : Fin d → ℕ) (parent : (i : Fin d) → Fin (2 ^ level i))
    (i : Fin d) : Fin (2 ^ (level i + m * a)) := by
  let word := polynomialDigitalBits node a m encode p i
  have hword : binaryWordCode (List.ofFn word) < 2 ^ (m * a) := by
    simpa [word, List.length_ofFn] using binaryWordCode_lt (List.ofFn word)
  have hparent : (parent i).val + 1 ≤ 2 ^ level i := Nat.succ_le_of_lt (parent i).isLt
  have hbound : (parent i).val * 2 ^ (m * a) + binaryWordCode (List.ofFn word) <
      2 ^ (level i + m * a) := by
    calc
      _ < (parent i).val * 2 ^ (m * a) + 2 ^ (m * a) := Nat.add_lt_add_left hword _
      _ = ((parent i).val + 1) * 2 ^ (m * a) := by ring
      _ ≤ 2 ^ level i * 2 ^ (m * a) := Nat.mul_le_mul_right _ hparent
      _ = 2 ^ (level i + m * a) := by rw [← Nat.pow_add]
  exact ⟨(parent i).val * 2 ^ (m * a) + binaryWordCode (List.ofFn word), hbound⟩

theorem placedPolynomialDigitalPoint_eq_fullNode {K : Type*} [Field K]
    {d : ℕ} (node : Fin d → K) (a m : ℕ)
    (encode : K ≃ (Fin a → Bool)) (p : Polynomial.degreeLT K m)
    (level : Fin d → ℕ) (parent : (i : Fin d) → Fin (2 ^ level i))
    (i : Fin d) :
    placedPolynomialDigitalPoint node a m encode p level parent i =
      dyadicNode (level i + m * a)
        (placedPolynomialDigitalNodeIndex node a m encode p level parent i) := by
  have hunit := polynomialDigitalPoint_mem_unitInterval node a m encode p i
  have ht0 : 0 ≤ (polynomialDigitalPoint node a m encode p i : ℝ) := by
    exact_mod_cast hunit.1
  have ht1 : (polynomialDigitalPoint node a m encode p i : ℝ) < 1 := by
    exact_mod_cast hunit.2
  have hrep := dyadicAffinePoint_rep (level i) (parent i) ht0 ht1
  have hnode := dyadicNode_rep (level i + m * a)
    (placedPolynomialDigitalNodeIndex node a m encode p level parent i)
  apply (AddCircle.equivIco (1 : ℝ) 0).injective
  apply Subtype.ext
  change (AddCircle.equivIco (1 : ℝ) 0
    (dyadicAffinePoint (level i) (parent i)
      (polynomialDigitalPoint node a m encode p i : ℝ)) : ℝ) = _
  rw [hrep, hnode]
  simp only [placedPolynomialDigitalNodeIndex, polynomialDigitalPoint,
    binaryWordPoint, List.length_ofFn]
  push_cast
  field_simp
  ring

/-- Rounding a placed point down to any finer dyadic lattice leaves it fixed,
so all previously chosen child cells are preserved. -/
theorem dyadicLatticeRound_placedPolynomialDigitalPoint
    {K : Type*} [Field K] {d : ℕ}
    (node : Fin d → K) (a m : ℕ)
    (encode : K ≃ (Fin a → Bool)) (p : Polynomial.degreeLT K m)
    (level : Fin d → ℕ) (parent : (i : Fin d) → Fin (2 ^ level i))
    (N : ℕ) (hN : ∀ i, level i + m * a ≤ N) (i : Fin d) :
    dyadicLatticeRound N
      (placedPolynomialDigitalPoint node a m encode p level parent i) =
        placedPolynomialDigitalPoint node a m encode p level parent i := by
  rw [placedPolynomialDigitalPoint_eq_fullNode]
  rcases dyadicNode_refine (hN i) (placedPolynomialDigitalNodeIndex
    node a m encode p level parent i) with ⟨k, hk⟩
  rw [← hk]
  simp [dyadicLatticeRound, dyadicCellIndex_node]

theorem dyadicLatticeRound_placedPolynomialDigitalCellNumbers
    {K : Type*} [Field K] {d : ℕ}
    (node : Fin d → K) (a m : ℕ)
    (encode : K ≃ (Fin a → Bool)) (p : Polynomial.degreeLT K m)
    (level : Fin d → ℕ) (parent : (i : Fin d) → Fin (2 ^ level i))
    (ell : Fin d → ℕ) (N : ℕ) (hN : ∀ i, level i + m * a ≤ N)
    (i : Fin d) :
    dyadicCellNumber (level i + ell i)
        (dyadicLatticeRound N
          (placedPolynomialDigitalPoint node a m encode p level parent i)) =
      dyadicCellNumber (level i + ell i)
        (placedPolynomialDigitalPoint node a m encode p level parent i) := by
  rw [dyadicLatticeRound_placedPolynomialDigitalPoint
    node a m encode p level parent N hN i]

/-- Torus child-cell count for the concrete base-`2^a` polynomial net. -/
theorem faurePlacedPolynomialDigitalCell_fiber_card
    {d a m : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (level : Fin d → ℕ) (parent : (i : Fin d) → Fin (2 ^ level i))
    (h ell split : Fin d → ℕ)
    (hsplit : ∀ i, ell i + split i = h i * a)
    (hsum : (∑ i, h i) ≤ m)
    (hbound : ∀ i, h i ≤ m) (hbits : ∀ i, ell i ≤ m * a)
    (head : (i : Fin d) → Fin (ell i) → Bool) :
    Nat.card {p : Polynomial.degreeLT (FaureField a) m //
      placedPolynomialDigitalCellNumbers (faureNodes ha hd) a m
          (faureFieldEncoding ha) p level parent ell =
        placedBinaryCellNumber ell level parent head} =
      2 ^ (a * m - ∑ i, ell i) := by
  classical
  exact placedPolynomialDigitalCell_fiber_card
    (faureNodes ha hd) (faureNodes_injective ha hd)
    a m (faureFieldEncoding ha) (faureField_card ha)
    level parent h ell split hsplit hsum hbound hbits head

end SparseGridCertificate
