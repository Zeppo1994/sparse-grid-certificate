import SparseGridCertificate.DigitalNets
import SparseGridCertificate.Hammersley
import Mathlib.Data.Fin.Tuple.Take

namespace SparseGridCertificate

open Polynomial

/-- Full binary expansion of coordinate `i` of the polynomial digital net. -/
noncomputable def polynomialDigitalBits {K : Type*} [Field K] {d : ℕ}
    (node : Fin d → K) (a m : ℕ) (encode : K ≃ (Fin a → Bool))
    (p : Polynomial.degreeLT K m) (i : Fin d) : Fin (m * a) → Bool :=
  symbolBitsEquiv a m encode
    (fun j => (Polynomial.taylor (node i) (p : K[X])).coeff j)

/-- Rational point in `[0,1)^d` obtained from the finite binary expansions. -/
noncomputable def polynomialDigitalPoint {K : Type*} [Field K] {d : ℕ}
    (node : Fin d → K) (a m : ℕ) (encode : K ≃ (Fin a → Bool))
    (p : Polynomial.degreeLT K m) (i : Fin d) : ℚ :=
  binaryWordPoint (List.ofFn (polynomialDigitalBits node a m encode p i))

theorem polynomialDigitalPoint_mem_unitInterval {K : Type*} [Field K] {d : ℕ}
    (node : Fin d → K) (a m : ℕ) (encode : K ≃ (Fin a → Bool))
    (p : Polynomial.degreeLT K m) (i : Fin d) :
    polynomialDigitalPoint node a m encode p i ∈ Set.Ico (0 : ℚ) 1 := by
  exact ⟨binaryWordPoint_nonneg _, binaryWordPoint_lt_one _⟩

theorem polynomialDigitalPrefix_eq_roundedPrefix {K : Type*} [Field K]
    {d : ℕ} (node : Fin d → K) (a m : ℕ)
    (encode : K ≃ (Fin a → Bool)) (h ell split : Fin d → ℕ)
    (hsplit : ∀ i, ell i + split i = h i * a)
    (hbound : ∀ i, h i ≤ m) (hbits : ∀ i, ell i ≤ m * a)
    (p : Polynomial.degreeLT K m) :
    ∀ i, symbolBitPrefix a (h i) (ell i) (split i) encode (hsplit i)
        ((polynomialPrefixMapBound node h m p) i) =
      Fin.take (ell i) (hbits i) (polynomialDigitalBits node a m encode p i) := by
  intro i
  have h₁ : ell i ≤ h i * a := by
    have hs := hsplit i
    omega
  have hdigits : (polynomialPrefixMapBound node h m p) i =
      Fin.take (h i) (hbound i)
        (fun j => (Polynomial.taylor (node i) (p : K[X])).coeff j) := by
    funext j
    simp [polynomialPrefixMapBound, Fin.take]
  rw [symbolBitPrefix_eq_take]
  rw [hdigits]
  rw [symbolBitsEquiv_take a (h i) m encode (hbound i)
    (fun j => (Polynomial.taylor (node i) (p : K[X])).coeff j)]
  simp [polynomialPrefixMapBound, polynomialDigitalBits, Fin.take_take]

/-- Geometric membership of a finite binary expansion in a dyadic cell is
equivalent to equality of its first `ell` bits with that cell's label. -/
theorem binaryWordPoint_mem_cell_iff_prefix {n ell : ℕ} (hle : ell ≤ n)
    (word : Fin n → Bool) (head : Fin ell → Bool) :
    binaryWordPoint (List.ofFn word) ∈ binaryCell head ↔ Fin.take ell hle word = head := by
  let preBits := Fin.take ell hle word
  have hsplit : List.ofFn word = List.ofFn preBits ++ (List.ofFn word).drop ell := by
    rw [Fin.ofFn_take_eq_take_ofFn]
    exact (List.take_append_drop ell (List.ofFn word)).symm
  have hown : binaryWordPoint (List.ofFn word) ∈ binaryCell preBits := by
    rw [binaryCell, hsplit]
    simpa [binaryCell, List.length_ofFn] using
      (binaryWordPoint_mem_prefix (List.ofFn preBits) ((List.ofFn word).drop ell))
  constructor
  · intro h
    exact binaryCell_label_eq_of_mem preBits head hown h
  · intro h
    rw [← h]
    exact hown

theorem polynomialDigitalPoint_mem_binaryCell_iff {K : Type*} [Field K]
    {d : ℕ} (node : Fin d → K) (a m : ℕ)
    (encode : K ≃ (Fin a → Bool)) (p : Polynomial.degreeLT K m)
    (i : Fin d) {ell : ℕ} (hell : ell ≤ m * a) (head : Fin ell → Bool) :
    polynomialDigitalPoint node a m encode p i ∈ binaryCell head ↔
      Fin.take ell hell (polynomialDigitalBits node a m encode p i) = head := by
  exact binaryWordPoint_mem_cell_iff_prefix hell _ head

def subtypeIffEquiv {α : Type*} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    {x // P x} ≃ {x // Q x} where
  toFun x := ⟨x.1, (h x.1).1 x.2⟩
  invFun x := ⟨x.1, (h x.1).2 x.2⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

theorem polynomialDigitalPoint_binaryRect_fiber_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (node : Fin d → K) (hnodes : Function.Injective node)
    (a m : ℕ) (h ell split : Fin d → ℕ)
    (encode : K ≃ (Fin a → Bool)) (hcard : Fintype.card K = 2 ^ a)
    (hsplit : ∀ i, ell i + split i = h i * a)
    (hsum : (∑ i, h i) ≤ m) (hbound : ∀ i, h i ≤ m)
    (hbits : ∀ i, ell i ≤ m * a)
    (head : ∀ i, Fin (ell i) → Bool)
    [Fintype {p : Polynomial.degreeLT K m //
      ∀ i, polynomialDigitalPoint node a m encode p i ∈ binaryCell (head i)}] :
    Fintype.card {p : Polynomial.degreeLT K m //
      ∀ i, polynomialDigitalPoint node a m encode p i ∈ binaryCell (head i)} =
      2 ^ (a * m - ∑ i, ell i) := by
  classical
  have hpred : ∀ p : Polynomial.degreeLT K m,
      (∀ i, polynomialDigitalPoint node a m encode p i ∈ binaryCell (head i)) ↔
      polynomialBinaryPrefixMap node a m h ell split encode hsplit p = head := by
    intro p
    constructor
    · intro hp
      funext i
      have hpoint := (polynomialDigitalPoint_mem_binaryCell_iff node a m encode p i
        (hbits i) (head i)).1 (hp i)
      have hprefix := polynomialDigitalPrefix_eq_roundedPrefix node a m encode h ell split
        hsplit hbound hbits p i
      exact hprefix.trans hpoint
    · intro hp i
      have hprefix := polynomialDigitalPrefix_eq_roundedPrefix node a m encode h ell split
        hsplit hbound hbits p i
      have hpoint : Fin.take (ell i) (hbits i) (polynomialDigitalBits node a m encode p i) =
          head i := hprefix.symm.trans (congrFun hp i)
      exact (polynomialDigitalPoint_mem_binaryCell_iff node a m encode p i
        (hbits i) (head i)).2 hpoint
  rw [Fintype.card_congr (subtypeIffEquiv hpred)]
  exact polynomialBinaryPrefix_fiber_card node hnodes a m h ell split encode hsplit
    hsum hcard head

end SparseGridCertificate
