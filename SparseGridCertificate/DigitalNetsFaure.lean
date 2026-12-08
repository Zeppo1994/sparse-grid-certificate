import SparseGridCertificate.DigitalNetsGeometry
import Mathlib.FieldTheory.Finite.GaloisField

namespace SparseGridCertificate

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev FaureField (a : ℕ) := GaloisField 2 a

noncomputable local instance faureFieldFintype (a : ℕ) : Fintype (FaureField a) :=
  Fintype.ofFinite (FaureField a)

theorem faureField_card {a : ℕ} (ha : a ≠ 0) :
    Fintype.card (FaureField a) = 2 ^ a := by
  letI : Fintype (FaureField a) := Fintype.ofFinite (FaureField a)
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card (p := 2) (n := a) ha

/-- Choose an arbitrary binary block encoding of the symbols of the
degree-`a` binary extension field. The prefix-count proof depends only on its
bijectivity. -/
noncomputable def faureFieldEncoding {a : ℕ} (ha : a ≠ 0) :
    FaureField a ≃ (Fin a → Bool) := by
  letI : Fintype (FaureField a) := Fintype.ofFinite _
  have hK : Fintype.card (FaureField a) = 2 ^ a := faureField_card ha
  have hB : Fintype.card (Fin a → Bool) = 2 ^ a := by simp
  exact Fintype.equivOfCardEq (hK.trans hB.symm)

/-- Distinct polynomial evaluation nodes, available whenever the extension
field has at least `d` elements. -/
noncomputable def faureNodes {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a) :
    Fin d → FaureField a := by
  letI : Fintype (FaureField a) := Fintype.ofFinite _
  have hcard : Fintype.card (FaureField a) = 2 ^ a := faureField_card ha
  have hle : d ≤ Fintype.card (FaureField a) := hcard ▸ hd
  exact fun i => (Fintype.equivFin (FaureField a)).symm (Fin.castLE hle i)

theorem faureNodes_injective {d a : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a) :
    Function.Injective (faureNodes ha hd) := by
  intro i j hij
  letI : Fintype (FaureField a) := Fintype.ofFinite _
  have hcard : Fintype.card (FaureField a) = 2 ^ a := faureField_card ha
  have hle : d ≤ Fintype.card (FaureField a) := hcard ▸ hd
  have hcast : Fin.castLE hle i = Fin.castLE hle j :=
    (Fintype.equivFin (FaureField a)).symm.injective hij
  exact Fin.castLE_injective hle hcast

/-- The higher-dimensional polynomial net's exact binary-prefix fiber count
for the concrete base-`2^a` Faure field construction. -/
theorem faurePolynomialBinaryPrefix_fiber_card
    {d a m : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (h ell split : Fin d → ℕ)
    (hsplit : ∀ i, ell i + split i = h i * a)
    (hm : (∑ i, h i) ≤ m)
    (head : ∀ i, Fin (ell i) → Bool) :
    Nat.card {p : Polynomial.degreeLT (FaureField a) m //
      polynomialBinaryPrefixMap (faureNodes ha hd) a m h ell split
        (faureFieldEncoding ha) hsplit p = head} =
      2 ^ (a * m - ∑ i, ell i) := by
  classical
  letI : Fintype (FaureField a) := Fintype.ofFinite _
  letI : DecidableEq (FaureField a) := Classical.decEq _
  have h := polynomialBinaryPrefix_fiber_card (faureNodes ha hd) (faureNodes_injective ha hd)
    a m h ell split (faureFieldEncoding ha) hsplit hm (faureField_card ha) head
  rw [← Nat.card_eq_fintype_card] at h
  exact h

end SparseGridCertificate
