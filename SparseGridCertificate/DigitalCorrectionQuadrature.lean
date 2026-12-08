import SparseGridCertificate.DigitalCorrection

namespace SparseGridCertificate

/-- A finite map with constant fiber cardinality averages every function on
its target uniformly. This form is useful when the sampling multiset has
repetitions, as happens for digital nets at their guaranteed resolution. -/
theorem sum_comp_of_constant_fiber_card
    {I C M : Type*} [Fintype I] [Fintype C] [DecidableEq C] [AddCommMonoid M]
    (sampleCell : I → C) (k : ℕ)
    (hcard : ∀ c : C, Fintype.card {i : I // sampleCell i = c} = k)
    (g : C → M) :
    (∑ i : I, g (sampleCell i)) = k • ∑ c : C, g c := by
  classical
  rw [← Fintype.sum_fiberwise' sampleCell g, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_const, Finset.card_univ, hcard c]

/-- The real-normalized version of `sum_comp_of_constant_fiber_card`: a
constant-fiber digital net gives the exact uniform mean of every step
function on the represented cells. -/
theorem average_comp_of_constant_fiber_card
    {I C E : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    [Nonempty I] [Nonempty C] [AddCommMonoid E] [Module ℝ E]
    (sampleCell : I → C) (k : ℕ)
    (hcard : ∀ c : C, Fintype.card {i : I // sampleCell i = c} = k)
    (g : C → E) :
    (1 / (Fintype.card I : ℝ)) • (∑ i : I, g (sampleCell i)) =
      (1 / (Fintype.card C : ℝ)) • ∑ c : C, g c := by
  classical
  have hsum := sum_comp_of_constant_fiber_card sampleCell k hcard g
  rw [hsum]
  rw [← Nat.cast_smul_eq_nsmul ℝ k (∑ c : C, g c), smul_smul]
  have hcardI : Fintype.card I = k * Fintype.card C := by
    classical
    calc
      Fintype.card I = ∑ c : C, Fintype.card {i : I // sampleCell i = c} := by
        calc
          Fintype.card I = Fintype.card ((c : C) × {i : I // sampleCell i = c}) :=
            Fintype.card_congr (Equiv.sigmaFiberEquiv sampleCell).symm
          _ = ∑ c : C, Fintype.card {i : I // sampleCell i = c} := Fintype.card_sigma
      _ = k * Fintype.card C := by
        simp [hcard, mul_comm]
  have hk : 1 / ((Fintype.card I : ℝ)) * (k : ℝ) =
      1 / (Fintype.card C : ℝ) := by
    have hCnat : Fintype.card C ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr inferInstance)
    have hC : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast hCnat
    have hkpos : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst k
      simp at hcardI
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hkpos)
    have hk' : 1 / ((k : ℝ) * (Fintype.card C : ℝ)) * (k : ℝ) =
        1 / (Fintype.card C : ℝ) := by
      field_simp [hC, hk0]
    simpa [hcardI, Nat.cast_mul, mul_comm] using hk'
  apply congrArg (fun r : ℝ => r • (∑ c : C, g c))
  exact hk

/-- Exact quadrature for a polynomial digital net on a relative binary
rectangle partition. The rectangle labels are the prescribed prefix bits in
each coordinate; the prefix CRT theorem supplies their equal multiplicity. -/
theorem polynomialBinaryPrefix_average_exact
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d a m : ℕ} (node : Fin d → K) (hnodes : Function.Injective node)
    (ell h split : Fin d → ℕ) (encode : K ≃ (Fin a → Bool))
    (hsplit : ∀ i, ell i + split i = h i * a)
    (hsum : (∑ i, h i) ≤ m) (hcard : Fintype.card K = 2 ^ a)
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : (∀ i, Fin (ell i) → Bool) → E) :
    (1 / (Fintype.card (Polynomial.degreeLT K m) : ℝ)) •
        (∑ p : Polynomial.degreeLT K m,
          g (polynomialBinaryPrefixMap node a m h ell split encode hsplit p)) =
      (1 / (Fintype.card (∀ i, Fin (ell i) → Bool) : ℝ)) •
        ∑ head : (∀ i, Fin (ell i) → Bool), g head := by
  classical
  let sampleCell := polynomialBinaryPrefixMap node a m h ell split encode hsplit
  have hfiber (head : ∀ i, Fin (ell i) → Bool) :
      Fintype.card {p : Polynomial.degreeLT K m // sampleCell p = head} =
        2 ^ (a * m - ∑ i, ell i) := by
    exact polynomialBinaryPrefix_fiber_card node hnodes a m h ell split encode hsplit
      hsum hcard head
  exact average_comp_of_constant_fiber_card sampleCell
    (2 ^ (a * m - ∑ i, ell i)) hfiber g

end SparseGridCertificate
