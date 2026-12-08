import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Take

namespace SparseGridCertificate

open Polynomial
open scoped Function

noncomputable instance degreeLTFintype {K : Type*} [Field K] [Fintype K]
    (m : ℕ) : Fintype (Polynomial.degreeLT K m) :=
  Fintype.ofEquiv (Fin m → K) (Polynomial.degreeLTEquiv K m).symm

/-- Vanishing of the first `k i` Taylor coefficients at pairwise distinct
nodes forces a polynomial of degree less than the total number of constraints
to vanish. This is the kernel statement behind the finite prefix-CRT map used
in polynomial digital nets. -/
theorem poly_eq_zero_of_taylor_prefixes
    {K : Type*} [Field K] {d : ℕ} (node : Fin d → K)
    (hnodes : Function.Injective node) (k : Fin d → ℕ)
    {p : K[X]} (hdeg : p.natDegree < ∑ i, k i)
    (hzero : ∀ i j, j < k i → (Polynomial.taylor (node i) p).coeff j = 0) :
    p = 0 := by
  classical
  let factor : Fin d → K[X] := fun i => (X - C (node i)) ^ k i
  have hdiv : ∀ i, factor i ∣ p := by
    intro i
    change (X - C (node i)) ^ k i ∣ p
    rw [Polynomial.X_sub_C_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
    intro j hj
    simpa [Polynomial.taylor_apply] using hzero i j hj
  have hpair : Pairwise (IsCoprime on factor) := by
    intro i j hij
    dsimp [factor]
    exact (Polynomial.pairwise_coprime_X_sub_C hnodes hij).pow
  have hprod : (∏ i : Fin d, factor i) ∣ p := by
    exact Finset.prod_dvd_of_coprime (hpair.set_pairwise _) (by
      intro i hi
      exact hdiv i)
  by_contra hp
  have hdeg_le : (∏ i : Fin d, factor i).natDegree ≤ p.natDegree :=
    Polynomial.natDegree_le_of_dvd hprod hp
  have hfactor_monic : ∀ i ∈ (Finset.univ : Finset (Fin d)), (factor i).Monic := by
    intro i hi
    dsimp [factor]
    exact (Polynomial.monic_X_sub_C (node i)).pow _
  have hfactor_degree : (∏ i : Fin d, factor i).natDegree = ∑ i, k i := by
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ) (f := factor)
      hfactor_monic]
    simp [factor]
  omega

/-- The finite Taylor-prefix map on polynomials of degree below the total
number of requested digits. -/
noncomputable def polynomialPrefixMap {K : Type*} [Field K] {d : ℕ}
    (node : Fin d → K) (k : Fin d → ℕ) :
    Polynomial.degreeLT K (∑ i, k i) →ₗ[K] (∀ i, Fin (k i) → K) where
  toFun p i j := (Polynomial.taylor (node i) (p : K[X])).coeff j
  map_add' p q := by
    funext i j
    simp
  map_smul' c p := by
    funext i j
    simp

/-- The Taylor-prefix map is an isomorphism: the constraints are independent
when their total number is the polynomial degree bound. -/
noncomputable def polynomialPrefixLinearEquiv
    {K : Type*} [Field K] {d : ℕ} (node : Fin d → K)
    (hnodes : Function.Injective node) (k : Fin d → ℕ) :
    Polynomial.degreeLT K (∑ i, k i) ≃ₗ[K] (∀ i, Fin (k i) → K) := by
  let F := polynomialPrefixMap node k
  have hF : Function.Injective F := by
    intro p q hpq
    apply Subtype.ext
    by_contra hsub
    have hpdeg : p.1.degree < (∑ i, k i : ℕ) := by
      simpa only [Polynomial.mem_degreeLT] using p.2
    have hqdeg : q.1.degree < (∑ i, k i : ℕ) := by
      simpa only [Polynomial.mem_degreeLT] using q.2
    have hdeg : (p.1 - q.1).degree < (∑ i, k i : ℕ) := by
      exact (degree_sub_le _ _).trans_lt (max_lt hpdeg hqdeg)
    have hdiff : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hsub
    have hnat : (p.1 - q.1).natDegree < ∑ i, k i :=
      (Polynomial.natDegree_lt_iff_degree_lt hdiff).2 hdeg
    have hvanish : ∀ i j, j < k i →
        (Polynomial.taylor (node i) (p.1 - q.1)).coeff j = 0 := by
      intro i j hj
      have h := congrFun (congrFun hpq i) ⟨j, hj⟩
      change (Polynomial.taylor (node i) p.1).coeff j =
        (Polynomial.taylor (node i) q.1).coeff j at h
      rw [map_sub, coeff_sub, h, sub_self]
    have hz := poly_eq_zero_of_taylor_prefixes node hnodes k hnat hvanish
    exact hsub (sub_eq_zero.mp hz)
  have hdim : Module.finrank K (Polynomial.degreeLT K (∑ i, k i)) =
      Module.finrank K (∀ i, Fin (k i) → K) := by
    rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K _)]
    simp only [Fintype.card_fin]
    rw [Module.finrank_pi_fintype]
    simp
  exact LinearEquiv.ofBijective F ⟨hF,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hF⟩

theorem polynomialPrefixMap_surjective
    {K : Type*} [Field K] {d : ℕ} (node : Fin d → K)
    (hnodes : Function.Injective node) (k : Fin d → ℕ) :
    Function.Surjective (polynomialPrefixMap node k) :=
  (polynomialPrefixLinearEquiv node hnodes k).surjective

/-- Prefix data of total length at most `m` is read from the first `m`
coefficients of the polynomial. -/
noncomputable def polynomialPrefixMapBound {K : Type*} [Field K] {d : ℕ}
    (node : Fin d → K) (k : Fin d → ℕ) (m : ℕ) :
    Polynomial.degreeLT K m →ₗ[K] (∀ i, Fin (k i) → K) where
  toFun p i j := (Polynomial.taylor (node i) (p : K[X])).coeff j
  map_add' p q := by
    funext i j
    simp
  map_smul' c p := by
    funext i j
    simp

theorem polynomialPrefixMapBound_surjective
    {K : Type*} [Field K] {d : ℕ} (node : Fin d → K)
    (hnodes : Function.Injective node) (k : Fin d → ℕ) {m : ℕ}
    (hm : (∑ i, k i) ≤ m) :
    Function.Surjective (polynomialPrefixMapBound node k m) := by
  intro y
  obtain ⟨p, hp⟩ := polynomialPrefixMap_surjective node hnodes k y
  refine ⟨Submodule.inclusion (Polynomial.degreeLT_mono hm) p, ?_⟩
  exact hp

/-- Translating by a chosen preimage identifies every nonempty linear-map
fiber with its kernel. -/
def linearMapFiberEquivKernel {K V W : Type*} [Semiring K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F : V →ₗ[K] W) (x₀ : V) (y : W) (hx₀ : F x₀ = y) :
    {x : V // F x = y} ≃ LinearMap.ker F where
  toFun x := ⟨x.1 - x₀, by
    change F (x.1 - x₀) = 0
    rw [map_sub, x.2, hx₀, sub_self]⟩
  invFun x := ⟨x.1 + x₀, by rw [map_add, x.2, hx₀, zero_add]⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp

/-- The finite prefix-CRT theorem: for a finite field, every prescribed set of
Taylor prefixes of total length `s ≤ m` occurs exactly `|K|^(m-s)` times among
polynomials of degree `< m`. -/
theorem polynomialPrefixMapBound_fiber_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (node : Fin d → K) (hnodes : Function.Injective node)
    (k : Fin d → ℕ) {m : ℕ} (hm : (∑ i, k i) ≤ m)
    (y : ∀ i, Fin (k i) → K) :
    Fintype.card {p : Polynomial.degreeLT K m // polynomialPrefixMapBound node k m p = y} =
      Fintype.card K ^ (m - ∑ i, k i) := by
  classical
  let F := polynomialPrefixMapBound node k m
  have hsurj : Function.Surjective F := polynomialPrefixMapBound_surjective node hnodes k hm
  have hsrc : Module.finrank K (Polynomial.degreeLT K m) = m := by
    rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K m)]
    simp
  have htgt : Module.finrank K (∀ i, Fin (k i) → K) = ∑ i, k i := by
    rw [Module.finrank_pi_fintype]
    simp
  have hker : Module.finrank K (LinearMap.ker F) = m - ∑ i, k i := by
    have hsum := LinearMap.finrank_range_add_finrank_ker F
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hsum
    rw [hsrc, htgt] at hsum
    omega
  obtain ⟨p₀, hp₀⟩ := hsurj y
  rw [Fintype.card_congr (linearMapFiberEquivKernel F p₀ y hp₀)]
  rw [Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker F), hker]

/-- Restriction to the head of a bit word has a fiber consisting of all free
tails. -/
def bitPrefixFiberEquiv {ell r : ℕ} (head : Fin ell → Bool) :
    {word : Fin (ell + r) → Bool // (fun i => word (i.castAdd r)) = head} ≃
      (Fin r → Bool) where
  toFun word i := word.1 (i.natAdd ell)
  invFun tail := ⟨Fin.append head tail, by funext i; simp⟩
  left_inv word := by
    apply Subtype.ext
    calc
      Fin.append head (fun i => word.1 (i.natAdd ell)) =
          Fin.append (fun i => word.1 (i.castAdd r))
            (fun i => word.1 (i.natAdd ell)) := by
              exact congrArg (fun xs => Fin.append xs
                (fun i => word.1 (i.natAdd ell))) word.2.symm
      _ = word.1 := Fin.append_castAdd_natAdd
  right_inv tail := by
    funext i
    simp

theorem bitPrefixFiber_card {ell r : ℕ} (head : Fin ell → Bool) :
    Fintype.card {word : Fin (ell + r) → Bool //
      (fun i => word (i.castAdd r)) = head} = 2 ^ r := by
  rw [Fintype.card_congr (bitPrefixFiberEquiv head)]
  simp [Fintype.card_fun]

/-- A block of `a` bits encodes one symbol of K. Concatenating `h` blocks
identifies symbol words with bit words of length `h*a`. -/
noncomputable def symbolBitsEquiv {K : Type*} (a h : ℕ)
    (encode : K ≃ (Fin a → Bool)) :
    (Fin h → K) ≃ (Fin (h * a) → Bool) where
  toFun word bit :=
    let ij := finProdFinEquiv.symm bit
    encode (word ij.1) ij.2
  invFun bits i := encode.symm (fun j => bits (finProdFinEquiv (i, j)))
  left_inv word := by
    funext i
    apply encode.injective
    funext j
    simp
  right_inv bits := by
    funext bit
    change encode (encode.symm (fun j =>
      bits (finProdFinEquiv ((finProdFinEquiv.symm bit).1, j))))
        (finProdFinEquiv.symm bit).2 = bits bit
    rw [Equiv.apply_symm_apply]
    change bits (finProdFinEquiv (finProdFinEquiv.symm bit)) = bits bit
    exact congrArg bits (finProdFinEquiv.apply_symm_apply bit)

/-- The first `ell` bits of a sequence of `h` symbols, split into blocks of
`a` bits per symbol. `split` records the tail length explicitly. -/
noncomputable def symbolBitPrefix {K : Type*} (a h ell split : ℕ)
    (encode : K ≃ (Fin a → Bool)) (hsplit : ell + split = h * a)
    (word : Fin h → K) : Fin ell → Bool :=
  fun i => symbolBitsEquiv a h encode word (Fin.cast hsplit (i.castAdd split))

theorem symbolBitPrefix_eq_take {K : Type*} (a h ell split : ℕ)
    (encode : K ≃ (Fin a → Bool)) (hsplit : ell + split = h * a)
    (word : Fin h → K) :
    symbolBitPrefix a h ell split encode hsplit word =
      Fin.take ell (by omega) (symbolBitsEquiv a h encode word) := by
  funext i
  change symbolBitsEquiv a h encode word (Fin.cast hsplit (i.castAdd split)) =
    symbolBitsEquiv a h encode word (Fin.castLE (by omega) i)
  exact congrArg (symbolBitsEquiv a h encode word) (Fin.ext rfl)

theorem symbolBitsEquiv_take {K : Type*} (a h m : ℕ)
    (encode : K ≃ (Fin a → Bool)) (hle : h ≤ m) (word : Fin m → K) :
    symbolBitsEquiv a h encode (Fin.take h hle word) =
      Fin.take (h * a) (Nat.mul_le_mul_right a hle) (symbolBitsEquiv a m encode word) := by
  funext bit
  let hm := Nat.mul_le_mul_right a hle
  have hdiv : (Fin.castLE hle bit.divNat : Fin m) = (Fin.castLE hm bit).divNat := by
    apply Fin.ext
    simp [Fin.divNat]
  have hmod : bit.modNat = (Fin.castLE hm bit).modNat := by
    apply Fin.ext
    simp [Fin.modNat]
  change encode (word (Fin.castLE hle bit.divNat)) bit.modNat =
    encode (word ((Fin.castLE hm bit).divNat)) ((Fin.castLE hm bit).modNat)
  rw [hdiv, hmod]

noncomputable def symbolBitPrefixFiberEquiv {K : Type*} (a h ell split : ℕ)
    (encode : K ≃ (Fin a → Bool)) (hsplit : ell + split = h * a)
    (head : Fin ell → Bool) :
    {word : Fin h → K // symbolBitPrefix a h ell split encode hsplit word = head} ≃
      {bits : Fin (ell + split) → Bool //
        (fun i => bits (i.castAdd split)) = head} where
  toFun word := ⟨fun i => symbolBitsEquiv a h encode word.1 (Fin.cast hsplit i), by
    funext i
    exact congrFun word.2 i⟩
  invFun bits := ⟨(symbolBitsEquiv a h encode).symm
      (fun i => bits.1 (Fin.cast hsplit.symm i)), by
    funext i
    simpa [symbolBitPrefix] using congrFun bits.2 i⟩
  left_inv word := by
    apply Subtype.ext
    apply (symbolBitsEquiv a h encode).injective
    funext i
    simp
  right_inv bits := by
    apply Subtype.ext
    funext i
    simp

theorem symbolBitPrefixFiber_card {K : Type*} [Fintype K]
    (a h ell split : ℕ) (encode : K ≃ (Fin a → Bool))
    (hsplit : ell + split = h * a) (head : Fin ell → Bool) :
    Fintype.card {word : Fin h → K //
      symbolBitPrefix a h ell split encode hsplit word = head} = 2 ^ split := by
  rw [Fintype.card_congr (symbolBitPrefixFiberEquiv a h ell split encode hsplit head)]
  exact bitPrefixFiber_card head

noncomputable def goodSymbolPrefixesEquiv {K : Type*} (a : ℕ) {d : ℕ}
    (h ell split : Fin d → ℕ) (encode : K ≃ (Fin a → Bool))
    (hsplit : ∀ i, ell i + split i = h i * a)
    (head : ∀ i, Fin (ell i) → Bool) :
    {y : ∀ i, Fin (h i) → K //
      ∀ i, symbolBitPrefix a (h i) (ell i) (split i) encode (hsplit i) (y i) = head i} ≃
    (∀ i, {x : Fin (h i) → K //
      symbolBitPrefix a (h i) (ell i) (split i) encode (hsplit i) x = head i}) where
  toFun y i := ⟨y.1 i, y.2 i⟩
  invFun x := ⟨fun i => (x i).1, fun i => (x i).2⟩
  left_inv y := by
    apply Subtype.ext
    funext i
    rfl
  right_inv x := by
    funext i
    apply Subtype.ext
    rfl

noncomputable def polynomialBinaryPrefixMap {K : Type*} [Field K] {d : ℕ}
    (node : Fin d → K) (a m : ℕ) (h ell split : Fin d → ℕ)
    (encode : K ≃ (Fin a → Bool))
    (hsplit : ∀ i, ell i + split i = h i * a) :
    Polynomial.degreeLT K m → (∀ i, Fin (ell i) → Bool) :=
  fun p i => symbolBitPrefix a (h i) (ell i) (split i) encode (hsplit i)
    ((polynomialPrefixMapBound node h m) p i)

noncomputable def polynomialBinaryFiberEquiv {K : Type*} [Field K] {d : ℕ}
    (node : Fin d → K) (a m : ℕ) (h ell split : Fin d → ℕ)
    (encode : K ≃ (Fin a → Bool))
    (hsplit : ∀ i, ell i + split i = h i * a)
    (head : ∀ i, Fin (ell i) → Bool) :
    {p : Polynomial.degreeLT K m //
      polynomialBinaryPrefixMap node a m h ell split encode hsplit p = head} ≃
    Σ y : {y : ∀ i, Fin (h i) → K //
      ∀ i, symbolBitPrefix a (h i) (ell i) (split i) encode (hsplit i) (y i) = head i},
      {p : Polynomial.degreeLT K m // polynomialPrefixMapBound node h m p = y.1} where
  toFun p := ⟨⟨polynomialPrefixMapBound node h m p.1, by
      intro i
      exact congrFun p.2 i⟩, ⟨p.1, rfl⟩⟩
  invFun x := ⟨x.2.1, by
    funext i
    change symbolBitPrefix a (h i) (ell i) (split i) encode (hsplit i)
      ((polynomialPrefixMapBound node h m x.2.1) i) = head i
    rw [x.2.2]
    exact x.1.2 i⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv x := by
    rcases x with ⟨⟨y, hy⟩, ⟨p, hp⟩⟩
    apply Sigma.ext
    · apply Subtype.ext
      exact hp
    · cases hp
      rfl

theorem polynomialBinaryPrefix_fiber_card {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {d : ℕ} (node : Fin d → K)
    (hnodes : Function.Injective node) (a m : ℕ)
    (h ell split : Fin d → ℕ) (encode : K ≃ (Fin a → Bool))
    (hsplit : ∀ i, ell i + split i = h i * a)
    (hm : (∑ i, h i) ≤ m) (hcard : Fintype.card K = 2 ^ a)
    (head : ∀ i, Fin (ell i) → Bool) :
    Fintype.card {p : Polynomial.degreeLT K m //
      polynomialBinaryPrefixMap node a m h ell split encode hsplit p = head} =
      2 ^ (a * m - ∑ i, ell i) := by
  classical
  let F := polynomialPrefixMapBound node h m
  let Good := {y : ∀ i, Fin (h i) → K //
    ∀ i, symbolBitPrefix a (h i) (ell i) (split i) encode (hsplit i) (y i) = head i}
  have hGood : Fintype.card Good = 2 ^ ∑ i, split i := by
    rw [Fintype.card_congr (goodSymbolPrefixesEquiv a h ell split encode hsplit head)]
    simp only [Fintype.card_pi]
    calc
      (∏ i : Fin d, Fintype.card {x : Fin (h i) → K //
          symbolBitPrefix a (h i) (ell i) (split i) encode (hsplit i) x = head i}) =
          ∏ i : Fin d, 2 ^ split i := by
        apply Finset.prod_congr rfl
        intro i _
        exact symbolBitPrefixFiber_card a (h i) (ell i) (split i) encode
          (hsplit i) (head i)
      _ = 2 ^ ∑ i, split i := by
        simpa using Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin d)) split 2
  let fiberEquiv := polynomialBinaryFiberEquiv node a m h ell split encode hsplit head
  rw [Fintype.card_congr fiberEquiv, Fintype.card_sigma]
  calc
    (∑ y : Good, Fintype.card {p : Polynomial.degreeLT K m // F p = y.1}) =
        ∑ _y : Good, Fintype.card K ^ (m - ∑ i, h i) := by
      apply Finset.sum_congr rfl
      intro y _
      exact polynomialPrefixMapBound_fiber_card node hnodes h hm y.1
    _ = Fintype.card Good * Fintype.card K ^ (m - ∑ i, h i) := by simp
    _ = 2 ^ (a * m - ∑ i, ell i) := by
      rw [hGood, hcard]
      have hsum : (∑ i, ell i) + (∑ i, split i) = a * (∑ i, h i) := by
        calc
          _ = ∑ i, (ell i + split i) := by rw [← Finset.sum_add_distrib]
          _ = ∑ i, h i * a := by
            apply Finset.sum_congr rfl
            intro i _
            exact hsplit i
          _ = a * (∑ i, h i) := by
            rw [← Finset.sum_mul]
            ring
      have hmul : a * (m - ∑ i, h i) + a * (∑ i, h i) = a * m := by
        rw [Nat.mul_sub_left_distrib]
        exact Nat.sub_add_cancel (Nat.mul_le_mul_left a hm)
      have hexp : (∑ i, split i) + a * (m - ∑ i, h i) =
          a * m - ∑ i, ell i := by omega
      rw [← pow_mul, ← pow_add]
      exact congrArg (fun n : ℕ => 2 ^ n) hexp

/-- Rounding binary levels up to whole `a`-bit symbol blocks costs at most
`a-1` additional bits per coordinate. Hence the dimension-only allowance
`d*(a-1)` preserves the polynomial degree budget. -/
theorem roundedSymbolLevels_budget {a m d : ℕ} (ha : 0 < a)
    (ell h : Fin d → ℕ)
    (hlo : ∀ i, ell i ≤ a * h i)
    (hhi : ∀ i, a * h i ≤ ell i + (a - 1))
    (hbudget : (∑ i, ell i) + d * (a - 1) ≤ a * m) :
    (∑ i, h i) ≤ m := by
  have hmul : a * (∑ i, h i) ≤ a * m := by
    calc
      a * (∑ i, h i) = ∑ i, a * h i := by rw [Finset.mul_sum]
      _ ≤ ∑ i, (ell i + (a - 1)) := by
        apply Finset.sum_le_sum
        intro i _
        exact hhi i
      _ = (∑ i, ell i) + d * (a - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
        simp [nsmul_eq_mul]
      _ ≤ a * m := hbudget
  exact Nat.le_of_mul_le_mul_left hmul ha

theorem polynomialBinaryPrefix_rounded_fiber_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (node : Fin d → K) (hnodes : Function.Injective node)
    (a m : ℕ) (h ell : Fin d → ℕ)
    (encode : K ≃ (Fin a → Bool)) (hcard : Fintype.card K = 2 ^ a)
    (ha : 0 < a) (hlo : ∀ i, ell i ≤ a * h i)
    (hhi : ∀ i, a * h i ≤ ell i + (a - 1))
    (hbudget : (∑ i, ell i) + d * (a - 1) ≤ a * m)
    (head : ∀ i, Fin (ell i) → Bool) :
    Fintype.card {p : Polynomial.degreeLT K m //
      polynomialBinaryPrefixMap node a m h ell
        (fun i => a * h i - ell i) encode
        (fun i => (Nat.add_sub_cancel' (hlo i)).trans (Nat.mul_comm a (h i))) p = head} =
      2 ^ (a * m - ∑ i, ell i) := by
  apply polynomialBinaryPrefix_fiber_card node hnodes a m h ell
    (fun i => a * h i - ell i) encode
    (fun i => (Nat.add_sub_cancel' (hlo i)).trans (Nat.mul_comm a (h i)))
    (roundedSymbolLevels_budget ha ell h hlo hhi hbudget) hcard head

end SparseGridCertificate
