import SparseGridCertificate.DigitalCorrectionQuadrature
import SparseGridCertificate.TensorCellAverages
import SparseGridCertificate.DyadicTablePower

namespace SparseGridCertificate

open Polynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
noncomputable local instance actualQuadratureFaureFintype (a : ℕ) :
    Fintype (FaureField a) := Fintype.ofFinite (FaureField a)

/-- The first `ell i` binary digits of each placed Faure coordinate. -/
noncomputable def faureBinarySampleHead {d a m : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (ell : Fin d → ℕ)
    (hbits : ∀ i, ell i ≤ m * a)
    (p : Polynomial.degreeLT (FaureField a) m) :
    (i : Fin d) → Fin (ell i) → Bool := fun i =>
  Fin.take (ell i) (hbits i)
    (polynomialDigitalBits (faureNodes ha hd) a m (faureFieldEncoding ha) p i)

/-- Exact cell multiplicity when the binary rectangle budget fits the Faure
polynomial degree. The `d*(a-1)` allowance pays for rounding each coordinate
up to a complete extension-field symbol. -/
theorem faureBinarySampleHead_fiber_card {d a m : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (ell : Fin d → ℕ)
    (hbudget : (∑ i, ell i) + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, ell i ≤ m * a)
    (head : (i : Fin d) → Fin (ell i) → Bool) :
    Fintype.card {p : Polynomial.degreeLT (FaureField a) m //
      faureBinarySampleHead ha hd ell hbits p = head} =
      2 ^ (a * m - ∑ i, ell i) := by
  classical
  have haPos : 0 < a := Nat.pos_of_ne_zero ha
  let h : Fin d → ℕ := fun i => ell i ⌈/⌉ a
  let split : Fin d → ℕ := fun i => a * h i - ell i
  have hlo : ∀ i, ell i ≤ a * h i := by
    intro i
    simpa [h, nsmul_eq_mul] using le_smul_ceilDiv (a := a) (b := ell i) haPos
  have hhi : ∀ i, a * h i ≤ ell i + (a - 1) := by
    intro i
    exact nat_mul_ceilDiv_le_add_pred haPos
  have hsplit : ∀ i, ell i + split i = h i * a := by
    intro i
    simp only [split]
    rw [Nat.add_sub_of_le (hlo i), Nat.mul_comm]
  have hsum : (∑ i, h i) ≤ m :=
    roundedSymbolLevels_budget haPos ell h hlo hhi hbudget
  have hbound : ∀ i, h i ≤ m := by
    intro i
    exact (Finset.single_le_sum (f := fun j => h j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hsum
  have hbits' : ∀ i, ell i ≤ m * a := by
    intro i
    calc
      ell i ≤ a * h i := hlo i
      _ ≤ a * m := Nat.mul_le_mul_left a (hbound i)
      _ = m * a := Nat.mul_comm _ _
  have hexact := polynomialBinaryPrefix_rounded_fiber_card
    (faureNodes ha hd) (faureNodes_injective ha hd) a m h ell
    (faureFieldEncoding ha) (faureField_card ha) haPos hlo hhi hbudget head
  have hiff (p : Polynomial.degreeLT (FaureField a) m) :
      faureBinarySampleHead ha hd ell hbits' p = head ↔
        polynomialBinaryPrefixMap (faureNodes ha hd) a m h ell split
          (faureFieldEncoding ha) hsplit p = head := by
    have hpref := polynomialDigitalPrefix_eq_roundedPrefix
      (faureNodes ha hd) a m (faureFieldEncoding ha) h ell split hsplit
      hbound hbits' p
    constructor
    · intro heq
      funext i
      exact (hpref i).symm.trans (congrFun heq i)
    · intro heq
      funext i
      exact (hpref i).trans (congrFun heq i)
  rw [Fintype.card_congr (subtypeIffEquiv hiff)]
  exact hexact

/-- Exact averaging on all descendant rectangles whose total additional
resolution is at most the chosen Faure budget. This is the actual binary-cell
form of the balanced Faure fiber theorem. -/
theorem faureBinarySampleHead_average_exact {d a m : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (ell : Fin d → ℕ)
    (hbudget : (∑ i, ell i) + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, ell i ≤ m * a)
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : ((i : Fin d) → Fin (ell i) → Bool) → E) :
    (1 / (Fintype.card (Polynomial.degreeLT (FaureField a) m) : ℝ)) •
      ∑ p : Polynomial.degreeLT (FaureField a) m,
        g (faureBinarySampleHead ha hd ell hbits p) =
    (1 / (Fintype.card ((i : Fin d) → Fin (ell i) → Bool) : ℝ)) •
      ∑ head, g head := by
  classical
  let sampleCell := faureBinarySampleHead ha hd ell hbits
  have hfiber (head : (i : Fin d) → Fin (ell i) → Bool) :
      Fintype.card {p : Polynomial.degreeLT (FaureField a) m // sampleCell p = head} =
        2 ^ (a * m - ∑ i, ell i) := by
    exact faureBinarySampleHead_fiber_card ha hd ell hbudget hbits head
  exact average_comp_of_constant_fiber_card sampleCell
    (2 ^ (a * m - ∑ i, ell i)) hfiber g

/-- For a finer dyadic rectangle, scale every coordinate back by the ratio
`n / q`. The resulting coarse levels sum to at most `n` and lose fewer than
dimension-many levels. -/
noncomputable def faureCoarseLevels {d : ℕ} (ell : Fin d → ℕ) (n q : ℕ)
    (hq : q = ∑ i, ell i) : Fin d → ℕ := fun i => ell i * n / q

theorem faureCoarseLevels_sum_bounds {d : ℕ} (ell : Fin d → ℕ) (n q : ℕ)
    (hq : q = ∑ i, ell i) (hnq : n ≤ q) (hqpos : 0 < q) :
    n - d ≤ ∑ i, faureCoarseLevels ell n q hq i ∧
      (∑ i, faureCoarseLevels ell n q hq i) ≤ n := by
  classical
  let coarse := faureCoarseLevels ell n q hq
  let rem : Fin d → ℕ := fun i => (ell i * n) % q
  have hdiv (i : Fin d) : q * coarse i + rem i = ell i * n := by
    dsimp [coarse, faureCoarseLevels, rem]
    rw [Nat.div_add_mod]
  have hsum : q * (∑ i, coarse i) + ∑ i, rem i = q * n := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i, (q * coarse i + rem i) := by rw [Finset.sum_add_distrib]
      _ = ∑ i, ell i * n := by
        apply Finset.sum_congr rfl
        intro i _
        exact hdiv i
      _ = q * n := by rw [← Finset.sum_mul, hq]
  have hremNonneg : 0 ≤ ∑ i, rem i := Nat.zero_le _
  have hsumLe : ∑ i, coarse i ≤ n := by
    have hmul : q * (∑ i, coarse i) ≤ q * n := by omega
    exact Nat.le_of_mul_le_mul_left (by simpa using hmul) hqpos
  have hremBound : ∑ i, rem i ≤ d * q := by
    calc
      _ ≤ ∑ _i : Fin d, (q - 1) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [rem]
        exact Nat.le_pred_of_lt (Nat.mod_lt _ hqpos)
      _ = d * (q - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * q := Nat.mul_le_mul_left d (Nat.sub_le _ _)
  have hlowMul : q * n ≤ q * (∑ i, coarse i) + d * q := by omega
  have hmulLower : q * n ≤ q * ((∑ i, coarse i) + d) := by
    calc
      _ ≤ q * (∑ i, coarse i) + d * q := hlowMul
      _ = q * ((∑ i, coarse i) + d) := by ring
  have hsumLower : n ≤ (∑ i, coarse i) + d :=
    Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_add, Nat.mul_comm] using hmulLower) hqpos
  constructor
  · simpa [coarse] using (Nat.sub_le_iff_le_add.mpr hsumLower)
  · exact hsumLe

/-- Fine prefix fibers are bounded by the exactly balanced fibers of a coarser
partition. -/
theorem faureBinarySampleHead_fiber_card_le_of_coarse {d a m : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (ell coarse : Fin d → ℕ)
    (hcoarse : ∀ i, coarse i ≤ ell i)
    (hbudget : (∑ i, coarse i) + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, ell i ≤ m * a)
    (head : (i : Fin d) → Fin (ell i) → Bool) :
    Fintype.card {p : Polynomial.degreeLT (FaureField a) m //
      faureBinarySampleHead ha hd ell hbits p = head} ≤
      2 ^ (a * m - ∑ i, coarse i) := by
  classical
  let coarseHead : (i : Fin d) → Fin (coarse i) → Bool := fun i =>
    Fin.take (coarse i) (hcoarse i) (head i)
  let coarseSample := faureBinarySampleHead ha hd coarse
    (fun i => (hcoarse i).trans (hbits i))
  have hcard := faureBinarySampleHead_fiber_card ha hd coarse hbudget
    (fun i => (hcoarse i).trans (hbits i)) coarseHead
  let inject : {p : Polynomial.degreeLT (FaureField a) m //
      faureBinarySampleHead ha hd ell hbits p = head} →
      {p : Polynomial.degreeLT (FaureField a) m // coarseSample p = coarseHead} :=
    fun p => ⟨p.1, by
      funext i
      have hp := congrFun p.2 i
      change Fin.take (coarse i) (hcoarse i)
          (Fin.take (ell i) (hbits i)
            (polynomialDigitalBits (faureNodes ha hd) a m (faureFieldEncoding ha) p.1 i)) =
        Fin.take (coarse i) (hcoarse i) (head i)
      have htake : Fin.take (coarse i) (hcoarse i)
          (Fin.take (ell i) (hbits i)
            (polynomialDigitalBits (faureNodes ha hd) a m (faureFieldEncoding ha) p.1 i)) =
          Fin.take (coarse i) ((hcoarse i).trans (hbits i))
            (polynomialDigitalBits (faureNodes ha hd) a m (faureFieldEncoding ha) p.1 i) := by
        funext j
        apply congrArg
        apply Fin.ext
        rfl
      have hp' : Fin.take (ell i) (hbits i)
          (polynomialDigitalBits (faureNodes ha hd) a m (faureFieldEncoding ha) p.1 i) =
          head i := by simpa [faureBinarySampleHead] using hp
      calc
        _ = Fin.take (coarse i) ((hcoarse i).trans (hbits i))
              (polynomialDigitalBits (faureNodes ha hd) a m (faureFieldEncoding ha) p.1 i) := htake
        _ = _ := congrArg (Fin.take (coarse i) (hcoarse i)) hp'
    ⟩
  have hinj : Function.Injective inject := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z => z.1) h
  have hcard' : Fintype.card {p : Polynomial.degreeLT (FaureField a) m //
      coarseSample p = coarseHead} = 2 ^ (a * m - ∑ i, coarse i) := by
    simpa [coarseSample, coarseHead] using hcard
  exact (Fintype.card_le_of_injective inject hinj).trans (le_of_eq hcard')

/-- Every fine Faure prefix fiber is bounded by the exact fiber count of a
coarse partition with nearly the full requested resolution. -/
theorem faureBinarySampleHead_fiber_card_le_finer {d a m n q : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (ell : Fin d → ℕ)
    (hq : q = ∑ i, ell i) (hnq : n < q)
    (hbudget : n + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, ell i ≤ m * a)
    (head : (i : Fin d) → Fin (ell i) → Bool) :
    Fintype.card {p : Polynomial.degreeLT (FaureField a) m //
      faureBinarySampleHead ha hd ell hbits p = head} ≤
      2 ^ (a * m - ∑ i, faureCoarseLevels ell n q hq i) := by
  have hqpos : 0 < q := by omega
  have hlevels := faureCoarseLevels_sum_bounds ell n q hq (by omega) hqpos
  have hcoarse (i : Fin d) : faureCoarseLevels ell n q hq i ≤ ell i := by
    have hnum : ell i * n ≤ ell i * q := Nat.mul_le_mul_left _ (by omega)
    have hdiv := Nat.div_mul_le_self (ell i * n) q
    have hmul : q * (ell i * n / q) ≤ q * ell i := by
      calc
        _ = (ell i * n / q) * q := by ring
        _ ≤ ell i * n := hdiv
        _ ≤ ell i * q := hnum
        _ = q * ell i := by ring
    exact Nat.le_of_mul_le_mul_left (by simpa [faureCoarseLevels] using hmul) hqpos
  have hcoarseBudget :
      (∑ i, faureCoarseLevels ell n q hq i) + d * (a - 1) ≤ a * m := by
    omega
  exact faureBinarySampleHead_fiber_card_le_of_coarse ha hd ell
    (faureCoarseLevels ell n q hq) hcoarse hcoarseBudget hbits head

/-- A bounded number of samples in each cell bounds sums of every
nonnegative cell weight. -/
theorem sum_comp_le_mul_sum_of_fiber_card
    {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (sampleCell : I → C) (fiberBound : ℕ)
    (hcard : ∀ c : C, Fintype.card {i : I // sampleCell i = c} ≤ fiberBound)
    (g : C → ℝ) (hg : ∀ c, 0 ≤ g c) :
    (∑ i : I, g (sampleCell i)) ≤ (fiberBound : ℝ) * ∑ c : C, g c := by
  classical
  rw [← Fintype.sum_fiberwise' sampleCell g]
  calc
    (∑ c : C, ∑ _i : {i : I // sampleCell i = c}, g c) =
        ∑ c : C, (Fintype.card {i : I // sampleCell i = c} : ℝ) * g c := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ c : C, (fiberBound : ℝ) * g c := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard c) (hg c)
    _ = (fiberBound : ℝ) * ∑ c : C, g c := by rw [Finset.mul_sum]

/-- Finite vector-valued quadrature with bounded sample-cell multiplicity.
The multiplicity factor replaces the no-collision hypothesis in the usual
finite estimate. -/
theorem finite_quadrature_error_bound_normed_fiber
    {I C E : Type*} [Fintype I] [Fintype C] [Nonempty I] [Nonempty C]
    [DecidableEq C] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (sampleCell : I → C) (fiberBound : ℕ)
    (hfiber : ∀ c : C, Fintype.card {i : I // sampleCell i = c} ≤ fiberBound)
    (n q r : ℕ) (hI : (Fintype.card I : ℝ) = (2 : ℝ) ^ n)
    (hC : (Fintype.card C : ℝ) = (2 : ℝ) ^ q)
    (hfactor :
      ((fiberBound : ℝ) * (2 : ℝ) ^ q) / (2 : ℝ) ^ n ≤ (2 : ℝ) ^ r)
    (g : C → E) {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖(1 / (Fintype.card I : ℝ)) • (∑ i : I, g (sampleCell i)) -
      (1 / (Fintype.card C : ℝ)) • (∑ c : C, g c)‖ ≤
      2 * ((2 : ℝ) ^ r) ^ (1 / σ) *
        ((∑ c : C, ‖g c‖ ^ σ) / (Fintype.card C : ℝ)) ^ (1 / σ) := by
  classical
  let NI : ℝ := (Fintype.card I : ℝ)
  let NC : ℝ := (Fintype.card C : ℝ)
  let qSample : E := (1 / NI) • ∑ i : I, g (sampleCell i)
  let qExact : E := (1 / NC) • ∑ c : C, g c
  let sampleMoment : ℝ := (∑ i : I, ‖g (sampleCell i)‖ ^ σ) / NI
  let cellMoment : ℝ := (∑ c : C, ‖g c‖ ^ σ) / NC
  let sampleRoot : ℝ := sampleMoment ^ (1 / σ)
  let cellRoot : ℝ := cellMoment ^ (1 / σ)
  let factor : ℝ := ((2 : ℝ) ^ r) ^ (1 / σ)
  have hNI : 0 < NI := by dsimp [NI]; rw [hI]; positivity
  have hNC : 0 < NC := by dsimp [NC]; rw [hC]; positivity
  have hcellNonneg : 0 ≤ ∑ c : C, ‖g c‖ ^ σ := by
    apply Finset.sum_nonneg
    intro c _
    positivity
  have hsampleLe :
      (∑ i : I, ‖g (sampleCell i)‖ ^ σ) ≤
        (fiberBound : ℝ) * ∑ c : C, ‖g c‖ ^ σ := by
    apply sum_comp_le_mul_sum_of_fiber_card sampleCell fiberBound hfiber
    intro c
    positivity
  have hmoment : sampleMoment ≤ ((2 : ℝ) ^ r) * cellMoment := by
    dsimp [sampleMoment, cellMoment, NI, NC]
    rw [hI, hC]
    calc
      (∑ i : I, ‖g (sampleCell i)‖ ^ σ) / (2 : ℝ) ^ n ≤
          ((fiberBound : ℝ) * ∑ c : C, ‖g c‖ ^ σ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hsampleLe (by positivity)
      _ = ((fiberBound : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ n) *
            ((∑ c : C, ‖g c‖ ^ σ) / (2 : ℝ) ^ q) := by
        field_simp
      _ ≤ ((2 : ℝ) ^ r) *
            ((∑ c : C, ‖g c‖ ^ σ) / (2 : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_right hfactor (div_nonneg hcellNonneg (by positivity))
  have hsampleNorm : ‖qSample‖ ≤ sampleRoot := by
    have hsum : ‖∑ i : I, g (sampleCell i)‖ ≤ ∑ i : I, ‖g (sampleCell i)‖ := by
      simpa using (norm_sum_le (s := Finset.univ) (f := fun i : I => g (sampleCell i)))
    have hmean := finite_uniform_norm_mean_le_rpow_mean
      (g := fun i : I => g (sampleCell i)) hσ
    dsimp [qSample, sampleMoment, sampleRoot, NI]
    have hcoef : 0 < 1 / (Fintype.card I : ℝ) := one_div_pos.mpr hNI
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoef]
    calc
      (1 / (Fintype.card I : ℝ)) * ‖∑ i : I, g (sampleCell i)‖ ≤
          (1 / (Fintype.card I : ℝ)) * ∑ i : I, ‖g (sampleCell i)‖ :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (∑ i : I, ‖g (sampleCell i)‖) / (Fintype.card I : ℝ) := by
        rw [one_div]
        ring
      _ ≤ ((∑ i : I, ‖g (sampleCell i)‖ ^ σ) / (Fintype.card I : ℝ)) ^ (1 / σ) := hmean
  have hexactNorm : ‖qExact‖ ≤ cellRoot := by
    have hsum : ‖∑ c : C, g c‖ ≤ ∑ c : C, ‖g c‖ := by
      simpa using (norm_sum_le (s := Finset.univ) (f := g))
    have hmean := finite_uniform_norm_mean_le_rpow_mean (g := g) hσ
    dsimp [qExact, cellMoment, cellRoot, NC]
    have hcoef : 0 < 1 / (Fintype.card C : ℝ) := one_div_pos.mpr hNC
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoef]
    calc
      (1 / (Fintype.card C : ℝ)) * ‖∑ c : C, g c‖ ≤
          (1 / (Fintype.card C : ℝ)) * ∑ c : C, ‖g c‖ :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (∑ c : C, ‖g c‖) / (Fintype.card C : ℝ) := by
        rw [one_div]
        ring
      _ ≤ ((∑ c : C, ‖g c‖ ^ σ) / (Fintype.card C : ℝ)) ^ (1 / σ) := hmean
  have hrootMoment : sampleRoot ≤ factor * cellRoot := by
    dsimp [sampleRoot, factor, sampleMoment, cellMoment]
    have hbase : 0 ≤ (∑ i : I, ‖g (sampleCell i)‖ ^ σ) / NI := by positivity
    have hcomp := Real.rpow_le_rpow hbase hmoment (by positivity : 0 ≤ 1 / σ)
    have hmul :
        ((2 : ℝ) ^ r * ((∑ c : C, ‖g c‖ ^ σ) / NC)) ^ (1 / σ) =
          factor * cellRoot := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [hmul] at hcomp
    exact hcomp
  have hbase : 1 ≤ (2 : ℝ) ^ r := by
    exact_mod_cast Nat.one_le_pow _ 2 (by omega)
  have hfactorGe : 1 ≤ factor := by
    dsimp [factor]
    simpa using Real.rpow_le_rpow (by norm_num : 0 ≤ (1 : ℝ)) hbase
      (by positivity : 0 ≤ 1 / σ)
  have hcellRootNonneg : 0 ≤ cellRoot := by
    dsimp [cellRoot]
    apply Real.rpow_nonneg
    positivity
  have hexactNorm' : ‖qExact‖ ≤ factor * cellRoot := by
    calc
      ‖qExact‖ ≤ cellRoot := hexactNorm
      _ = 1 * cellRoot := by ring
      _ ≤ factor * cellRoot := mul_le_mul_of_nonneg_right hfactorGe hcellRootNonneg
  have hsampleNorm' : ‖qSample‖ ≤ factor * cellRoot := hsampleNorm.trans hrootMoment
  calc
    ‖qSample - qExact‖ ≤ ‖qSample‖ + ‖qExact‖ := norm_sub_le _ _
    _ ≤ factor * cellRoot + factor * cellRoot := add_le_add hsampleNorm' hexactNorm'
    _ = 2 * factor * cellRoot := by ring

/-- Quantitative finer-rectangle quadrature for the budgeted Faure net. The
sample multiplicity is controlled by projecting to a balanced partition whose
total level is within `d` of the requested exactness. -/
theorem faureBinarySampleHead_finer_quadrature_error_bound
    {d a m n q : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (ell : Fin d → ℕ) (hq : q = ∑ i, ell i) (hnq : n < q)
    (hbudget : n + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, ell i ≤ m * a)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ((i : Fin d) → Fin (ell i) → Bool) → E)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖(1 / (Fintype.card (Polynomial.degreeLT (FaureField a) m) : ℝ)) •
        (∑ p : Polynomial.degreeLT (FaureField a) m,
          g (faureBinarySampleHead ha hd ell hbits p)) -
      (1 / (Fintype.card ((i : Fin d) → Fin (ell i) → Bool) : ℝ)) •
        ∑ head, g head‖ ≤
      2 * ((2 : ℝ) ^ (q - n + d)) ^ (1 / σ) *
        ((∑ head, ‖g head‖ ^ σ) /
          (Fintype.card ((i : Fin d) → Fin (ell i) → Bool) : ℝ)) ^ (1 / σ) := by
  classical
  let coarse := faureCoarseLevels ell n q hq
  let sampleCell := faureBinarySampleHead ha hd ell hbits
  let fiberBound : ℕ := 2 ^ (a * m - ∑ i, coarse i)
  have hqpos : 0 < q := by omega
  have hlevels := faureCoarseLevels_sum_bounds ell n q hq (by omega) hqpos
  have hfiber (head : (i : Fin d) → Fin (ell i) → Bool) :
      Fintype.card {p : Polynomial.degreeLT (FaureField a) m // sampleCell p = head} ≤
        fiberBound := by
    dsimp [fiberBound, sampleCell, coarse]
    exact faureBinarySampleHead_fiber_card_le_finer ha hd ell hq hnq hbudget hbits head
  have hI : (Fintype.card (Polynomial.degreeLT (FaureField a) m) : ℝ) =
      (2 : ℝ) ^ (a * m) := by
    exact_mod_cast faurePolynomialPointCount ha
  have hC :
      (Fintype.card ((i : Fin d) → Fin (ell i) → Bool) : ℝ) = (2 : ℝ) ^ q := by
    exact_mod_cast (by
      simp [Fintype.card_pi, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Finset.prod_pow_eq_pow_sum, hq])
  have hcoarseLe : (∑ i, coarse i) ≤ a * m := by
    calc
      _ ≤ n := hlevels.2
      _ ≤ n + d * (a - 1) := Nat.le_add_right _ _
      _ ≤ a * m := hbudget
  have hfactor :
      ((fiberBound : ℝ) * (2 : ℝ) ^ q) / (2 : ℝ) ^ (a * m) ≤
        (2 : ℝ) ^ (q - ∑ i, coarse i) := by
    have hpow :
        ((2 : ℝ) ^ (a * m - ∑ i, coarse i) * (2 : ℝ) ^ q) /
            (2 : ℝ) ^ (a * m) = (2 : ℝ) ^ (q - ∑ i, coarse i) := by
      have hqcoarse : (∑ i, coarse i) ≤ q :=
        hlevels.2.trans (Nat.le_of_lt hnq)
      have hsub₁ := Nat.sub_add_cancel hcoarseLe
      have hsub₂ := Nat.sub_add_cancel hqcoarse
      have hexp : (a * m - ∑ i, coarse i) + q =
          a * m + (q - ∑ i, coarse i) := by omega
      rw [← pow_add, hexp, pow_add]
      field_simp
    have hcast : (fiberBound : ℝ) =
        (2 : ℝ) ^ (a * m - ∑ i, coarse i) := by
      simp [fiberBound]
    rw [hcast]
    exact hpow.le
  have herror := finite_quadrature_error_bound_normed_fiber
    sampleCell fiberBound hfiber (a * m) q (q - ∑ i, coarse i) hI hC hfactor g hσ
  have hexponent : q - ∑ i, coarse i ≤ q - n + d := by
    have hlow := hlevels.1
    dsimp [coarse] at hlow ⊢
    omega
  have hpowle : (2 : ℝ) ^ (q - ∑ i, coarse i) ≤ (2 : ℝ) ^ (q - n + d) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hexponent
  have hrpow := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ (q - ∑ i, coarse i))
    hpowle (by positivity : 0 ≤ 1 / σ)
  calc
    _ ≤ 2 * ((2 : ℝ) ^ (q - ∑ i, coarse i)) ^ (1 / σ) *
        ((∑ head, ‖g head‖ ^ σ) /
          (Fintype.card ((i : Fin d) → Fin (ell i) → Bool) : ℝ)) ^ (1 / σ) := by
      simpa [sampleCell] using herror
    _ ≤ 2 * ((2 : ℝ) ^ (q - n + d)) ^ (1 / σ) *
        ((∑ head, ‖g head‖ ^ σ) /
          (Fintype.card ((i : Fin d) → Fin (ell i) → Bool) : ℝ)) ^ (1 / σ) := by
      gcongr

/-- A placed Faure point occupies exactly the child cell named by its binary
prefix. -/
theorem placedFaureCell_eq_binaryHead_iff {d a m : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (level : Fin d → ℕ)
    (parent : (i : Fin d) → Fin (2 ^ level i)) (ell : Fin d → ℕ)
    (p : Polynomial.degreeLT (FaureField a) m)
    (head : (i : Fin d) → Fin (ell i) → Bool)
    (hbits : ∀ i, ell i ≤ m * a) :
    placedPolynomialDigitalCellNumbers (faureNodes ha hd) a m
      (faureFieldEncoding ha) p level parent ell =
        placedBinaryCellNumber ell level parent head ↔
      faureBinarySampleHead ha hd ell hbits p = head := by
  rw [placedPolynomialDigitalCellNumbers_eq_iff]
  constructor
  · intro h
    funext i
    exact (polynomialDigitalPoint_mem_binaryCell_iff
      (faureNodes ha hd) a m (faureFieldEncoding ha) p i (hbits i) (head i)).1 (h i)
  · intro h i
    exact (polynomialDigitalPoint_mem_binaryCell_iff
      (faureNodes ha hd) a m (faureFieldEncoding ha) p i (hbits i) (head i)).2
      (congrFun h i)

/-- Absolute torus cell numbers of pivot-rounded placed Faure samples. -/
noncomputable def faurePivotRoundedCellNumbers {d a m N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (n : ℕ) (parent : DyadicIndex (block.shape N))
    (ell : Fin d → ℕ) (p : Polynomial.degreeLT (FaureField a) m) : Fin d → ℕ :=
  fun i => dyadicCellNumber (block.shape N i + ell i)
    (faurePivotRound N block n
      (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
        (faureFieldEncoding ha) p (block.shape N) parent i) i)

/-- The unrounded placed samples have the exact expected multiplicity in each
relative child cell whenever the polynomial symbol budget suffices. -/
theorem faurePlacedCellNumbers_fiber_card_le {d a m : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (level : Fin d → ℕ)
    (parent : (i : Fin d) → Fin (2 ^ level i)) (ell : Fin d → ℕ)
    (hbudget : (∑ i, ell i) + d * (a - 1) ≤ a * m)
    (hbits : ∀ i, ell i ≤ m * a) (target : Fin d → ℕ) :
    Fintype.card {p : Polynomial.degreeLT (FaureField a) m //
      placedPolynomialDigitalCellNumbers (faureNodes ha hd) a m
        (faureFieldEncoding ha) p level parent ell = target} ≤
      2 ^ (a * m - ∑ i, ell i) := by
  classical
  let cellNumbers (p : Polynomial.degreeLT (FaureField a) m) :=
    placedPolynomialDigitalCellNumbers (faureNodes ha hd) a m
      (faureFieldEncoding ha) p level parent ell
  by_cases hexists : Nonempty {p : Polynomial.degreeLT (FaureField a) m //
      cellNumbers p = target}
  · let p₀ := Classical.choice hexists
    let head : (i : Fin d) → Fin (ell i) → Bool := fun i =>
      Fin.take (ell i) (hbits i)
        (polynomialDigitalBits (faureNodes ha hd) a m (faureFieldEncoding ha) p₀.1 i)
    have hpref : faureBinarySampleHead ha hd ell hbits p₀.1 = head := rfl
    have hcell : cellNumbers p₀.1 = placedBinaryCellNumber ell level parent head :=
      (placedFaureCell_eq_binaryHead_iff ha hd level parent ell p₀.1 head hbits).2 hpref
    have hiff (p : Polynomial.degreeLT (FaureField a) m) :
        cellNumbers p = target ↔
          faureBinarySampleHead ha hd ell hbits p = head := by
      constructor
      · intro hp
        have hp' : cellNumbers p = cellNumbers p₀.1 := hp.trans p₀.2.symm
        have hbinary := hp'.trans hcell
        exact (placedFaureCell_eq_binaryHead_iff ha hd level parent ell p head hbits).1 hbinary
      · intro hp
        have hbinary :=
          (placedFaureCell_eq_binaryHead_iff ha hd level parent ell p head hbits).2 hp
        have htarget : placedBinaryCellNumber ell level parent head = target :=
          hcell.symm.trans p₀.2
        exact hbinary.trans htarget
    rw [Fintype.card_congr (subtypeIffEquiv hiff)]
    exact faureBinarySampleHead_fiber_card ha hd ell hbudget hbits head |>.le
  · have hempty : IsEmpty {p : Polynomial.degreeLT (FaureField a) m //
        cellNumbers p = target} := ⟨fun p => hexists ⟨p.1, p.2⟩⟩
    letI := hempty
    simp

/-- Pivot rounding preserves the multiplicity bound on every finer cell: a
fine-cell fiber injects into the coarser projected cell, whose rounded and
unrounded counts agree by preservation of the coarse labels. -/
theorem faurePivotRoundedCellNumbers_fiber_card_le_finer {d a m N q n : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N)) (ell : Fin d → ℕ)
    (hq : q = ∑ i, ell i) (hnq : n < q)
    (hbudget : n + d * (a - 1) ≤ a * m) (target : Fin d → ℕ) :
    Fintype.card {p : Polynomial.degreeLT (FaureField a) m //
      faurePivotRoundedCellNumbers ha hd block n parent ell p = target} ≤
      2 ^ (a * m - ∑ i, faureCoarseLevels ell n q hq i) := by
  classical
  let coarse := faureCoarseLevels ell n q hq
  let projectedTarget : Fin d → ℕ := fun i => target i / 2 ^ (ell i - coarse i)
  let coarseRounded (p : Polynomial.degreeLT (FaureField a) m) :=
    faurePivotRoundedCellNumbers ha hd block n parent coarse p
  let coarseUnrounded (p : Polynomial.degreeLT (FaureField a) m) :=
    placedPolynomialDigitalCellNumbers (faureNodes ha hd) a m
      (faureFieldEncoding ha) p (block.shape N) parent coarse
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
  have htotal : (∑ i, coarse i) ≤ n := hlevels.2
  have hcoarseBudget : (∑ i, coarse i) + d * (a - 1) ≤ a * m := by omega
  have hcoarseBits : ∀ i, coarse i ≤ m * a := by
    intro i
    calc
      coarse i ≤ ∑ j, coarse j :=
        Finset.single_le_sum (f := fun j => coarse j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      _ ≤ n := htotal
      _ ≤ a * m := by omega
      _ = m * a := Nat.mul_comm _ _
  let fineRounded (p : Polynomial.degreeLT (FaureField a) m) :=
    faurePivotRoundedCellNumbers ha hd block n parent ell p
  let inj : {p : Polynomial.degreeLT (FaureField a) m // fineRounded p = target} →
      {p : Polynomial.degreeLT (FaureField a) m // coarseRounded p = projectedTarget} :=
    fun p => ⟨p.1, by
      funext i
      have hfine := congrFun p.2 i
      have hlevel : block.shape N i + coarse i ≤ block.shape N i + ell i :=
        Nat.add_le_add_left (hcoarse i) _
      have hcoarsen := dyadicCellNumber_coarsen hlevel
        (faurePivotRound N block n
          (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
            (faureFieldEncoding ha) p.1 (block.shape N) parent i) i)
      have hdiff : (block.shape N i + ell i) - (block.shape N i + coarse i) =
          ell i - coarse i := by omega
      rw [hdiff] at hcoarsen
      change dyadicCellNumber (block.shape N i + ell i)
          (faurePivotRound N block n
            (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
              (faureFieldEncoding ha) p.1 (block.shape N) parent i) i) = target i at hfine
      change dyadicCellNumber (block.shape N i + coarse i)
          (faurePivotRound N block n
            (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
              (faureFieldEncoding ha) p.1 (block.shape N) parent i) i) = projectedTarget i
      rw [hcoarsen, hfine]
    ⟩
  have hinj : Function.Injective inj := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z => z.1) h
  have hmap : (∑ i, coarse i) ≤ n := htotal
  have hround := faurePivotRound_fiber_card_eq block N a m n
    (faureNodes ha hd) (faureFieldEncoding ha) parent coarse hmap projectedTarget
  have hunrounded := faurePlacedCellNumbers_fiber_card_le ha hd
    (block.shape N) parent coarse hcoarseBudget hcoarseBits projectedTarget
  have hcoarseCard : Fintype.card {p : Polynomial.degreeLT (FaureField a) m //
      coarseRounded p = projectedTarget} ≤
      2 ^ (a * m - ∑ i, coarse i) := by
    change Fintype.card {p : Polynomial.degreeLT (FaureField a) m //
      (fun i => dyadicCellNumber (block.shape N i + coarse i)
        (faurePivotRound N block n
          (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
            (faureFieldEncoding ha) p (block.shape N) parent i) i)) = projectedTarget} ≤ _
    rw [hround]
    change Fintype.card {p : Polynomial.degreeLT (FaureField a) m //
      coarseUnrounded p = projectedTarget} ≤ _
    exact hunrounded
  exact (Fintype.card_le_of_injective inj hinj).trans hcoarseCard


/-- Local child-cell indices inside an arbitrary dyadic parent. -/
abbrev LocalDyadicChildren {d : ℕ} (ell : Fin d → ℕ) :=
  (i : Fin d) → Fin (2 ^ ell i)

private def faureBinaryWordCodeFin (k : ℕ) (word : Fin k → Bool) : Fin (2 ^ k) :=
  ⟨binaryWordCode (List.ofFn word), by simpa using binaryWordCode_lt (List.ofFn word)⟩

private theorem faureBinaryWordCodeFin_bijective (k : ℕ) :
    Function.Bijective (faureBinaryWordCodeFin k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro u v huv
    apply List.ofFn_injective
    exact binaryWordCode_injective (by simp) (congrArg Fin.val huv)
  · simp [faureBinaryWordCodeFin, Fintype.card_fun]

private noncomputable def faureBinaryWordCodeEquiv (k : ℕ) :
    (Fin k → Bool) ≃ Fin (2 ^ k) :=
  Equiv.ofBijective (faureBinaryWordCodeFin k) (faureBinaryWordCodeFin_bijective k)

noncomputable def faureHeadCellEquiv {d : ℕ} (ell : Fin d → ℕ) :
    ((i : Fin d) → Fin (ell i) → Bool) ≃ LocalDyadicChildren ell :=
  Equiv.piCongrRight fun i => faureBinaryWordCodeEquiv (ell i)

/-- The absolute dyadic table index corresponding to a local child tuple. -/
def dyadicParentLocalIndex {d : ℕ} (level ell : Fin d → ℕ)
    (parent : DyadicIndex level) (child : LocalDyadicChildren ell) :
    DyadicIndex (fun i => level i + ell i) := fun i =>
  ⟨(parent i).val * 2 ^ ell i + (child i).val, by
    have hp : (parent i).val < 2 ^ level i := (parent i).isLt
    have hc : (child i).val < 2 ^ ell i := (child i).isLt
    have hbound : (parent i).val * 2 ^ ell i + (child i).val <
        2 ^ level i * 2 ^ ell i := by
      calc
        _ < (parent i).val * 2 ^ ell i + 2 ^ ell i := Nat.add_lt_add_left hc _
        _ = ((parent i).val + 1) * 2 ^ ell i := by ring
        _ ≤ 2 ^ level i * 2 ^ ell i := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hp)
    simpa [Nat.pow_add] using hbound⟩

/-- The local child containing a torus point, represented inside a specified
parent cell. -/
noncomputable def dyadicParentLocalCellIndex {d : ℕ} (level ell : Fin d → ℕ)
    (parent : DyadicIndex level) (x : UnitAddTorus (Fin d)) :
    LocalDyadicChildren ell := fun i =>
  ⟨dyadicCellNumber (level i + ell i) (x i) % 2 ^ ell i,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

private noncomputable def dyadicParentCellFilter {d : ℕ} (level ell : Fin d → ℕ)
    (parent : DyadicIndex level) : Finset (DyadicIndex (fun i => level i + ell i)) :=
  Finset.univ.filter fun k => ∀ i,
    dyadicCellIndex (level i) (tensorDyadicNode (fun i => level i + ell i) k i) =
      dyadicCellIndex (level i) (tensorDyadicNode level parent i)

private theorem dyadicParentCellFilter_eq_image {d : ℕ} (level ell : Fin d → ℕ)
    (parent : DyadicIndex level) :
    Finset.univ.image (dyadicParentLocalIndex level ell parent) =
      dyadicParentCellFilter level ell parent := by
  classical
  ext k
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨child, -, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro i
    apply Fin.ext
    change dyadicCellNumber (level i)
        (dyadicNode (level i + ell i) (dyadicParentLocalIndex level ell parent child i)) =
      dyadicCellNumber (level i) (dyadicNode (level i) (parent i))
    rw [dyadicCellNumber_node_coarsen (by omega), dyadicCellNumber_node_coarsen le_rfl]
    simp only [Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, Nat.div_one]
    change ((parent i).val * 2 ^ ell i + (child i).val) / 2 ^ ell i = (parent i).val
    rw [Nat.mul_comm, Nat.add_comm]
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
    simp [Nat.div_eq_of_lt (child i).isLt]
  · intro hk
    have hdiv (i : Fin d) : (k i).val / 2 ^ ell i = (parent i).val := by
      have h := congrArg Fin.val ((Finset.mem_filter.mp hk).2 i)
      change dyadicCellNumber (level i)
          (dyadicNode (level i + ell i) (k i)) =
        dyadicCellNumber (level i) (dyadicNode (level i) (parent i)) at h
      rw [dyadicCellNumber_node_coarsen (by omega), dyadicCellNumber_node_coarsen le_rfl] at h
      simpa using h
    let child : LocalDyadicChildren ell := fun i =>
      ⟨(k i).val % 2 ^ ell i, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    apply Finset.mem_image.mpr
    refine ⟨child, Finset.mem_univ _, ?_⟩
    funext i
    apply Fin.ext
    change (parent i).val * 2 ^ ell i + (k i).val % 2 ^ ell i = (k i).val
    rw [← hdiv i]
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div (k i).val (2 ^ ell i)

/-- Averaging a fine table over a parent is the normalized sum over all its
local descendants, in any finite dimension. -/
theorem averageDyadicTable_eq_dyadicParentLocalMean {d : ℕ} (level ell : Fin d → ℕ)
    (parent : DyadicIndex level)
    (table : DyadicTable (fun i => level i + ell i)) :
    averageDyadicTable level table (tensorDyadicNode level parent) =
      ((2 : ℂ) ^ (∑ i, ell i))⁻¹ *
        ∑ child : LocalDyadicChildren ell, table (dyadicParentLocalIndex level ell parent child) := by
  classical
  unfold averageDyadicTable
  change ((dyadicParentCellFilter level ell parent).card : ℂ)⁻¹ *
      ∑ k ∈ dyadicParentCellFilter level ell parent, table k = _
  rw [← dyadicParentCellFilter_eq_image]
  have hinj : Function.Injective (dyadicParentLocalIndex level ell parent) := by
    intro x y h
    funext i
    apply Fin.ext
    have hi := congrArg (fun k : DyadicIndex (fun i => level i + ell i) => (k i).val) h
    change (parent i).val * 2 ^ ell i + (x i).val =
      (parent i).val * 2 ^ ell i + (y i).val at hi
    exact Nat.add_left_cancel hi
  rw [Finset.card_image_of_injective _ hinj, Finset.sum_image hinj.injOn]
  have hcard : Fintype.card (LocalDyadicChildren ell) = 2 ^ (∑ i, ell i) := by
    simp [LocalDyadicChildren, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum]
  rw [Finset.card_univ, hcard]
  norm_num [Nat.cast_pow, Nat.cast_ofNat]

/-- When the full additional resolution fits the pivot budget, rounded Faure
points retain their exact local descendant label. -/
theorem faurePivotRoundedLocalCell_eq_headCode {d a m N n : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N)) (ell : Fin d → ℕ)
    (hlevel : (∑ i, ell i) ≤ n)
    (hbits : ∀ i, ell i ≤ m * a)
    (p : Polynomial.degreeLT (FaureField a) m) :
    dyadicParentLocalCellIndex (block.shape N) ell parent
      (fun i => faurePivotRound N block n
        (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
          (faureFieldEncoding ha) p (block.shape N) parent i) i) =
      faureHeadCellEquiv ell (faureBinarySampleHead ha hd ell hbits p) := by
  classical
  let head := faureBinarySampleHead ha hd ell hbits p
  have hround := faurePivotRound_cellNumbers_eq (N := N) block n
    (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
      (faureFieldEncoding ha) p (block.shape N) parent i) ell hlevel
  have hbinary := (placedFaureCell_eq_binaryHead_iff ha hd (block.shape N) parent ell
    p head hbits).2 rfl
  funext i
  apply Fin.ext
  change dyadicCellNumber (block.shape N i + ell i)
      (faurePivotRound N block n
        (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
          (faureFieldEncoding ha) p (block.shape N) parent i) i) % 2 ^ ell i =
    (faureHeadCellEquiv ell (faureBinarySampleHead ha hd ell hbits p) i).val
  rw [hround i]
  have hbinaryi := congrFun hbinary i
  change dyadicCellNumber (block.shape N i + ell i)
      (placedPolynomialDigitalPoint (faureNodes ha hd) a m
        (faureFieldEncoding ha) p (block.shape N) parent i) =
    (parent i).val * 2 ^ ell i + binaryWordCode
      (List.ofFn (faureBinarySampleHead ha hd ell hbits p i)) at hbinaryi
  rw [hbinaryi]
  change ((parent i).val * 2 ^ ell i +
      binaryWordCode (List.ofFn (faureBinarySampleHead ha hd ell hbits p i))) % 2 ^ ell i =
    binaryWordCode (List.ofFn (faureBinarySampleHead ha hd ell hbits p i))
  have hlt : binaryWordCode (List.ofFn (faureBinarySampleHead ha hd ell hbits p i)) <
      2 ^ ell i := by
    simpa using binaryWordCode_lt (List.ofFn (faureBinarySampleHead ha hd ell hbits p i))
  simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add]
  simpa [Nat.mod_eq_of_lt hlt]

/-- Exact rounded Faure quadrature on a local child table at resolutions no
finer in total than the pivot rounding budget. -/
theorem faurePivotRoundedLocalStep_coarse_average_exact
    {d a m N q n : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (block : WhitneyBlock d) (parent : DyadicIndex (block.shape N))
    (ell : Fin d → ℕ) (hq : q = ∑ i, ell i) (hqn : q ≤ n)
    (hbudget : q + d * (a - 1) ≤ a * m)
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : LocalDyadicChildren ell → E) :
    (1 / (Fintype.card (Polynomial.degreeLT (FaureField a) m) : ℝ)) •
        ∑ p : Polynomial.degreeLT (FaureField a) m,
          g (dyadicParentLocalCellIndex (block.shape N) ell parent
            (fun i => faurePivotRound N block n
              (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
                (faureFieldEncoding ha) p (block.shape N) parent i) i)) =
      (1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) • ∑ child, g child := by
  classical
  have hqbudget : q ≤ a * m := by omega
  have hbits : ∀ i, ell i ≤ m * a := by
    intro i
    calc
      ell i ≤ ∑ j, ell j := Finset.single_le_sum (f := fun j => ell j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = q := hq.symm
      _ ≤ a * m := hqbudget
      _ = m * a := Nat.mul_comm _ _
  have hbudget' : (∑ i, ell i) + d * (a - 1) ≤ a * m := by simpa [hq] using hbudget
  let headMap := fun p : Polynomial.degreeLT (FaureField a) m =>
    faureBinarySampleHead ha hd ell hbits p
  let e := faureHeadCellEquiv ell
  have hexact := faureBinarySampleHead_average_exact ha hd ell hbudget' hbits
    (fun head => g (e head))
  have hlabels (p : Polynomial.degreeLT (FaureField a) m) :
      dyadicParentLocalCellIndex (block.shape N) ell parent
        (fun i => faurePivotRound N block n
          (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
            (faureFieldEncoding ha) p (block.shape N) parent i) i) =
        e (headMap p) := by
    exact faurePivotRoundedLocalCell_eq_headCode ha hd block parent ell
      (hq.symm ▸ hqn) hbits p
  have hsum : (∑ p : Polynomial.degreeLT (FaureField a) m,
      g (dyadicParentLocalCellIndex (block.shape N) ell parent
        (fun i => faurePivotRound N block n
          (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
            (faureFieldEncoding ha) p (block.shape N) parent i) i))) =
      ∑ p : Polynomial.degreeLT (FaureField a) m, g (e (headMap p)) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hlabels p]
  have hcard : Fintype.card ((i : Fin d) → Fin (ell i) → Bool) =
      Fintype.card (LocalDyadicChildren ell) := Fintype.card_congr e
  rw [← hsum, e.sum_comp g, hcard] at hexact
  exact hexact

/-- The normalized power mean of the local descendants is the dyadic cell
power mean of the associated fine step table. -/
theorem dyadicParentLocalPowerMean_eq_dyadicCellPowerMean {d : ℕ}
    (level ell : Fin d → ℕ) (parent : DyadicIndex level)
    (table : DyadicTable (fun i => level i + ell i)) {σ : ℝ} (hσ : 0 ≤ σ) :
    ((∑ child : LocalDyadicChildren ell,
        Real.rpow ‖table (dyadicParentLocalIndex level ell parent child)‖ σ) /
        (2 : ℝ) ^ (∑ i, ell i)) ^ σ⁻¹ =
      dyadicCellPowerMean level (dyadicTableFunction table) σ (tensorDyadicNode level parent) := by
  rw [dyadicCellPowerMean_dyadicTableFunction level (by intro i; simp)
    table hσ (tensorDyadicNode level parent)]
  have hmean := averageDyadicTable_eq_dyadicParentLocalMean level ell parent
    (fun k => Complex.ofReal (Real.rpow ‖table k‖ σ))
  have hreal : (averageDyadicTable level
      (fun k => Complex.ofReal (Real.rpow ‖table k‖ σ)) (tensorDyadicNode level parent)).re =
      (∑ child : LocalDyadicChildren ell,
        Real.rpow ‖table (dyadicParentLocalIndex level ell parent child)‖ σ) /
        (2 : ℝ) ^ (∑ i, ell i) := by
    rw [hmean]
    have hpow : (2 : ℂ) ^ (∑ i, ell i) = Complex.ofReal ((2 : ℝ) ^ (∑ i, ell i)) := by
      norm_cast
    rw [hpow]
    have hsum : (∑ child : LocalDyadicChildren ell,
        Complex.ofReal (Real.rpow ‖table (dyadicParentLocalIndex level ell parent child)‖ σ)) =
        Complex.ofReal (∑ child : LocalDyadicChildren ell,
          Real.rpow ‖table (dyadicParentLocalIndex level ell parent child)‖ σ) := by
      norm_cast
    rw [hsum]
    norm_cast
    field_simp
  rw [← hreal]

theorem dyadicParentLocalCellIndex_eq_iff {d : ℕ} (level ell : Fin d → ℕ)
    (parent : DyadicIndex level) (x : UnitAddTorus (Fin d))
    (hparent : ∀ i, dyadicCellNumber (level i) (x i) = (parent i).val)
    (child : LocalDyadicChildren ell) :
    dyadicParentLocalCellIndex level ell parent x = child ↔
      (fun i => dyadicCellNumber (level i + ell i) (x i)) =
        (fun i => (dyadicParentLocalIndex level ell parent child i).val) := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    have hdiv := dyadicCellNumber_coarsen
      (l := level i) (j := level i + ell i) (by omega) (x i)
    rw [hparent i] at hdiv
    have hmod : dyadicCellNumber (level i + ell i) (x i) % 2 ^ ell i =
        (child i).val := by simpa [dyadicParentLocalCellIndex] using congrArg Fin.val hi
    have hdecomp := Nat.mod_add_div
      (dyadicCellNumber (level i + ell i) (x i)) (2 ^ ell i)
    have hquot : dyadicCellNumber (level i + ell i) (x i) / 2 ^ ell i =
        (parent i).val := by
      simpa [Nat.add_sub_cancel_left, Nat.pow_add] using hdiv.symm
    calc
      dyadicCellNumber (level i + ell i) (x i) =
          dyadicCellNumber (level i + ell i) (x i) % 2 ^ ell i +
            2 ^ ell i * (dyadicCellNumber (level i + ell i) (x i) / 2 ^ ell i) :=
        (Nat.mod_add_div _ _).symm
      _ = (child i).val + 2 ^ ell i * (parent i).val := by rw [hmod, hquot]
      _ = _ := by
        simp [dyadicParentLocalIndex]
        ring
  · intro h
    funext i
    have hi := congrFun h i
    apply Fin.ext
    have hdiv := dyadicCellNumber_coarsen
      (l := level i) (j := level i + ell i) (by omega) (x i)
    rw [hparent i] at hdiv
    have hquot : dyadicCellNumber (level i + ell i) (x i) / 2 ^ ell i =
        (parent i).val := by
      simpa [Nat.add_sub_cancel_left, Nat.pow_add] using hdiv.symm
    have hmod : dyadicCellNumber (level i + ell i) (x i) % 2 ^ ell i =
        (child i).val := by
      rw [hi]
      simp [dyadicParentLocalIndex, Nat.add_mod, Nat.mul_mod_right,
        Nat.mod_eq_of_lt (child i).isLt]
    exact hmod

/-- The pivot-rounded Faure points remain in the requested dyadic parent. -/
theorem faurePivotRounded_parentCell {d a m N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N)) (n : ℕ)
    (p : Polynomial.degreeLT (FaureField a) m) :
    ∀ i, dyadicCellNumber (block.shape N i)
      (faurePivotRound N block n
        (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
          (faureFieldEncoding ha) p (block.shape N) parent i) i) = (parent i).val := by
  intro i
  have hbase := polynomialDigitalPoint_mem_unitInterval
    (faureNodes ha hd) a m (faureFieldEncoding ha) p i
  have ht0 : 0 ≤ (polynomialDigitalPoint (faureNodes ha hd) a m
      (faureFieldEncoding ha) p i : ℝ) := by exact_mod_cast hbase.1
  have ht1 : (polynomialDigitalPoint (faureNodes ha hd) a m
      (faureFieldEncoding ha) p i : ℝ) < 1 := by exact_mod_cast hbase.2
  have hraw := dyadicAffinePoint_cellNumber (block.shape N i) 0 (parent i) ht0 ht1
  have hfloor : ⌊(polynomialDigitalPoint (faureNodes ha hd) a m
      (faureFieldEncoding ha) p i : ℝ)⌋₊ = 0 := by
    apply (Nat.floor_eq_iff ht0).2
    constructor <;> norm_num at * <;> linarith
  have hraw' : dyadicCellNumber (block.shape N i)
      (placedPolynomialDigitalPoint (faureNodes ha hd) a m
        (faureFieldEncoding ha) p (block.shape N) parent i) = (parent i).val := by
    simpa [placedPolynomialDigitalPoint, hfloor] using hraw
  have hround := faurePivotRound_cellNumbers_eq (N := N) block n
    (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
      (faureFieldEncoding ha) p (block.shape N) parent i)
    (fun _ => 0) (by simp) i
  simpa using hround.trans hraw'

/-- Fine local-child fibers of the pivot-rounded net obey the same bound as
absolute torus cell fibers. -/
theorem faurePivotRoundedLocalCell_fiber_card_le_finer {d a m N q n : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N)) (ell : Fin d → ℕ)
    (hq : q = ∑ i, ell i) (hnq : n < q)
    (hbudget : n + d * (a - 1) ≤ a * m) (child : LocalDyadicChildren ell) :
    Fintype.card {p : Polynomial.degreeLT (FaureField a) m //
      dyadicParentLocalCellIndex (block.shape N) ell parent
        (fun i => faurePivotRound N block n
          (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
            (faureFieldEncoding ha) p (block.shape N) parent i) i) = child} ≤
      2 ^ (a * m - ∑ i, faureCoarseLevels ell n q hq i) := by
  classical
  let roundedPoint (p : Polynomial.degreeLT (FaureField a) m) :=
    fun i => faurePivotRound N block n
      (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
        (faureFieldEncoding ha) p (block.shape N) parent i) i
  let localCell (p : Polynomial.degreeLT (FaureField a) m) :=
    dyadicParentLocalCellIndex (block.shape N) ell parent (roundedPoint p)
  let absoluteCell (p : Polynomial.degreeLT (FaureField a) m) :=
    faurePivotRoundedCellNumbers ha hd block n parent ell p
  have hiff (p : Polynomial.degreeLT (FaureField a) m) :
      localCell p = child ↔
        absoluteCell p = (fun i => (dyadicParentLocalIndex
          (block.shape N) ell parent child i).val) := by
    have hp := faurePivotRounded_parentCell ha hd block parent n p
    change dyadicParentLocalCellIndex (block.shape N) ell parent (roundedPoint p) = child ↔
      (fun i => dyadicCellNumber (block.shape N i + ell i) (roundedPoint p i)) =
        (fun i => (dyadicParentLocalIndex (block.shape N) ell parent child i).val)
    exact dyadicParentLocalCellIndex_eq_iff (block.shape N) ell parent
      (roundedPoint p) hp child
  rw [Fintype.card_congr (subtypeIffEquiv hiff)]
  exact faurePivotRoundedCellNumbers_fiber_card_le_finer ha hd block parent ell
    hq hnq hbudget (fun i => (dyadicParentLocalIndex
      (block.shape N) ell parent child i).val)

/-- Actual higher-dimensional quadrature for step values on the local cells
of a parent. The sample points include the manuscript's pivot rounding. -/
theorem faurePivotRoundedLocalStep_finer_quadrature_error_bound
    {d a m N q n : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (block : WhitneyBlock d) (parent : DyadicIndex (block.shape N))
    (ell : Fin d → ℕ) (hq : q = ∑ i, ell i) (hnq : n < q)
    (hbudget : n + d * (a - 1) ≤ a * m)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (g : LocalDyadicChildren ell → E) {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖(1 / (Fintype.card (Polynomial.degreeLT (FaureField a) m) : ℝ)) •
        ∑ p : Polynomial.degreeLT (FaureField a) m,
          g (dyadicParentLocalCellIndex (block.shape N) ell parent
            (fun i => faurePivotRound N block n
              (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
                (faureFieldEncoding ha) p (block.shape N) parent i) i)) -
      (1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) • ∑ child, g child‖ ≤
      2 * ((2 : ℝ) ^ (q - n + d)) ^ (1 / σ) *
        ((∑ child, ‖g child‖ ^ σ) /
          (Fintype.card (LocalDyadicChildren ell) : ℝ)) ^ (1 / σ) := by
  classical
  let sampleCell (p : Polynomial.degreeLT (FaureField a) m) :=
    dyadicParentLocalCellIndex (block.shape N) ell parent
      (fun i => faurePivotRound N block n
        (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
          (faureFieldEncoding ha) p (block.shape N) parent i) i)
  let coarse := faureCoarseLevels ell n q hq
  let fiberBound : ℕ := 2 ^ (a * m - ∑ i, coarse i)
  have hfiber (child : LocalDyadicChildren ell) :
      Fintype.card {p : Polynomial.degreeLT (FaureField a) m // sampleCell p = child} ≤
        fiberBound := by
    dsimp [fiberBound, sampleCell, coarse]
    exact faurePivotRoundedLocalCell_fiber_card_le_finer ha hd block parent ell
      hq hnq hbudget child
  have hI : (Fintype.card (Polynomial.degreeLT (FaureField a) m) : ℝ) =
      (2 : ℝ) ^ (a * m) := by exact_mod_cast faurePolynomialPointCount ha
  have hC : (Fintype.card (LocalDyadicChildren ell) : ℝ) = (2 : ℝ) ^ q := by
    exact_mod_cast (by
      simp [LocalDyadicChildren, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, hq])
  have hqpos : 0 < q := by omega
  have hlevels := faureCoarseLevels_sum_bounds ell n q hq (by omega) hqpos
  have hcoarseLe : (∑ i, coarse i) ≤ a * m := by
    calc
      _ ≤ n := hlevels.2
      _ ≤ n + d * (a - 1) := Nat.le_add_right _ _
      _ ≤ a * m := hbudget
  have hfactor :
      ((fiberBound : ℝ) * (2 : ℝ) ^ q) / (2 : ℝ) ^ (a * m) ≤
        (2 : ℝ) ^ (q - ∑ i, coarse i) := by
    have hpow : ((2 : ℝ) ^ (a * m - ∑ i, coarse i) * (2 : ℝ) ^ q) /
        (2 : ℝ) ^ (a * m) = (2 : ℝ) ^ (q - ∑ i, coarse i) := by
      have hqcoarse : (∑ i, coarse i) ≤ q := hlevels.2.trans (Nat.le_of_lt hnq)
      have hsub₁ := Nat.sub_add_cancel hcoarseLe
      have hsub₂ := Nat.sub_add_cancel hqcoarse
      have hexp : (a * m - ∑ i, coarse i) + q =
          a * m + (q - ∑ i, coarse i) := by omega
      rw [← pow_add, hexp, pow_add]
      field_simp
    have hcast : (fiberBound : ℝ) =
        (2 : ℝ) ^ (a * m - ∑ i, coarse i) := by simp [fiberBound]
    rw [hcast]
    exact hpow.le
  have herror := finite_quadrature_error_bound_normed_fiber sampleCell fiberBound
    hfiber (a * m) q (q - ∑ i, coarse i) hI hC hfactor g hσ
  have hexponent : q - ∑ i, coarse i ≤ q - n + d := by
    have hlow := hlevels.1
    dsimp [coarse] at hlow ⊢
    omega
  have hpowle : (2 : ℝ) ^ (q - ∑ i, coarse i) ≤ (2 : ℝ) ^ (q - n + d) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hexponent
  have hrpow := Real.rpow_le_rpow
    (by positivity : 0 ≤ (2 : ℝ) ^ (q - ∑ i, coarse i)) hpowle
    (by positivity : 0 ≤ 1 / σ)
  calc
    _ ≤ 2 * ((2 : ℝ) ^ (q - ∑ i, coarse i)) ^ (1 / σ) *
        ((∑ child, ‖g child‖ ^ σ) /
          (Fintype.card (LocalDyadicChildren ell) : ℝ)) ^ (1 / σ) := by
      simpa [sampleCell] using herror
    _ ≤ 2 * ((2 : ℝ) ^ (q - n + d)) ^ (1 / σ) *
        ((∑ child, ‖g child‖ ^ σ) /
          (Fintype.card (LocalDyadicChildren ell) : ℝ)) ^ (1 / σ) := by
      gcongr

/-- Quantitative higher-dimensional Faure quadrature for the actual rounded
array of fine-table values. The comparison term is the exact all-dimensional
mean of the table on the parent cell. -/
theorem faurePivotRoundedDyadicTable_finer_quadrature_error_bound
    {d a m N q n : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (block : WhitneyBlock d) (parent : DyadicIndex (block.shape N))
    (ell : Fin d → ℕ) (hq : q = ∑ i, ell i) (hnq : n < q)
    (hbudget : n + d * (a - 1) ≤ a * m)
    (table : DyadicTable (fun i => block.shape N i + ell i))
    {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖(1 / (Fintype.card (Polynomial.degreeLT (FaureField a) m) : ℝ)) •
        ∑ p : Polynomial.degreeLT (FaureField a) m,
          dyadicTableFunction table (fun i => faurePivotRound N block n
            (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
              (faureFieldEncoding ha) p (block.shape N) parent i) i) -
      averageDyadicTable (block.shape N) table (tensorDyadicNode (block.shape N) parent)‖ ≤
      2 * ((2 : ℝ) ^ (q - n + d)) ^ (1 / σ) *
        dyadicCellPowerMean (block.shape N) (dyadicTableFunction table) σ
          (tensorDyadicNode (block.shape N) parent) := by
  classical
  let level := block.shape N
  let roundedPoint (p : Polynomial.degreeLT (FaureField a) m) :=
    fun i => faurePivotRound N block n
      (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
        (faureFieldEncoding ha) p level parent i) i
  let sampleCell (p : Polynomial.degreeLT (FaureField a) m) :=
    dyadicParentLocalCellIndex level ell parent (roundedPoint p)
  let step (child : LocalDyadicChildren ell) :=
    table (dyadicParentLocalIndex level ell parent child)
  have hsample (p : Polynomial.degreeLT (FaureField a) m) :
      step (sampleCell p) = dyadicTableFunction table (roundedPoint p) := by
    dsimp [step, sampleCell, roundedPoint, dyadicTableFunction]
    congr 1
    funext i
    apply Fin.ext
    have hparent := faurePivotRounded_parentCell ha hd block parent n p
    have hlocal := (dyadicParentLocalCellIndex_eq_iff level ell parent
      (roundedPoint p) hparent (sampleCell p)).mp rfl
    rw [← congrFun hlocal i]
    rfl
  dsimp [roundedPoint, sampleCell] at hsample
  have hC : Fintype.card (LocalDyadicChildren ell) = 2 ^ q := by
    exact_mod_cast (by
      simp [LocalDyadicChildren, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, hq])
  have hcard : (Fintype.card (LocalDyadicChildren ell) : ℝ) = (2 : ℝ) ^ q := by
    exact_mod_cast hC
  have hcoeff : (↑(1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) : ℂ) =
      ((2 : ℂ) ^ q)⁻¹ := by
    rw [hcard]
    rw [one_div]
    norm_cast
    simp
  have hmean :
      (1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) • ∑ child, step child =
        averageDyadicTable level table (tensorDyadicNode level parent) := by
    rw [Complex.real_smul, hcoeff]
    symm
    simpa [step, hq] using
      (averageDyadicTable_eq_dyadicParentLocalMean level ell parent table)
  have hmoment := dyadicParentLocalPowerMean_eq_dyadicCellPowerMean
    level ell parent table (σ := σ) (by linarith)
  have hmoment' :
      ((∑ child : LocalDyadicChildren ell, ‖step child‖ ^ σ) /
        (Fintype.card (LocalDyadicChildren ell) : ℝ)) ^ σ⁻¹ =
        dyadicCellPowerMean level (dyadicTableFunction table) σ
          (tensorDyadicNode level parent) := by
    convert hmoment using 1 <;> simp [step, hC, hq]
  have hmoment'' :
      ((∑ child : LocalDyadicChildren ell, ‖step child‖ ^ σ) /
        (Fintype.card (LocalDyadicChildren ell) : ℝ)) ^ (1 / σ) =
        dyadicCellPowerMean level (dyadicTableFunction table) σ
          (tensorDyadicNode level parent) := by
    rw [show (1 : ℝ) / σ = σ⁻¹ by field_simp]
    exact hmoment'
  have hlocal := faurePivotRoundedLocalStep_finer_quadrature_error_bound
    ha hd block parent ell hq hnq hbudget step hσ
  have harray :
      (∑ p : Polynomial.degreeLT (FaureField a) m, dyadicTableFunction table
          (fun i => faurePivotRound N block n
            (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
              (faureFieldEncoding ha) p level parent i) i)) =
        ∑ p, step (sampleCell p) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact (hsample p).symm
  calc
    _ = ‖(1 / (Fintype.card (Polynomial.degreeLT (FaureField a) m) : ℝ)) •
          ∑ p : Polynomial.degreeLT (FaureField a) m, step (sampleCell p) -
        (1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) • ∑ child, step child‖ := by
      congr 1
      rw [harray]
      rw [← hmean]
    _ ≤ 2 * ((2 : ℝ) ^ (q - n + d)) ^ (1 / σ) *
          ((∑ child, ‖step child‖ ^ σ) /
            (Fintype.card (LocalDyadicChildren ell) : ℝ)) ^ (1 / σ) := hlocal
    _ = _ := by rw [hmoment'']

/-- Exact rounded Faure quadrature on a coarser-or-equal local partition. -/
theorem faurePivotRoundedDyadicTable_coarse_average_exact
    {d a m N q n : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (block : WhitneyBlock d) (parent : DyadicIndex (block.shape N))
    (ell : Fin d → ℕ) (hq : q = ∑ i, ell i) (hqn : q ≤ n)
    (hbudget : q + d * (a - 1) ≤ a * m)
    (table : DyadicTable (fun i => block.shape N i + ell i)) :
    (1 / (Fintype.card (Polynomial.degreeLT (FaureField a) m) : ℝ)) •
        ∑ p : Polynomial.degreeLT (FaureField a) m,
          dyadicTableFunction table (fun i => faurePivotRound N block n
            (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
              (faureFieldEncoding ha) p (block.shape N) parent i) i) =
      averageDyadicTable (block.shape N) table (tensorDyadicNode (block.shape N) parent) := by
  classical
  let level := block.shape N
  let roundedPoint (p : Polynomial.degreeLT (FaureField a) m) :=
    fun i => faurePivotRound N block n
      (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
        (faureFieldEncoding ha) p level parent i) i
  let sampleCell (p : Polynomial.degreeLT (FaureField a) m) :=
    dyadicParentLocalCellIndex level ell parent (roundedPoint p)
  let step (child : LocalDyadicChildren ell) :=
    table (dyadicParentLocalIndex level ell parent child)
  have hsample (p : Polynomial.degreeLT (FaureField a) m) :
      step (sampleCell p) = dyadicTableFunction table (roundedPoint p) := by
    dsimp [step, sampleCell, roundedPoint, dyadicTableFunction]
    congr 1
    funext i
    apply Fin.ext
    have hparent := faurePivotRounded_parentCell ha hd block parent n p
    have hlocal := (dyadicParentLocalCellIndex_eq_iff level ell parent
      (roundedPoint p) hparent (sampleCell p)).mp rfl
    rw [← congrFun hlocal i]
    rfl
  dsimp [roundedPoint, sampleCell] at hsample
  have hlocal := faurePivotRoundedLocalStep_coarse_average_exact
    ha hd block parent ell hq hqn hbudget step
  have harray :
      (∑ p : Polynomial.degreeLT (FaureField a) m, dyadicTableFunction table
          (fun i => faurePivotRound N block n
            (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
              (faureFieldEncoding ha) p level parent i) i)) =
        ∑ p, step (sampleCell p) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact (hsample p).symm
  have hC : Fintype.card (LocalDyadicChildren ell) = 2 ^ q := by
    exact_mod_cast (by
      simp [LocalDyadicChildren, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, hq])
  have hcoeff : (↑(1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) : ℂ) =
      ((2 : ℂ) ^ q)⁻¹ := by
    have hcard : (Fintype.card (LocalDyadicChildren ell) : ℝ) = (2 : ℝ) ^ q := by
      exact_mod_cast hC
    rw [hcard, one_div]
    norm_cast
    simp
  have hmean :
      (1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) • ∑ child, step child =
        averageDyadicTable level table (tensorDyadicNode level parent) := by
    rw [Complex.real_smul, hcoeff]
    symm
    simpa [step, hq] using
      (averageDyadicTable_eq_dyadicParentLocalMean level ell parent table)
  calc
    _ = (1 / (Fintype.card (Polynomial.degreeLT (FaureField a) m) : ℝ)) •
          ∑ p, step (sampleCell p) := by rw [harray]
    _ = (1 / (Fintype.card (LocalDyadicChildren ell) : ℝ)) • ∑ child, step child := hlocal
    _ = _ := hmean

end SparseGridCertificate
