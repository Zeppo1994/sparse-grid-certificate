import SparseGridCertificate.TrigSharpSynthesisAxis
import SparseGridCertificate.PeriodicPeetreDerivative

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)
private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The Fourier multiplier of an ordinary partial derivative. -/
noncomputable def torusCoordinateDerivativeSymbol {d : ℕ} (i : Fin d) (n : Fin d → ℤ) : ℂ :=
  2 * Real.pi * Complex.I * (n i : ℂ)

/-- Applying these Fourier multipliers keeps the original rectangular
frequency set and represents the mixed partial derivative. -/
noncomputable def torusPolynomialPartialDerivatives {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (e : Finset (Fin d)) : X d → ℂ :=
  torusFinitePolynomial S (fun n => (∏ i ∈ e, torusCoordinateDerivativeSymbol i n) * c n)

theorem torusPolynomialPartialDerivatives_empty {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    torusPolynomialPartialDerivatives S c ∅ = torusFinitePolynomial S c := by
  simp only [torusPolynomialPartialDerivatives, Finset.prod_empty, one_mul]

/-- Differentiating the lifted polynomial along a coordinate multiplies
each coefficient by its actual coordinate frequency. -/
theorem hasLineDerivAt_torusPolynomialCoordinate {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (i : Fin d) (y : V d) :
    HasLineDerivAt ℝ (torusFinitePolynomial S c ∘ Torus.quotientProj)
      (torusFinitePolynomial S (fun n => torusCoordinateDerivativeSymbol i n * c n) (Torus.quotientProj y))
      y (WithLp.toLp 2 (Pi.single i (1 : ℝ))) := by
  let v : V d := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hs (m : Fin d → ℤ) : ∑ j, (m j : ℂ) * (v j : ℂ) = m i := by
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro j _ hj
      simp [v, Pi.single_eq_of_ne hj]
    · simp
  have hh := hasLineDerivAt_periodicPolynomial S c y v
  dsimp only at hh
  simp_rw [hs] at hh
  have he : torusFinitePolynomial S (fun m => torusCoordinateDerivativeSymbol i m * c m)
      (Torus.quotientProj y) = ∑ m ∈ S, c m * (2 * Real.pi * Complex.I * (m i : ℂ) *
        UnitAddTorus.mFourier m (Torus.quotientProj y)) := by
    unfold torusFinitePolynomial
    apply Finset.sum_congr rfl
    intro m _
    unfold torusCoordinateDerivativeSymbol
    ring
  rw [he]
  exact hh

/-- Adding an unused direction to the set of partial derivatives is the
actual directional derivative of the existing mixed partial. -/
theorem hasLineDerivAt_torusPolynomialPartialDerivatives_insert {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (e : Finset (Fin d)) (i : Fin d) (hi : i ∉ e) (y : V d) :
    HasLineDerivAt ℝ (torusPolynomialPartialDerivatives S c e ∘ Torus.quotientProj)
      (torusPolynomialPartialDerivatives S c (insert i e) (Torus.quotientProj y))
      y (WithLp.toLp 2 (Pi.single i (1 : ℝ))) := by
  unfold torusPolynomialPartialDerivatives
  simpa only [Finset.prod_insert hi, mul_assoc] using
    hasLineDerivAt_torusPolynomialCoordinate S (fun n => (∏ j ∈ e, torusCoordinateDerivativeSymbol j n) * c n) i y

/-- Frequencies in the scalar section of a finite torus polynomial. -/
def torusPolynomialSectionModes {d : ℕ} (S : Finset (Fin d → ℤ)) (i : Fin d) : Finset (Fin 1 → ℤ) :=
  S.image (fun n => ![n i])

/-- Coefficients in a section through a designated torus coordinate. -/
noncomputable def torusPolynomialSectionCoefficients {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (i : Fin d) (x : X d) (l : Fin 1 → ℤ) : ℂ :=
  ∑ n ∈ S.filter (fun n => ![n i] = l),
    c n * ∏ j ∈ Finset.univ.erase i, AddCircle.fourier (n j) (x j)

/-- Each section is the finite circle polynomial obtained by grouping the
original coefficients by their coordinate frequency. -/
theorem torusFinitePolynomial_update_eq_section {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (i : Fin d) (x : X d) (z : CircleTorus) :
    torusFinitePolynomial S c (Function.update x i (z 0)) =
      torusFinitePolynomial (torusPolynomialSectionModes S i) (torusPolynomialSectionCoefficients S c i x) z := by
  let mode (n : Fin d → ℤ) : Fin 1 → ℤ := ![n i]
  let a (n : Fin d → ℤ) : ℂ := c n * ∏ j ∈ Finset.univ.erase i, AddCircle.fourier (n j) (x j)
  have he (n : Fin d → ℤ) : c n * UnitAddTorus.mFourier n (Function.update x i (z 0)) =
      a n * UnitAddTorus.mFourier (mode n) z := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, a, mode, Fin.prod_univ_one, Matrix.cons_val_zero]
    conv_lhs =>
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
    have hprod :
        (∏ j ∈ Finset.univ.erase i, AddCircle.fourier (n j) (Function.update x i (z 0) j)) =
        ∏ j ∈ Finset.univ.erase i, AddCircle.fourier (n j) (x j) := by
      exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod, mul_assoc]
  unfold torusFinitePolynomial torusPolynomialSectionCoefficients torusPolynomialSectionModes
  simp_rw [he, Finset.sum_mul]
  exact (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem mode hn)
    (fun n => a n * UnitAddTorus.mFourier (mode n) z)).symm.trans (by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro n hn
      rw [(Finset.mem_filter.mp hn).2])

/-- Coordinate sections inherit the frequency bound of the original
rectangle, in exactly the Euclidean form used by the one-variable kernel. -/
theorem torusPolynomialSectionModes_support {d : ℕ} (S : Finset (Fin d → ℤ)) (i : Fin d) (R : ℝ)
    (hS : ∀ n ∈ S, |(n i : ℝ)| ≤ R) :
    ∀ l ∈ torusPolynomialSectionModes S i, ‖Torus.latticeVec l‖ ≤ R := by
  intro l hl
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hl
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simpa only [Torus.latticeVec, Fin.ofNat_eq_cast, Matrix.cons_val_zero, Real.norm_eq_abs,
    sq_abs, Real.sqrt_sq_eq_abs] using hS n hn

/-- The multiplier for a coordinate derivative passes to the section as
the same one-variable multiplier. -/
theorem torusPolynomialSectionCoefficients_mul_symbol {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (i : Fin d) (x : X d) (l : Fin 1 → ℤ) :
    torusPolynomialSectionCoefficients S (fun n => torusCoordinateDerivativeSymbol i n * c n) i x l =
      torusCoordinateDerivativeSymbol 0 l * torusPolynomialSectionCoefficients S c i x l := by
  simp only [torusPolynomialSectionCoefficients, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have he : n i = l 0 := congrFun (Finset.mem_filter.mp hn).2 0
  simp only [torusCoordinateDerivativeSymbol, he, mul_assoc]

end SparseGridCertificate
