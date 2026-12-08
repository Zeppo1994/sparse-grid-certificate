import SparseGridCertificate.PeriodicBandKernel
import FunctionSpaces.Analysis.Maximal.HardyLittlewoodMaximal

open MeasureTheory
open scoped ENNReal

namespace SparseGridCertificate

variable {d : Type*} [Fintype d]

/-- The factor beside the maximal function in a local forward-difference
bound, uniform over the polynomial and its bandwidth. -/
noncomputable def periodicDifferenceConst (d : Type*) [Fintype d] (M : ℕ) : ℝ≥0∞ :=
  Rd.decayMaximalConst (EuclideanSpace ℝ d) M *
    (2 : ℝ≥0∞) ^ M * Rd.schwartzDecayConst (Rd.bandKernelS (V := EuclideanSpace ℝ d)) 1 M

/-- A shift shorter than a bandwidth length gives a first-difference gain,
with the integrand controlled by the maximal function of the same
periodic polynomial. -/
theorem periodicPolynomial_diff_le_maximal (j M : ℕ) (hM : Fintype.card d < M)
    (S : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (hS : ∀ m ∈ S, ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (j + 1))
    (x h : EuclideanSpace ℝ d) (hh : ‖((2 : ℝ) ^ j) • h‖ₑ ≤ 1) :
    let g (z : EuclideanSpace ℝ d) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj z)
    ‖g (x + h) - g x‖ₑ ≤
      periodicDifferenceConst d M * ‖((2 : ℝ) ^ j) • h‖ₑ *
        Rd.maximalFunction (fun z => ‖g z‖ₑ) x := by
  let V := EuclideanSpace ℝ d
  let g (z : V) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj z)
  let K := Rd.dilatedBandKernel (V := V) j
  let B := Rd.schwartzDecayConst (Rd.bandKernelS (V := V)) 1 M
  let A := (2 : ℝ≥0∞) ^ M * B * ‖((2 : ℝ) ^ j) • h‖ₑ
  have hA : A ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (Rd.schwartzDecayConst_ne_top _ _ _)) eNorm_ne_top
  have hM' : Module.finrank ℝ V < M := by simpa [V, finrank_euclideanSpace] using hM
  have hk (y : V) : ‖fwdDiff h K y‖ₑ ≤
      A * 2 ^ (j * Module.finrank ℝ V) * ((1 + 2 ^ j * ‖y‖ₑ) ^ M)⁻¹ := by
    have H := Rd.enorm_higherDiff_dilate_schwartz_le (Rd.bandKernelS (V := V)) 1 M j h y
    simp only [Function.iterate_one, pow_one, Nat.cast_one, one_mul] at H
    refine H.trans ?_
    have hp : (1 + ‖((2 : ℝ) ^ j) • h‖ₑ) ^ M ≤ (2 : ℝ≥0∞) ^ M := by
      exact pow_le_pow_left' (by simpa only [one_add_one_eq_two] using add_le_add_right hh 1) _
    calc
      _ ≤ B * ‖((2 : ℝ) ^ j) • h‖ₑ * 2 ^ M *
          (2 ^ (j * Module.finrank ℝ V) * ((1 + 2 ^ j * ‖y‖ₑ) ^ M)⁻¹) :=
        mul_le_mul_left (mul_le_mul_right hp _) _
      _ = _ := by unfold A; ring
  have he : g (x + h) - g x = ∫ y, fwdDiff h K y * g (x - y) := by
    simp only [g, map_add]
    simpa only [K, Torus.periodicEconv, map_sub] using periodicBandKernel_sub_eq j S c hS (Torus.quotientProj x) h
  change ‖g (x + h) - g x‖ₑ ≤ _
  rw [he]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp only [eNorm_mul]
  have hbound := Rd.lintegral_mul_le_maximalFunction_of_one_add_norm (j := j) hM' hA
    hk (fun z => ‖g z‖ₑ) x
  exact hbound.trans_eq (by unfold periodicDifferenceConst A B V; ring)

end SparseGridCertificate
