import SparseGridCertificate.PeriodicPeetre
import SparseGridCertificate.PeriodicDifferences

open MeasureTheory
open scoped ENNReal

namespace SparseGridCertificate

variable {d : Type*} [Fintype d]

/-- The Peetre supremum of a lifted periodic function at dyadic bandwidth. -/
noncomputable def periodicPeetre (j : ℕ) (a : ℝ)
    (g : EuclideanSpace ℝ d → ℂ) (x : EuclideanSpace ℝ d) : ℝ≥0∞ :=
  ⨆ y, ‖g y‖ₑ * ((1 + 2 ^ j * ‖x - y‖ₑ : ℝ≥0∞) ^ a)⁻¹

private theorem dyadicWeight_le_mul (j : ℕ) (x y : EuclideanSpace ℝ d) :
    1 + (2 : ℝ≥0∞) ^ j * ‖x + y‖ₑ ≤
      (1 + 2 ^ j * ‖x‖ₑ) * (1 + 2 ^ j * ‖y‖ₑ) := by
  calc
    _ ≤ 1 + (2 : ℝ≥0∞) ^ j * (‖x‖ₑ + ‖y‖ₑ) := by
      exact add_le_add_right (mul_le_mul_right (eNorm_add_le _ _) _) _
    _ ≤ 1 + ((2 : ℝ≥0∞) ^ j * ‖x‖ₑ + 2 ^ j * ‖y‖ₑ) +
        (2 ^ j * ‖x‖ₑ) * (2 ^ j * ‖y‖ₑ) := by rw [mul_add]; exact le_self_add
    _ = _ := by ring


theorem eNorm_le_periodicPeetre_mul (j : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (g : EuclideanSpace ℝ d → ℂ) (x y : EuclideanSpace ℝ d) :
    ‖g y‖ₑ ≤ periodicPeetre j a g x * ((1 + 2 ^ j * ‖x - y‖ₑ : ℝ≥0∞) ^ a) := by
  let W := (1 + 2 ^ j * ‖x - y‖ₑ : ℝ≥0∞) ^ a
  have hw : W ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ha
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) eNorm_ne_top⟩)
  have hw0 : W ≠ 0 := (ENNReal.rpow_pos_of_nonneg (zero_lt_one.trans_le le_self_add) ha).ne'
  have he : ‖g y‖ₑ * W⁻¹ ≤ periodicPeetre j a g x :=
    le_iSup (fun u => ‖g u‖ₑ * ((1 + 2 ^ j * ‖x - u‖ₑ : ℝ≥0∞) ^ a)⁻¹) y
  have hh := mul_le_mul_left he W
  rwa [mul_assoc, ENNReal.inv_mul_cancel hw0 hw, mul_one] at hh

/-- The differentiated kernel preserves the Peetre weight, with a linear
gain in the shift length. This version suffices when `a ≤ 1`. -/
theorem periodicPolynomial_diff_le_peetre (j M : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (S : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (hS : ∀ m ∈ S, ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (j + 1))
    (x y h : EuclideanSpace ℝ d) (hh : ‖((2 : ℝ) ^ j) • h‖ₑ ≤ 1) :
    let V := EuclideanSpace ℝ d
    let g (z : V) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj z)
    ‖g (y + h) - g y‖ₑ ≤
      (2 : ℝ≥0∞) ^ (M + 1) * Rd.schwartzDecayConst (Rd.bandKernelS (V := V)) 1 (M + 1) *
        Rd.peetreIntegral V M * ‖((2 : ℝ) ^ j) • h‖ₑ *
        (periodicPeetre j a g x * ((1 + 2 ^ j * ‖x - y‖ₑ : ℝ≥0∞) ^ a)) := by
  let V := EuclideanSpace ℝ d
  let g (z : V) := ∑ m ∈ S, c m * UnitAddTorus.mFourier m (Torus.quotientProj z)
  let K := Rd.dilatedBandKernel (V := V) j
  let W (t : V) := 1 + (2 : ℝ≥0∞) ^ j * ‖t‖ₑ
  let B := Rd.schwartzDecayConst (Rd.bandKernelS (V := V)) 1 (M + 1)
  let P := periodicPeetre j a g x * (W (x - y)) ^ a
  let A := (2 : ℝ≥0∞) ^ (M + 1) * B * ‖((2 : ℝ) ^ j) • h‖ₑ
  have hW (t : V) : W t ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) eNorm_ne_top⟩
  have hW0 (t : V) : W t ≠ 0 := (zero_lt_one.trans_le (le_self_add : 1 ≤ W t)).ne'
  have hk (t : V) :
      ‖fwdDiff h K t‖ₑ ≤ A * (2 ^ (j * Module.finrank ℝ V) * (W t ^ (M + 1))⁻¹) := by
    have H := Rd.enorm_higherDiff_dilate_schwartz_le (Rd.bandKernelS (V := V)) 1 (M + 1) j h t
    simp only [Function.iterate_one, pow_one, Nat.cast_one, one_mul] at H
    refine H.trans ?_
    have hp : (1 + ‖((2 : ℝ) ^ j) • h‖ₑ) ^ (M + 1) ≤ (2 : ℝ≥0∞) ^ (M + 1) :=
      pow_le_pow_left' (by simpa only [one_add_one_eq_two] using add_le_add_right hh 1) _
    calc
      _ ≤ B * ‖((2 : ℝ) ^ j) • h‖ₑ * 2 ^ (M + 1) *
          (2 ^ (j * Module.finrank ℝ V) * (W t ^ (M + 1))⁻¹) :=
        mul_le_mul_left (mul_le_mul_right hp _) _
      _ = _ := by unfold A; ring
  have hg (t : V) : ‖g (y - t)‖ₑ ≤ P * W t := by
    refine (eNorm_le_periodicPeetre_mul j a ha g x (y - t)).trans ?_
    have hw : W (x - (y - t)) ≤ W (x - y) * W t := by
      rw [show x - (y - t) = x - y + t by abel]
      exact dyadicWeight_le_mul _ _ _
    have ht : W t ^ a ≤ W t := by
      simpa only [ENNReal.rpow_one] using
        (ENNReal.rpow_le_rpow_of_exponent_le (show 1 ≤ W t from le_self_add) ha₁)
    calc
      _ ≤ periodicPeetre j a g x * (W (x - y) * W t) ^ a :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hw ha) _
      _ ≤ _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← mul_assoc]
        exact mul_le_mul_right ht _
  have he : g (y + h) - g y = ∫ t, fwdDiff h K t * g (y - t) := by
    simp only [g, map_add]
    simpa only [K, Torus.periodicEconv, map_sub] using periodicBandKernel_sub_eq j S c hS (Torus.quotientProj y) h
  change ‖g (y + h) - g y‖ₑ ≤ _
  rw [he]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp only [eNorm_mul]
  have hpoint (t : V) : ‖fwdDiff h K t‖ₑ * ‖g (y - t)‖ₑ ≤
      2 ^ (j * Module.finrank ℝ V) * (W t ^ M)⁻¹ * (A * P) := by
    refine (mul_le_mul' (hk t) (hg t)).trans_eq ?_
    rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero M (hW0 t)))
      (Or.inl (ENNReal.pow_ne_top (hW t)))]
    calc
      _ = ((W t)⁻¹ * W t) * (2 ^ (j * Module.finrank ℝ V) * (W t ^ M)⁻¹ * (A * P)) := by
        ring
      _ = _ := by rw [ENNReal.inv_mul_cancel (hW0 t) (hW t), one_mul]
  refine (lintegral_mono hpoint).trans_eq ?_
  have hm : Measurable (fun t : V => 2 ^ (j * Module.finrank ℝ V) * (W t ^ M)⁻¹) := by
    unfold W
    fun_prop
  rw [lintegral_mul_const (A * P) hm]
  change ((∫⁻ t : V, _ * ((1 + 2 ^ j * ‖t‖ₑ) ^ M)⁻¹) * (A * P)) = _
  rw [Rd.lintegral_dilate_peetre]
  unfold A
  ring

end SparseGridCertificate
