import SparseGridCertificate.TrigRectanglePolynomial
import SparseGridCertificate.ProductPeetre

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)
private abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- The dimension-one differentiated kernel constant, independent of the
bandwidth and of the choice of coordinate in the product. -/
noncomputable def coordinatePeetreDerivativeConstant (M L : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (M + L) * Rd.schwartzDecayConst (Rd.bandKernelS (V := Line)) 1 (M + L) *
    Rd.peetreIntegral Line M

theorem coordinatePeetreDerivativeConstant_ne_top {M L : ℕ} (hM : 1 < M) :
    coordinatePeetreDerivativeConstant M L ≠ ∞ := by
  apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (Rd.schwartzDecayConst_ne_top _ _ _))
  apply Rd.peetreIntegral_ne_top
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using hM

/-- After multiplication by its Peetre weight, a partial derivative is
controlled by the Peetre supremum of its one-coordinate section, with a
single power of the dyadic bandwidth. -/
theorem torusPolynomialCoordinateDerivative_weighted_le {d : ℕ} (M L k : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hL : a ≤ L) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (i : Fin d)
    (hS : ∀ n ∈ S, |(n i : ℝ)| ≤ (2 : ℝ) ^ (k + 1)) (x : X d) (y : Fin d → Line) :
    let t : X d := fun j => Torus.quotientProj (y j) 0
    let x₀ := torusCoordinateLift (fun _ => x i)
    let G (z : Line) := torusFinitePolynomial S c (Function.update t i (Torus.quotientProj z 0))
    ‖torusFinitePolynomial S (fun n => torusCoordinateDerivativeSymbol i n * c n) t‖ₑ *
        coordinatePeetreWeight k a x₀ (y i) ≤
      coordinatePeetreDerivativeConstant M L * 2 ^ k * periodicPeetre k a G x₀ := by
  let t : X d := fun j => Torus.quotientProj (y j) 0
  let x₀ := torusCoordinateLift (fun _ => x i)
  let A := torusPolynomialSectionModes S i
  let b := torusPolynomialSectionCoefficients S c i t
  let G (z : Line) := torusFinitePolynomial S c (Function.update t i (Torus.quotientProj z 0))
  let v : Line := WithLp.toLp 2 (Pi.single (0 : Fin 1) (1 : ℝ))
  have hv : ‖v‖ₑ = 1 := by
    rw [← ofReal_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    norm_num [v]
  let W := (1 + 2 ^ k * ‖x₀ - y i‖ₑ : ℝ≥0∞) ^ a
  have hW : W ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ha
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) eNorm_ne_top⟩)
  have hW₀ : W ≠ 0 := (ENNReal.rpow_pos_of_nonneg (zero_lt_one.trans_le le_self_add) ha).ne'
  have hG : torusFinitePolynomial A b ∘ Torus.quotientProj = G := by
    funext z
    exact (torusFinitePolynomial_update_eq_section S c i t (Torus.quotientProj z)).symm
  have ht : Function.update t i (Torus.quotientProj (y i) 0) = t := Function.update_eq_self i t
  have hcoef :
      torusFinitePolynomial A (fun l => torusCoordinateDerivativeSymbol 0 l * b l) (Torus.quotientProj (y i)) =
        torusFinitePolynomial S (fun n => torusCoordinateDerivativeSymbol i n * c n) t := by
    have hh := torusFinitePolynomial_update_eq_section S (fun n => torusCoordinateDerivativeSymbol i n * c n)
      i t (Torus.quotientProj (y i))
    rw [ht] at hh
    have he : torusPolynomialSectionCoefficients S (fun n => torusCoordinateDerivativeSymbol i n * c n) i t =
        fun l => torusCoordinateDerivativeSymbol 0 l * b l :=
      funext (torusPolynomialSectionCoefficients_mul_symbol S c i t)
    rw [he] at hh
    exact hh.symm
  have hder := hasLineDerivAt_torusPolynomialCoordinate A b 0 (y i)
  have hh := periodicPolynomial_lineDeriv_le_peetre k M L ha hL A b
    (torusPolynomialSectionModes_support S i _ hS) x₀ (y i) v
  change ‖lineDeriv ℝ (torusFinitePolynomial A b ∘ Torus.quotientProj) (y i) v‖ₑ ≤
    coordinatePeetreDerivativeConstant M L * (2 ^ k * ‖v‖ₑ) *
      (periodicPeetre k a (torusFinitePolynomial A b ∘ Torus.quotientProj) x₀ * W) at hh
  rw [hder.lineDeriv, hcoef, hG, hv, mul_one] at hh
  change _ * W⁻¹ ≤ _
  refine (mul_le_mul' hh le_rfl).trans_eq ?_
  rw [mul_assoc, mul_assoc (periodicPeetre k a G x₀), ENNReal.mul_inv_cancel hW₀ hW, mul_one]

end SparseGridCertificate
