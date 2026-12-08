import SparseGridCertificate.TensorPeetreRealLift
import SparseGridCertificate.TensorPeetreDerivative

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

/-- The manuscript's mixed-partial product Peetre inequality at every
real lift, for arbitrary coordinate bandwidths at least one. -/
theorem liftedPolynomialPartialDerivatives_le_productPeetreAtBandwidth {d : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Fin (d + 1) → ℝ) (S : Finset (Fin (d + 1) → ℤ))
      (c : (Fin (d + 1) → ℤ) → ℂ), (∀ i, 1 ≤ b i) → (∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ b i) →
      ∀ (e : Finset (Fin (d + 1))) (x : Fin (d + 1) → EuclideanSpace ℝ (Fin 1)),
        liftedProductPeetre b a (fun z => ‖torusPolynomialPartialDerivatives S c e z‖ₑ) x ≤
          C * (∏ i ∈ e, ENNReal.ofReal (b i)) *
            liftedProductPeetre b a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x := by
  obtain ⟨C, hC, h⟩ := torusPolynomialPartialDerivatives_le_productPeetreAtBandwidth (d := d) ha
  refine ⟨C, hC, ?_⟩
  intro b S c hb hS e x
  simp only [liftedProductPeetre_eq_torus]
  exact h b S c hb hS e _

/-- If a differentiated coordinate has bandwidth below one, every allowed
integer frequency is zero there, so the mixed derivative is zero. -/
theorem torusPolynomialPartialDerivatives_eq_zero_of_bandwidth_lt_one {d : ℕ}
    (b : Fin (d + 1) → ℝ) (S : Finset (Fin (d + 1) → ℤ))
    (c : (Fin (d + 1) → ℤ) → ℂ) (hS : ∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ b i)
    (e : Finset (Fin (d + 1))) {i : Fin (d + 1)} (hi : i ∈ e) (hbi : b i < 1) :
    torusPolynomialPartialDerivatives S c e = 0 := by
  funext x
  unfold torusPolynomialPartialDerivatives torusFinitePolynomial
  apply Finset.sum_eq_zero
  intro n hn
  have hlt : |(n i : ℝ)| < 1 := (hS n hn i).trans_lt hbi
  have hcast : |(n i : ℝ)| = ((n i).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hcast] at hlt
  have hnat : (n i).natAbs < 1 := by exact_mod_cast hlt
  have hn0 : n i = 0 := Int.natAbs_eq_zero.mp (by omega)
  have hz : (∏ j ∈ e, torusCoordinateDerivativeSymbol j n) = 0 := by
    apply Finset.prod_eq_zero hi
    simp [torusCoordinateDerivativeSymbol, hn0]
  simp [hz]

end SparseGridCertificate
