import SparseGridCertificate.SamplingProductPeetre

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev PairTorus := CircleTorus × CircleTorus

/-- A one-coordinate Peetre estimate lifts through the other coordinate's
Peetre supremum, with no change in its constant. -/
theorem periodicPeetre_secondOperator_le_productPeetre
    (k : Fin 2 → ℕ) {a : ℝ} (g : PairTorus → ℂ)
    (hg : HasProductBands k g) (t : PairTorus)
    (T : (CircleTorus → ℂ) → CircleTorus → ℂ) (C : ℝ≥0∞)
    (hT : ∀ c : ℤ → ℂ, ‖T (circleBandPolynomial (k 1) c) t.2‖ₑ ≤
      C * periodicPeetre (k 1) a (circleBandPolynomial (k 1) c ∘ Torus.quotientProj)
        (torusCoordinateLift t.2)) :
    periodicPeetre (k 0) a
        ((fun u => T (fun v => g (u, v)) t.2) ∘ Torus.quotientProj) (torusCoordinateLift t.1) ≤
      C * productPeetre k a g t := by
  unfold periodicPeetre
  refine iSup_le fun x => ?_
  obtain ⟨c, hc⟩ := hg.2 (Torus.quotientProj x)
  have h := hT c
  rw [← funext hc] at h
  have hh := mul_le_mul_left h (coordinatePeetreWeight (k 0) a (torusCoordinateLift t.1) x)
  refine hh.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  simp only [periodicPeetre, Function.comp_apply, ENNReal.iSup_mul]
  refine iSup_le fun y => ?_
  rw [mul_right_comm]
  exact le_iSup_of_le x (le_iSup_of_le y le_rfl)

/-- Two one-coordinate estimates compose into the product-Peetre estimate,
provided that the second operation preserves the first-coordinate band. -/
theorem two_coordinate_operator_le_productPeetre
    (k : Fin 2 → ℕ) {a : ℝ} (g : PairTorus → ℂ)
    (hg : HasProductBands k g) (t : PairTorus)
    (T₀ T₁ : (CircleTorus → ℂ) → CircleTorus → ℂ) (C₀ C₁ : ℝ≥0∞)
    (hT₀ : ∀ c : ℤ → ℂ, ‖T₀ (circleBandPolynomial (k 0) c) t.1‖ₑ ≤
      C₀ * periodicPeetre (k 0) a (circleBandPolynomial (k 0) c ∘ Torus.quotientProj)
        (torusCoordinateLift t.1))
    (hT₁ : ∀ c : ℤ → ℂ, ‖T₁ (circleBandPolynomial (k 1) c) t.2‖ₑ ≤
      C₁ * periodicPeetre (k 1) a (circleBandPolynomial (k 1) c ∘ Torus.quotientProj)
        (torusCoordinateLift t.2))
    (hband : ∃ c, (fun u => T₁ (fun v => g (u, v)) t.2) = circleBandPolynomial (k 0) c) :
    ‖T₀ (fun u => T₁ (fun v => g (u, v)) t.2) t.1‖ₑ ≤
      C₀ * C₁ * productPeetre k a g t := by
  obtain ⟨c, hc⟩ := hband
  have h := hT₀ c
  rw [← hc] at h
  refine h.trans ((mul_le_mul_right
    (periodicPeetre_secondOperator_le_productPeetre k g hg t T₁ C₁ hT₁) C₀).trans_eq ?_)
  ring

end
end SparseGridCertificate
