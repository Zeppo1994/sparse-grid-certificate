import SparseGridCertificate.TensorPeetreRealDerivative

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- The canonical identification of Euclidean coordinates with the product
of the corresponding one-dimensional Euclidean spaces. -/
noncomputable def euclideanCoordinates (d : ℕ) : V d ≃ (Fin (d + 1) → Line) where
  toFun x i := WithLp.toLp 2 (fun _ : Fin 1 => x i)
  invFun x := WithLp.toLp 2 (fun i => x i 0)
  left_inv x := by ext i; rfl
  right_inv x := by
    funext i
    ext j
    fin_cases j
    rfl

/-- The product Peetre expression directly on Euclidean space. -/
noncomputable def euclideanProductPeetre {d : ℕ} (b : Fin (d + 1) → ℝ) (a : ℝ)
    (G : X d → ℝ≥0∞) (x : V d) : ℝ≥0∞ :=
  ⨆ y : V d, G (Torus.quotientProj y) *
    ∏ i, ((1 + ENNReal.ofReal (b i) * ENNReal.ofReal |x i - y i|) ^ a)⁻¹

/-- This is the actual supremum of averages over real product rectangles
containing the Euclidean point. -/
noncomputable def euclideanStrongMax {d : ℕ} (G : X d → ℝ≥0∞) (x : V d) : ℝ≥0∞ :=
  liftedStrongMax G (euclideanCoordinates d x)

/-- The Euclidean coordinate formula for the product Peetre envelope
agrees with its arbitrary-lift version. -/
theorem euclideanProductPeetre_eq_lifted {d : ℕ} (b : Fin (d + 1) → ℝ) (a : ℝ)
    (G : X d → ℝ≥0∞) (x : V d) :
    euclideanProductPeetre b a G x = liftedProductPeetre b a G (euclideanCoordinates d x) := by
  let E := euclideanCoordinates d
  unfold euclideanProductPeetre liftedProductPeetre
  rw [← E.iSup_comp]
  apply iSup_congr
  intro y
  have hQ : (fun i => Torus.quotientProj (E y i) 0) = Torus.quotientProj y := by
    funext i
    rfl
  rw [hQ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold torusBandwidthPeetreWeight
  congr 3
  rw [← ofReal_norm, torusLine_norm_eq_abs]
  rfl

/-- Appendix A's scalar Peetre inequality in its Euclidean-coordinate form. -/
theorem euclideanPolynomial_productPeetre_endpoint {d : ℕ} {a σ : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (has : 1 ≤ a * σ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Fin (d + 1) → ℝ)
      (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ),
      (∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ b i) → ∀ x : V d,
        euclideanProductPeetre b a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x ≤
          C * (euclideanStrongMax (fun z => ‖torusFinitePolynomial S c z‖ₑ ^ σ) x) ^ σ⁻¹ := by
  obtain ⟨C, hC, h⟩ := liftedPolynomial_productPeetre_endpoint (d := d) ha hσ has
  refine ⟨C, hC, ?_⟩
  intro b S c hS x
  rw [euclideanProductPeetre_eq_lifted]
  exact h b S c hS (euclideanCoordinates d x)

/-- Appendix A's mixed derivative estimate in Euclidean coordinates. -/
theorem euclideanPolynomialPartialDerivatives_le_productPeetre {d : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Fin (d + 1) → ℝ) (S : Finset (Fin (d + 1) → ℤ))
      (c : (Fin (d + 1) → ℤ) → ℂ), (∀ i, 1 ≤ b i) → (∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ b i) →
      ∀ (e : Finset (Fin (d + 1))) (x : V d),
        euclideanProductPeetre b a (fun z => ‖torusPolynomialPartialDerivatives S c e z‖ₑ) x ≤
          C * (∏ i ∈ e, ENNReal.ofReal (b i)) *
            euclideanProductPeetre b a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x := by
  obtain ⟨C, hC, h⟩ := liftedPolynomialPartialDerivatives_le_productPeetreAtBandwidth (d := d) ha
  refine ⟨C, hC, ?_⟩
  intro b S c hb hS e x
  simp only [euclideanProductPeetre_eq_lifted]
  exact h b S c hb hS e (euclideanCoordinates d x)

end SparseGridCertificate
