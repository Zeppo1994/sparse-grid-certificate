import SparseGridCertificate.TensorStrongPeetreVector

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- Reindex an entire mixed sequence norm through a countable bijection. -/
theorem eLpNorm_lqNorm_reindex {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Countable I] (e : ℕ ≃ I) {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (p q : ℝ≥0∞) (u : I → Z → ℝ≥0∞) :
    eLpNorm (fun x => ENNReal.lqNorm q (fun n => u (e n) x)) p μ =
      eLpNorm (fun x => ENNReal.lqNorm q (fun i => u i x)) p μ := by
  congr 1
  funext x
  simpa only [Function.comp_def] using ENNReal.lqNorm_comp_equiv (q := q) e (fun i => u i x)

/-- The finite-q Appendix A vector bound over any countably infinite index. -/
theorem torusPolynomial_productPeetre_vector_corollary_countable
    {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [Infinite I]
    {d : ℕ} {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : max p⁻¹ q⁻¹ < a)
    (b : I → Fin (d + 1) → ℝ) (S : I → Finset (Fin (d + 1) → ℤ))
    (c : I → (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ l n, n ∈ S l → ∀ i, |(n i : ℝ)| ≤ b l i) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      eLpNorm (fun x => ENNReal.lqNorm (ENNReal.ofReal q) (fun l =>
        torusProductPeetreAtBandwidth (b l) a (fun z => ‖torusFinitePolynomial (S l) (c l) z‖ₑ) x))
          (ENNReal.ofReal p) volume ≤
      B * eLpNorm (fun x => ENNReal.lqNorm (ENNReal.ofReal q)
        (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)) (ENNReal.ofReal p) volume := by
  let e : ℕ ≃ I := nonempty_equiv_of_countable.some
  obtain ⟨B, hB, h⟩ := torusPolynomial_productPeetre_vector_corollary hp hq ha
    (fun n => b (e n)) (fun n => S (e n)) (fun n => c (e n)) (fun l => hS (e l))
  refine ⟨B, hB, ?_⟩
  rw [eLpNorm_lqNorm_reindex e volume _ _ (fun l x =>
      torusProductPeetreAtBandwidth (b l) a (fun z => ‖torusFinitePolynomial (S l) (c l) z‖ₑ) x),
    eLpNorm_lqNorm_reindex e volume _ _ (fun l x => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)] at h
  exact h

/-- The q = ∞ Appendix A vector bound over any countably infinite index. -/
theorem torusPolynomial_productPeetre_vector_corollary_top_countable
    {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [Infinite I]
    {d : ℕ} {p a : ℝ} (hp : 0 < p) (ha : p⁻¹ < a)
    (b : I → Fin (d + 1) → ℝ) (S : I → Finset (Fin (d + 1) → ℤ))
    (c : I → (Fin (d + 1) → ℤ) → ℂ)
    (hS : ∀ l n, n ∈ S l → ∀ i, |(n i : ℝ)| ≤ b l i) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      eLpNorm (fun x => ENNReal.lqNorm ∞ (fun l =>
        torusProductPeetreAtBandwidth (b l) a (fun z => ‖torusFinitePolynomial (S l) (c l) z‖ₑ) x))
          (ENNReal.ofReal p) volume ≤
      B * eLpNorm (fun x => ENNReal.lqNorm ∞
        (fun l => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)) (ENNReal.ofReal p) volume := by
  let e : ℕ ≃ I := nonempty_equiv_of_countable.some
  obtain ⟨B, hB, h⟩ := torusPolynomial_productPeetre_vector_corollary_top hp ha
    (fun n => b (e n)) (fun n => S (e n)) (fun n => c (e n)) (fun l => hS (e l))
  refine ⟨B, hB, ?_⟩
  rw [eLpNorm_lqNorm_reindex e volume _ _ (fun l x =>
      torusProductPeetreAtBandwidth (b l) a (fun z => ‖torusFinitePolynomial (S l) (c l) z‖ₑ) x),
    eLpNorm_lqNorm_reindex e volume _ _ (fun l x => ‖torusFinitePolynomial (S l) (c l) x‖ₑ)] at h
  exact h

end SparseGridCertificate
