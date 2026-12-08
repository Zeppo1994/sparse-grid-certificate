import SparseGridCertificate.TensorPeetreBandwidth

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

/-- The genuine strong-rectangle endpoint for arbitrary coordinate
bandwidths, including bandwidths below one and powers below one. -/
theorem torusPolynomial_productPeetreAtBandwidth_endpoint {d : ℕ} {a σ : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (has : 1 ≤ a * σ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (b : Fin (d + 1) → ℝ)
      (S : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℂ),
      (∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ b i) →
      ∀ x : UnitAddTorus (Fin (d + 1)),
        torusProductPeetreAtBandwidth b a (fun z => ‖torusFinitePolynomial S c z‖ₑ) x ^ σ ≤
          C * torusStrongMax (fun z => ‖torusFinitePolynomial S c z‖ₑ ^ σ) x := by
  obtain ⟨C, hC, h⟩ := torusPolynomial_productPeetre_endpoint (d := d) ha hσ has
  refine ⟨C, hC, ?_⟩
  intro b S c hS x
  obtain ⟨k, hk, hk'⟩ := exists_dyadicBandwidthEnvelope b
  let G := fun z => ‖torusFinitePolynomial S c z‖ₑ
  have hpoly : ∀ n ∈ S, ∀ i, |(n i : ℝ)| ≤ (2 : ℝ) ^ (k i + 1) := by
    intro n hn i
    exact (hS n hn i).trans ((le_max_right 1 (b i)).trans (hk' i).le)
  have he := torusPolynomialPeetreAtBandwidth_max_one_eq ha b S c hS x
  have hb := torusProductPeetreAtBandwidth_antitone ha hk G x
  rw [torusProductPeetreAtBandwidth_dyadic] at hb
  rw [← he]
  exact (ENNReal.rpow_le_rpow hb hσ.le).trans (h k S c hpoly x)

end SparseGridCertificate
