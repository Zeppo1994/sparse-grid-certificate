import SparseGridCertificate.HaarAnalysisFourierProjectionMaximal

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- Finite Fourier-block synthesis under an actual tensor Haar projection,
with the sharp almost-diagonal interaction kernel. -/
theorem tensorHaarBlock_finite_fourierBlocks_ae_ae_le_maximalKernel
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (j : Fin 2 → ℕ) (M : ℕ) (hM : 1 < M)
    (f : UnitAddTorus (Fin 2) → ℂ) (K : Finset (Fin 2 → ℕ))
    (F : (Fin 2 → ℕ) → Lp ℂ p (volume : Measure (UnitAddTorus (Fin 2))))
    (hF : ∀ k ∈ K, F k =ᵐ[(volume : Measure (UnitAddTorus (Fin 2)))] fourierBlock k f) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      ‖tensorHaarBlock hp (j 0) (j 1) (∑ k ∈ K, torusToSquareLp (F k)) (x, y)‖ₑ ≤
        (haarCellMaximalConstant M) ^ 2 * ∑ k ∈ K,
          (∏ i, haarBandFactor (j i) (k i)) *
          torusCoordinateMax (torusSecondCoordinateMax (fun z => ‖fourierBlock k f (planarTorusCoordinates.symm z)‖ₑ))
            (fun _ => intervalToCircle x, fun _ => intervalToCircle y) := by
  let T := tensorHaarBlockL (𝕜 := ℂ) hp (j 0) (j 1)
  let U (k : Fin 2 → ℕ) := torusToSquareLp (F k)
  have he : tensorHaarBlock hp (j 0) (j 1) (∑ k ∈ K, U k) = ∑ k ∈ K, T (U k) := by
    change T (∑ k ∈ K, U k) = _
    exact map_sum T U K
  have hcoe := Lp.coeFn_finsetSum K (fun k => T (U k))
  have hcoe' := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hcoe
  have hcoe'' := Measure.ae_ae_of_ae_prod hcoe'
  have hk : ∀ k ∈ K, ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      ‖T (U k) (x, y)‖ₑ ≤ (haarCellMaximalConstant M) ^ 2 *
        ((∏ i, haarBandFactor (j i) (k i)) *
          torusCoordinateMax (torusSecondCoordinateMax (fun z => ‖fourierBlock k f (planarTorusCoordinates.symm z)‖ₑ))
            (fun _ => intervalToCircle x, fun _ => intervalToCircle y)) := by
    intro k hk
    have H := tensorHaarBlock_fourierBlock_ae_ae_le_productMaximal hp j k M hM f (F k) (hF k hk)
    filter_upwards [H] with y Hy
    filter_upwards [Hy] with x Hx
    convert Hx using 1 <;> simp only [T, U, tensorHaarBlockL_apply, Fin.prod_univ_two] <;> ring
  have hall : ∀ᵐ y ∂(volume : Measure I), ∀ k ∈ K, ∀ᵐ x ∂(volume : Measure I),
      ‖T (U k) (x, y)‖ₑ ≤ (haarCellMaximalConstant M) ^ 2 *
        ((∏ i, haarBandFactor (j i) (k i)) *
          torusCoordinateMax (torusSecondCoordinateMax (fun z => ‖fourierBlock k f (planarTorusCoordinates.symm z)‖ₑ))
            (fun _ => intervalToCircle x, fun _ => intervalToCircle y)) := by
    apply ae_all_iff.2
    intro k
    by_cases h : k ∈ K
    · simpa only [h, true_implies] using hk k h
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hall, hcoe''] with y hy hcy
  have hy' : ∀ᵐ x ∂(volume : Measure I), ∀ k ∈ K,
      ‖T (U k) (x, y)‖ₑ ≤ (haarCellMaximalConstant M) ^ 2 *
        ((∏ i, haarBandFactor (j i) (k i)) *
          torusCoordinateMax (torusSecondCoordinateMax (fun z => ‖fourierBlock k f (planarTorusCoordinates.symm z)‖ₑ))
            (fun _ => intervalToCircle x, fun _ => intervalToCircle y)) := by
    apply ae_all_iff.2
    intro k
    by_cases h : k ∈ K
    · filter_upwards [hy k h] with x hx _
      exact hx
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hy', hcy] with x hx hcx
  rw [he]
  change ‖(∑ k ∈ K, T (U k)) (x, y)‖ₑ ≤ _
  have hsum : (∑ k ∈ K, T (U k)) (x, y) = ∑ k ∈ K, T (U k) (x, y) := by
    simpa only [Function.comp_def, Prod.swap_prod_mk, Finset.sum_apply] using hcx
  rw [hsum]
  refine (enorm_sum_le K _).trans ?_
  calc
    _ ≤ ∑ k ∈ K, (haarCellMaximalConstant M) ^ 2 *
        ((∏ i, haarBandFactor (j i) (k i)) *
          torusCoordinateMax (torusSecondCoordinateMax (fun z => ‖fourierBlock k f (planarTorusCoordinates.symm z)‖ₑ))
            (fun _ => intervalToCircle x, fun _ => intervalToCircle y)) := Finset.sum_le_sum (fun k hk => hx k hk)
    _ = _ := by rw [Finset.mul_sum]

end
end SparseGridCertificate
