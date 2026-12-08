import SparseGridCertificate.HaarAnalysisAxesMaximal
import SparseGridCertificate.FourierLpConvergence

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 600000

/-- The genuine all-dimensional tensor Haar block of a sharp Fourier
block has the full-range product maximal estimate. -/
theorem torusTensorHaarProjection_fourierBlock_ae_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j k : Fin (d + 1) → ℕ) (M : ℕ) (hM : 1 < M)
    (f : UnitAddTorus (Fin (d + 1)) → ℂ)
    (F : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (hF : F =ᵐ[volume] fourierBlock k f) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))),
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) j F x‖ₑ ≤
        haarCellMaximalConstant M ^ (d + 1) * (∏ i, haarBandFactor (j i) (k i)) *
          torusAxesMax (List.finRange (d + 1)) (fun x => ‖fourierBlock k f x‖ₑ) x := by
  let g : C(UnitAddTorus (Fin (d + 1)), ℂ) := ⟨fourierBlock k f, continuous_fourierBlock k f⟩
  have hrep := torusTensorHaarProjection_ae_cells hp (List.finRange (d + 1)) j F g.continuous.measurable hF
  have hpt := enorm_torusAxesHaarCellValue_le_axesMax (List.finRange (d + 1))
    (List.nodup_finRange _) j k M hM g g.continuous.measurable ‖g‖ g.norm_coe_le_norm
    (fun i _ => torusHasAxisBand_fourierBlock k f i)
  have hfactor : torusAxesHaarFactor (List.finRange (d + 1)) j k M =
      haarCellMaximalConstant M ^ (d + 1) * ∏ i, haarBandFactor (j i) (k i) := by
    rw [torusAxesHaarFactor, ← Fin.prod_univ_def, Finset.prod_mul_distrib]
    simp
  filter_upwards [hrep] with x hx
  rw [hx, ← hfactor]
  exact hpt x

/-- A finite Fourier-block sum under a genuine tensor Haar projection is
controlled by the product interaction kernel and ordinary axes maxima. -/
theorem torusTensorHaarProjection_finite_fourierBlocks_ae_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j : Fin (d + 1) → ℕ) (M : ℕ) (hM : 1 < M)
    (f : UnitAddTorus (Fin (d + 1)) → ℂ) (K : Finset (Fin (d + 1) → ℕ))
    (F : (Fin (d + 1) → ℕ) → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (hF : ∀ k ∈ K, F k =ᵐ[volume] fourierBlock k f) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))),
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) j (∑ k ∈ K, F k) x‖ₑ ≤
        haarCellMaximalConstant M ^ (d + 1) * ∑ k ∈ K,
          (∏ i, haarBandFactor (j i) (k i)) *
            torusAxesMax (List.finRange (d + 1)) (fun x => ‖fourierBlock k f x‖ₑ) x := by
  let T := torusTensorHaarProjection hp (List.finRange (d + 1)) j
  have hsum : T (∑ k ∈ K, F k) = ∑ k ∈ K, T (F k) := map_sum T F K
  have hcoe := Lp.coeFn_finsetSum K (fun k => T (F k))
  have hk : ∀ k ∈ K, ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))),
      ‖T (F k) x‖ₑ ≤ haarCellMaximalConstant M ^ (d + 1) *
        ((∏ i, haarBandFactor (j i) (k i)) *
          torusAxesMax (List.finRange (d + 1)) (fun x => ‖fourierBlock k f x‖ₑ) x) := by
    intro k hk
    simpa only [T, mul_assoc] using torusTensorHaarProjection_fourierBlock_ae_le hp j k M hM f (F k) (hF k hk)
  have hall : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))), ∀ k ∈ K,
      ‖T (F k) x‖ₑ ≤ haarCellMaximalConstant M ^ (d + 1) *
        ((∏ i, haarBandFactor (j i) (k i)) *
          torusAxesMax (List.finRange (d + 1)) (fun x => ‖fourierBlock k f x‖ₑ) x) := by
    apply ae_all_iff.2
    intro k
    by_cases h : k ∈ K
    · simpa only [h, true_implies] using hk k h
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hall, hcoe] with x hx hcoe
  rw [hsum]
  change ‖(∑ k ∈ K, T (F k)) x‖ₑ ≤ _
  rw [show (∑ k ∈ K, T (F k)) x = ∑ k ∈ K, T (F k) x by simpa only [Finset.sum_apply] using hcoe]
  refine (enorm_sum_le K _).trans ?_
  calc
    _ ≤ ∑ k ∈ K, haarCellMaximalConstant M ^ (d + 1) *
        ((∏ i, haarBandFactor (j i) (k i)) *
          torusAxesMax (List.finRange (d + 1)) (fun x => ‖fourierBlock k f x‖ₑ) x) :=
      Finset.sum_le_sum (fun k hk => hx k hk)
    _ = _ := by rw [Finset.mul_sum]

end
end SparseGridCertificate
