import SparseGridCertificate.HaarAnalysisHaarRange

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 1000000

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

/-- The Haar projection range is exactly the image of reconstruction from
its sparse-grid data. -/
theorem tensorSparseSampleReconstructionToHaar_surjective (d N : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Function.Surjective (tensorSparseSampleReconstructionToHaar d N p hp) := by
  intro y
  obtain ⟨f, hf⟩ := y.property
  choose a ha using (fun j : Fin (d + 1) → ℕ => torusTensorHaarProjection_ae_stepTable hp j f)
  let S := tensorSparseLevels (d + 1) N
  let g : X d → ℂ := ∑ j ∈ S, dyadicTableFunction (a j)
  have hP : torusHyperbolicHaarProjection hp N f =ᵐ[volume] g := by
    rw [torusHyperbolicHaarProjection_apply]
    exact (Lp.coeFn_finsetSum S _).trans (eventuallyEq_sum (fun j _ => ha j))
  have hg : tensorSparseInterpolant (d + 1) N g = g := by
    change tensorSparseInterpolant (d + 1) N (∑ j ∈ S, dyadicTableFunction (a j)) = _
    rw [← tensorSparseInterpolantLinear_apply, map_sum]
    simp only [tensorSparseInterpolantLinear_apply]
    apply Finset.sum_congr rfl
    intro j hj
    exact tensorSparseInterpolant_dyadicTable j ((mem_tensorSparseLevels_iff_sum_le j).mp hj) (a j)
  let nodes := tensorSparseGridNodes (d + 1) N
  let s : nodes → ℂ := fun z => g z.val
  have hs : tensorSparseInterpolant (d + 1) N (extendFiniteSamples nodes s) = g := by
    rw [tensorSparseInterpolant_eq_of_eqOn_nodes _ _ (fun x hx => by
      simpa [nodes, s] using (extendFiniteSamples_apply_mem nodes g x hx))]
    exact hg
  refine ⟨s, ?_⟩
  apply Subtype.ext
  change tensorSparseInterpolantLp (p := p) N (extendFiniteSamples nodes s) = y.val
  rw [← hf]
  apply Lp.ext
  exact ((tensorSparseInterpolantLp_ae N (extendFiniteSamples nodes s)).trans (Filter.Eventually.of_forall fun x => congrFun hs x)).trans hP.symm

/-- Sparse-grid nodal data are linearly isomorphic to the range of the actual
hyperbolic Haar projection. -/
def tensorSparseSamplesEquivHaarRange (d N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (tensorSparseGridNodes (d + 1) N → ℂ) ≃ₗ[ℂ]
      (torusHyperbolicHaarProjection (d := d) hp N).toLinearMap.range :=
  LinearEquiv.ofBijective (tensorSparseSampleReconstructionToHaar d N p hp)
    ⟨tensorSparseSampleReconstructionToHaar_injective d N p hp,
      tensorSparseSampleReconstructionToHaar_surjective d N p hp⟩

/-- The rank of the actual hyperbolic Haar projection equals the number of
sparse-grid nodes. -/
theorem finrank_torusHyperbolicHaarProjection (d N : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Module.finrank ℂ (torusHyperbolicHaarProjection (d := d) hp N).toLinearMap.range =
      (tensorSparseGridNodes (d + 1) N).card := by
  rw [← (tensorSparseSamplesEquivHaarRange d N p hp).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

/-- Cardinal-valued rank formulation of the sparse-grid dimension identity. -/
theorem rank_torusHyperbolicHaarProjection (d N : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (torusHyperbolicHaarProjection (d := d) hp N).toLinearMap.rank =
      ((tensorSparseGridNodes (d + 1) N).card : Cardinal) := by
  change Module.rank ℂ (torusHyperbolicHaarProjection (d := d) hp N).toLinearMap.range = _
  rw [← (tensorSparseSamplesEquivHaarRange d N p hp).rank_eq,
    ← Module.finrank_eq_rank ℂ (tensorSparseGridNodes (d + 1) N → ℂ),
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end SparseGridCertificate
