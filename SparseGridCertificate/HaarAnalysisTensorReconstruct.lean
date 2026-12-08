import SparseGridCertificate.HaarAnalysisAxesSquare
import SparseGridCertificate.HaarAnalysisAxisProjection
import SparseGridCertificate.TensorHaarTables

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology
namespace SparseGridCertificate
noncomputable section

/-- The sum of tensor Haar projections over a rectangular level set equals
the composition of the corresponding axis dyadic averages. -/
theorem sum_torusTensorHaarProjection_rectangle {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (N : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    (∑ u ∈ torusHaarLevelRectangle d N,
      torusTensorHaarProjection hp (List.finRange (d + 1)) u f) =
        torusAxesDyadicAverage hp (List.finRange (d + 1)) N f := by
  let H := Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))
  let A (i : Fin (d + 1)) (u : ℕ) : H →+ H := (torusAxisHaarProjection hp i u).toLinearMap.toAddMonoidHom
  have he (u : Fin (d + 1) → ℕ) (x : H) :
      Fin.foldr (d + 1) (fun i z => A i (u i) z) x = torusTensorHaarProjection hp (List.finRange (d + 1)) u x := by
    rw [Fin.foldr_eq_finRange_foldr]
    generalize List.finRange (d + 1) = is
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [torusTensorHaarProjection, List.foldr_cons, ContinuousLinearMap.comp_apply]
      exact congrArg (A i (u i)) ih
  have hsum (i : Fin (d + 1)) (x : H) :
      ∑ k ∈ Finset.range (N + 1), A i k x = torusAxisDyadicAverage hp i N x := by
    rw [← sum_range_torusAxisHaarProjection hp i N, sum_apply]
    rfl
  have h := sum_fin_foldr_addHom (fun _ : Fin (d + 1) => Finset.range (N + 1)) A f
  simp_rw [he, hsum, Fin.foldr_eq_finRange_foldr] at h
  have hEq : torusAxesDyadicAverage hp (List.finRange (d + 1)) N f =
      (List.finRange (d + 1)).foldr (fun i z => torusAxisDyadicAverage hp i N z) f := by
    generalize List.finRange (d + 1) = is
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [torusAxesDyadicAverage, List.foldr_cons, ContinuousLinearMap.comp_apply]
      exact congrArg (torusAxisDyadicAverage hp i N) ih
  change (∑ u ∈ torusHaarLevelRectangle d N,
    torusTensorHaarProjection hp (List.finRange (d + 1)) u f) = _ at h
  exact h.trans hEq.symm

/-- Rectangular partial tensor Haar sums converge strongly to the Lp input. -/
theorem tendsto_sum_torusTensorHaarProjection {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    Tendsto (fun N => ∑ u ∈ torusHaarLevelRectangle d N,
      torusTensorHaarProjection hp (List.finRange (d + 1)) u f) atTop (𝓝 f) := by
  simp_rw [sum_torusTensorHaarProjection_rectangle]
  exact tendsto_torusAxesDyadicAverage hp _ f

end
end SparseGridCertificate
