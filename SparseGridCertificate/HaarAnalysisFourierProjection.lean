import SparseGridCertificate.HaarAnalysisFractionalGraph
import SparseGridCertificate.HaarAnalysisTailWeights
import SparseGridCertificate.TensorHaarSparseProjection

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 600000

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

/-- Sharp Fourier blocks are pairwise disjoint projections. -/
theorem fourierBlockCLM_comp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j k : Fin d → ℕ) :
    (fourierBlockCLM p j).comp (fourierBlockCLM p k) =
      if j = k then fourierBlockCLM p j else 0 := by
  apply Torus.ext_mFourierLp hp
  intro n
  by_cases h : j = k
  · subst k
    by_cases hj : n ∈ frequencyBox j <;> simp [fourierBlockCLM_character, hj]
  · by_cases hk : n ∈ frequencyBox k
    · have hj : n ∉ frequencyBox j := fun hj => (Finset.disjoint_left.mp (frequencyBox_disjoint h)) hj hk
      simp [fourierBlockCLM_character, h, hk, hj]
    · simp [fourierBlockCLM_character, h, hk]

/-- The actual hyperbolic Fourier projection, retaining sharp levels of
total degree at most N. -/
def torusHyperbolicFourierProjection {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (N : ℕ) : H d p →L[ℂ] H d p :=
  ∑ k ∈ tensorSparseLevels (d + 1) N, fourierBlockCLM p k

theorem torusHyperbolicFourierProjection_apply {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (N : ℕ) (f : H d p) :
    torusHyperbolicFourierProjection N f =
      ∑ k ∈ tensorSparseLevels (d + 1) N, fourierBlockLp p k f := by
  rw [torusHyperbolicFourierProjection, sum_apply]
  simp only [fourierBlockCLM_apply]

/-- The pointwise sharp hyperbolic Fourier sum, in any finite dimension. -/
def hyperbolicFourierSum {d : ℕ} (N : ℕ) (f : UnitAddTorus (Fin d) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  ∑ k ∈ tensorSparseLevels d N, fourierBlock k f

/-- A concrete continuous representative of the hyperbolic Fourier projection. -/
def torusHyperbolicFourierPolynomial {d : ℕ} (N : ℕ) (f : X d → ℂ) : X d → ℂ :=
  hyperbolicFourierSum N f

theorem torusHyperbolicFourierProjection_ae {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (N : ℕ) (f : H d p) : torusHyperbolicFourierProjection N f =ᵐ[volume]
      torusHyperbolicFourierPolynomial N f := by
  rw [torusHyperbolicFourierProjection_apply]
  exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum (fun k _ => fourierBlockLp_ae p k f))

theorem continuous_torusHyperbolicFourierPolynomial {d : ℕ} (N : ℕ) (f : X d → ℂ) :
    Continuous (torusHyperbolicFourierPolynomial N f) := by
  unfold torusHyperbolicFourierPolynomial hyperbolicFourierSum
  convert continuous_finsetSum (tensorSparseLevels (d + 1) N) (fun k hk => continuous_fourierBlock k f) using 1
  funext x
  simp

/-- Every sharp Fourier component is either retained or annihilated. -/
theorem fourierBlockCLM_hyperbolic {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (N : ℕ) (j : Fin (d + 1) → ℕ) (f : H d p) :
    fourierBlockCLM p j (torusHyperbolicFourierProjection N f) =
      if (∑ i, j i) ≤ N then fourierBlockCLM p j f else 0 := by
  rw [torusHyperbolicFourierProjection_apply, map_sum]
  have he (k : Fin (d + 1) → ℕ) : fourierBlockCLM p j (fourierBlockLp p k f) =
      if k = j then fourierBlockCLM p j f else 0 := by
    rw [← fourierBlockCLM_apply]
    have h := DFunLike.congr_fun (fourierBlockCLM_comp hp j k) f
    by_cases hj : j = k
    · subst k; simpa using h
    · simpa [hj, Ne.symm hj] using h
  simp only [he, Finset.sum_ite_eq', mem_tensorSparseLevels_iff_sum_le]

end
end SparseGridCertificate
