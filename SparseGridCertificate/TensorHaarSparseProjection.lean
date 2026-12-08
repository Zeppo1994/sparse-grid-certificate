import SparseGridCertificate.TensorCorrectionError
import SparseGridCertificate.HaarAnalysisTensorAdjoint

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The actual hyperbolic Haar projection of the manuscript. -/
noncomputable def torusHyperbolicHaarProjection (hp : p ≠ ∞) (N : ℕ) : H d p →L[ℂ] H d p :=
  ∑ u ∈ tensorSparseLevels (d + 1) N, torusTensorHaarProjection hp (List.finRange (d + 1)) u

theorem torusHyperbolicHaarProjection_apply (hp : p ≠ ∞) (N : ℕ) (f : H d p) :
    torusHyperbolicHaarProjection hp N f =
      ∑ u ∈ tensorSparseLevels (d + 1) N, torusTensorHaarProjection hp (List.finRange (d + 1)) u f := by
  rw [torusHyperbolicHaarProjection, sum_apply]

/-- Every single tensor Haar component either survives the hyperbolic
projection or is annihilated, according to its total level. -/
theorem torusTensorHaarProjection_hyperbolic (hp : p ≠ ∞) (N : ℕ) (u : Fin (d + 1) → ℕ) (f : H d p) :
    torusTensorHaarProjection hp (List.finRange (d + 1)) u (torusHyperbolicHaarProjection hp N f) =
      if (∑ i, u i) ≤ N then torusTensorHaarProjection hp (List.finRange (d + 1)) u f else 0 := by
  have he (v : Fin (d + 1) → ℕ) :
      torusTensorHaarProjection hp (List.finRange (d + 1)) u
          (torusTensorHaarProjection hp (List.finRange (d + 1)) v f) =
        if v = u then torusTensorHaarProjection hp (List.finRange (d + 1)) u f else 0 := by
    have h := DFunLike.congr_fun (torusTensorHaarProjection_comp hp u v) f
    by_cases hv : v = u
    · subst v
      simpa using h
    · simpa [hv, Ne.symm hv] using h
  rw [torusHyperbolicHaarProjection_apply, map_sum]
  simp only [he, Finset.sum_ite_eq', mem_tensorSparseLevels_iff_sum_le]

/-- The dyadic table of a single sampling piece is fixed by the
hyperbolic Haar projection once the table's total level is retained. -/
theorem torusHyperbolicHaarProjection_dyadicTable (hp : p ≠ ∞) (N : ℕ)
    (v : Fin (d + 1) → ℕ) (hv : (∑ i, v i) ≤ N) (a : DyadicTable v) :
    torusHyperbolicHaarProjection hp N (dyadicTableLp a p) = dyadicTableLp a p := by
  let F := dyadicTableLp a p
  let P (u : Fin (d + 1) → ℕ) := torusTensorHaarProjection hp (List.finRange (d + 1)) u
  have hs : tensorHaarLevelsBelow v ⊆ tensorSparseLevels (d + 1) N := by
    intro u hu
    exact (mem_tensorSparseLevels_iff_sum_le u).mpr
      ((Finset.sum_le_sum (fun i _ => (mem_tensorHaarLevelsBelow.mp hu) i)).trans hv)
  have he : ∑ u ∈ tensorHaarLevelsBelow v, P u F = F := sum_torusTensorHaarProjection_table hp v a
  have hzero (u : Fin (d + 1) → ℕ) (hu : u ∉ tensorHaarLevelsBelow v) : P u F = 0 := by
    rw [← he, map_sum]
    apply Finset.sum_eq_zero
    intro w hw
    have hn : u ≠ w := fun h => hu (h.symm ▸ hw)
    change (P u).comp (P w) F = 0
    rw [show (P u).comp (P w) = 0 by simpa only [P, ite_eq_right hn] using torusTensorHaarProjection_comp hp u w]
    rfl
  rw [torusHyperbolicHaarProjection_apply]
  exact (Finset.sum_subset hs (fun u _ hu => hzero u hu)).symm.trans he

/-- The canonical Lp version of the finite sparse-grid interpolant. -/
noncomputable def tensorSparseInterpolantLp (N : ℕ) (f : X d → ℂ) : H d p :=
  ∑ v ∈ tensorSparseLevels (d + 1) N, tensorSamplingPieceLp v f

theorem tensorSparseInterpolantLp_ae (N : ℕ) (f : X d → ℂ) :
    tensorSparseInterpolantLp (p := p) N f =ᵐ[(volume : Measure (X d))] tensorSparseInterpolant (d + 1) N f := by
  unfold tensorSparseInterpolantLp tensorSparseInterpolant
  exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum (fun v _ => tensorSamplingPieceLp_ae_eq v f))

/-- The identity P_N I_N = I_N uses the genuine sampled sparse-grid
interpolant and the genuine tensor Haar projection. -/
theorem torusHyperbolicHaarProjection_fixes_sparseInterpolant (hp : p ≠ ∞) (N : ℕ) (f : X d → ℂ) :
    torusHyperbolicHaarProjection hp N (tensorSparseInterpolantLp N f) = tensorSparseInterpolantLp N f := by
  unfold tensorSparseInterpolantLp
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  exact torusHyperbolicHaarProjection_dyadicTable hp N v ((mem_tensorSparseLevels_iff_sum_le v).mp hv) _

end SparseGridCertificate
