import SparseGridCertificate.HaarAnalysisLpLowerSemi
import SparseGridCertificate.HaarAnalysisFourierFiniteNorm
import SparseGridCertificate.FourierLpConvergence

open MeasureTheory Filter
open scoped ENNReal unitInterval TorusHaar Topology
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 800000

/-- The positive-smoothness planar Haar square estimate for actual Lp Haar
projections and the manuscript's sharp Fourier mixed Sobolev norm. -/
theorem tensorHaarSquare_le_mixedSobolevNorm {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hr : 0 < r)
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin 2))))
    (hf : mixedSobolevNorm p r f ≠ ∞) (M : ℕ) (hM : 1 < M) :
    eLpNorm (fun z => ENNReal.lqNorm 2 (fun j : Fin 2 → ℕ => Rd.mixedWeight r j *
      ‖tensorHaarBlock (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top (j 0) (j 1)
        (torusToSquareLp f) z‖ₑ)) (ENNReal.ofReal p) ((volume : Measure I).prod volume) ≤
      ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ 2 *
       (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ 2) * mixedSobolevNorm p r f := by
  let e : ℕ ≃ (Fin 2 → ℕ) := ((finTwoArrowEquiv ℕ).trans Nat.pairEquiv).symm
  let K (n : ℕ) := (Finset.range n).image e
  let B (j : Fin 2 → ℕ) := fourierBlockLp (ENNReal.ofReal p) j f
  let T := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := ENNReal.ofReal p) ℂ squareToTorus measurePreserving_squareToTorus
  let U (n : ℕ) := ∑ j ∈ K n, torusToSquareLp (B j)
  let C := ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ 2 *
       (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ 2) * mixedSobolevNorm p r f
  have hsum := hasSum_fourierBlockLp (zero_lt_one.trans hp) hr f hf
  have hseq := ((e.hasSum_iff).2 hsum).tendsto_sum_nat
  have hU : Tendsto U atTop (𝓝 (torusToSquareLp f)) := by
    have H := (T.continuous.tendsto f).comp hseq
    have he (n : ℕ) : T (∑ i ∈ Finset.range n, B (e i)) = U n := by
      change Lp.compMeasurePreserving squareToTorus measurePreserving_squareToTorus _ = _
      rw [map_sum]
      dsimp [U, K, torusToSquareLp]
      rw [Finset.sum_image]
      exact e.injective.injOn
    change Tendsto (fun n => T (∑ i ∈ Finset.range n, B (e i))) atTop (𝓝 (torusToSquareLp f)) at H
    simpa only [he] using H
  let A (j : ℕ) (n : ℕ) := tensorHaarBlock (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    (e j 0) (e j 1) (U n)
  let V (j : ℕ) := tensorHaarBlock (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    (e j 0) (e j 1) (torusToSquareLp f)
  have hA (j : ℕ) : Tendsto (A j) atTop (𝓝 (V j)) :=
    ((tensorHaarBlockL (𝕜 := ℂ) ENNReal.ofReal_ne_top (e j 0) (e j 1)).continuous.tendsto _).comp hU
  have hbound (n : ℕ) : eLpNorm (fun x => ENNReal.lqNorm 2 (fun j =>
      Rd.mixedWeight r (e j) * ‖A j n x‖ₑ)) (ENNReal.ofReal p) ((volume : Measure I).prod volume) ≤ C := by
    have H := tensorHaarBlock_finite_fourierBlocks_weighted_Lp hp hr.le M hM f (K n) B
      (fun j _ => fourierBlockLp_ae _ j f)
    change eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin 2 → ℕ => Rd.mixedWeight r j *
      ‖tensorHaarBlock ENNReal.ofReal_ne_top (j 0) (j 1) (U n) x‖ₑ)) _ _ ≤ C at H
    have he (x : I × I) : ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r (e j) * ‖A j n x‖ₑ) =
        ENNReal.lqNorm 2 (fun j : Fin 2 → ℕ => Rd.mixedWeight r j *
          ‖tensorHaarBlock ENNReal.ofReal_ne_top (j 0) (j 1) (U n) x‖ₑ) :=
      ENNReal.lqNorm_comp_equiv e (fun j => Rd.mixedWeight r j * ‖tensorHaarBlock ENNReal.ofReal_ne_top (j 0) (j 1) (U n) x‖ₑ)
    rw [funext he]
    exact H
  have H := weightedSquare_le_of_coordinatewise_Lp_tendsto
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne' ENNReal.ofReal_ne_top
    (fun j => Rd.mixedWeight r (e j)) (fun j => Rd.mixedWeight_ne_top _ _) A V hA C hbound
  have he (x : I × I) : ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r (e j) * ‖V j x‖ₑ) =
      ENNReal.lqNorm 2 (fun j : Fin 2 → ℕ => Rd.mixedWeight r j *
        ‖tensorHaarBlock ENNReal.ofReal_ne_top (j 0) (j 1) (torusToSquareLp f) x‖ₑ) :=
    ENNReal.lqNorm_comp_equiv e (fun j => Rd.mixedWeight r j * ‖tensorHaarBlock ENNReal.ofReal_ne_top (j 0) (j 1) (torusToSquareLp f) x‖ₑ)
  rw [funext he] at H
  exact H

end
end SparseGridCertificate
