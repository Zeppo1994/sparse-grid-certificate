import SparseGridCertificate.HaarAnalysisTensorFiniteSquare
import SparseGridCertificate.HaarAnalysisLpLowerSemi
import SparseGridCertificate.HaarAnalysisTensorTail

open MeasureTheory Filter
open scoped ENNReal TorusHaar Topology
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 600000

/-- The full-dimensional positive-smoothness Haar square estimate for
the manuscript's sharp Fourier mixed Sobolev norm. -/
theorem torusTensorHaarSquare_le_mixedSobolevNorm {d : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 0 < r)
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (hf : mixedSobolevNorm p r f ≠ ∞) (M : ℕ) (hM : 1 < M) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
      ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j f x‖ₑ))
      (ENNReal.ofReal p) volume ≤
      ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ (d + 1) *
       (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ (d + 1)) * mixedSobolevNorm p r f := by
  letI : Infinite (Fin (d + 1) → ℕ) := Infinite.of_injective (fun n _ => n) (fun _ _ h => congrFun h 0)
  obtain ⟨de⟩ := nonempty_denumerable (Fin (d + 1) → ℕ)
  letI : Denumerable (Fin (d + 1) → ℕ) := de
  let e : ℕ ≃ (Fin (d + 1) → ℕ) := (Denumerable.eqv (Fin (d + 1) → ℕ)).symm
  let K (n : ℕ) := (Finset.range n).image e
  let B (j : Fin (d + 1) → ℕ) := fourierBlockLp (ENNReal.ofReal p) j f
  let U (n : ℕ) := ∑ j ∈ K n, B j
  let C := ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ (d + 1) *
       (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ (d + 1)) * mixedSobolevNorm p r f
  have hsum := hasSum_fourierBlockLp (zero_lt_one.trans hp) hr f hf
  have hseq := ((e.hasSum_iff).2 hsum).tendsto_sum_nat
  have hU : Tendsto U atTop (𝓝 f) := by
    have he (n : ℕ) : (∑ i ∈ Finset.range n, B (e i)) = U n := by
      dsimp [U, K]
      symm
      apply Finset.sum_image
      exact e.injective.injOn
    change Tendsto (fun n => ∑ i ∈ Finset.range n, B (e i)) atTop (𝓝 f) at hseq
    simpa only [he] using hseq
  let A (j : ℕ) (n : ℕ) := torusTensorHaarProjection ENNReal.ofReal_ne_top
    (List.finRange (d + 1)) (e j) (U n)
  let V (j : ℕ) := torusTensorHaarProjection ENNReal.ofReal_ne_top
    (List.finRange (d + 1)) (e j) f
  have hA (j : ℕ) : Tendsto (A j) atTop (𝓝 (V j)) :=
    ((torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) (e j)).continuous.tendsto _).comp hU
  have hbound (n : ℕ) : eLpNorm (fun x => ENNReal.lqNorm 2 (fun j =>
      Rd.mixedWeight r (e j) * ‖A j n x‖ₑ)) (ENNReal.ofReal p) volume ≤ C := by
    have H := torusTensorHaarProjection_finite_weighted_Lp hp hr.le M hM f (K n) B
      (fun j _ => fourierBlockLp_ae _ j f)
    change eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
      ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j (U n) x‖ₑ)) _ _ ≤ C at H
    have he (x : UnitAddTorus (Fin (d + 1))) : ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r (e j) * ‖A j n x‖ₑ) =
        ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
          ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j (U n) x‖ₑ) :=
      ENNReal.lqNorm_comp_equiv e (fun j => Rd.mixedWeight r j *
        ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j (U n) x‖ₑ)
    rw [funext he]
    exact H
  have H := weightedSquare_le_of_coordinatewise_Lp_tendsto
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne' ENNReal.ofReal_ne_top
    (fun j => Rd.mixedWeight r (e j)) (fun j => Rd.mixedWeight_ne_top _ _) A V hA C hbound
  have he (x : UnitAddTorus (Fin (d + 1))) : ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r (e j) * ‖V j x‖ₑ) =
      ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
        ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j f x‖ₑ) :=
    ENNReal.lqNorm_comp_equiv e (fun j => Rd.mixedWeight r j *
      ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j f x‖ₑ)
  rw [funext he] at H
  exact H

/-- The all-dimensional weighted Haar constant is finite on the full
positive-smoothness interval. -/
theorem torusTensorHaarSquareConstant_ne_top {d : ℕ} {p r : ℝ} (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    {M : ℕ} (hM : 1 < M) :
    ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ (d + 1) *
      (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ (d + 1)) ≠ ∞ := by
  apply ENNReal.mul_ne_top
  · exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (haarCellMaximalConstant_ne_top hM)
      (ENNReal.almostDiagonalConst_ne_top hr (by linarith)))
  · exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (Torus.periodicFSConst_ne_top (ofReal_one_lt hp) ENNReal.ofReal_ne_top (by norm_num)))

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory
open scoped ENNReal TorusHaar
noncomputable section

/-- The actual hyperbolic Haar projection satisfies the manuscript's
positive-smoothness tail bound in every positive dimension. -/
theorem torusHyperbolicHaarProjection_tail_all_dimensions {d : ℕ} {p r : ℝ} {q : ℝ≥0∞}
    [Fact (1 ≤ ENNReal.ofReal p)] [(ENNReal.ofReal p).HolderConjugate q]
    (hp : 1 < p) (hq1 : 1 < q) (hq : q ≠ ∞) (hr : 0 < r)
    (mp mq : ℕ) (hmp : 0 < mp) (hmq : 0 < mq)
    (hpm : ENNReal.ofReal p ≤ (2 * mp : ℕ)) (hqm : q ≤ (2 * mq : ℕ))
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (hf : mixedSobolevNorm p r f ≠ ∞) (N M : ℕ) (hM : 1 < M) :
    ‖f - torusHyperbolicHaarProjection ENNReal.ofReal_ne_top N f‖ₑ ≤
      ((1 + (torusAxisVectorSquareConstant q mq) ^ (d + 1)) *
        ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ (d + 1) *
         (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ (d + 1))) *
        recoveryDecay r N * mixedSobolevNorm p r f := by
  have h := torusHyperbolicHaarProjection_tail_le_weightedSquare
    (ofReal_one_lt hp) ENNReal.ofReal_ne_top hq1 hq mp mq hmp hmq hpm hqm hr.le N f
  have hS := torusTensorHaarSquare_le_mixedSobolevNorm hp hr f hf M hM
  exact h.trans ((mul_le_mul_right hS _).trans_eq (by ring))

/-- Its constant is finite for all manuscript-admissible smoothnesses. -/
theorem torusHyperbolicHaarTailConstant_ne_top {d : ℕ} {p r : ℝ} {q : ℝ≥0∞}
    (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1) {mq M : ℕ} (hmq : 0 < mq) (hM : 1 < M) :
    ((1 + (torusAxisVectorSquareConstant q mq) ^ (d + 1)) *
      ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ (d + 1) *
       (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ (d + 1))) ≠ ∞ := by
  exact ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.pow_ne_top (torusAxisVectorSquareConstant_ne_top q hmq)⟩)
    (torusTensorHaarSquareConstant_ne_top hp hr hr₁ hM)

end
end SparseGridCertificate
