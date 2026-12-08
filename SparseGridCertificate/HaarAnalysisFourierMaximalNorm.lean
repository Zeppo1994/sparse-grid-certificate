import SparseGridCertificate.HaarAnalysisFourierFiniteSquareMaximal
import SparseGridCertificate.SamplingSquare

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 400000

/-- The iterated ordinary maximal functions of the weighted sharp Fourier
blocks are bounded in the exact mixed Sobolev norm, for every p > 1. -/
theorem fourierBlock_productMaximal_vectorLp_le {p r : ℝ} (hp : 1 < p)
    (f : UnitAddTorus (Fin 2) → ℂ) :
    let μ := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin 2 → ℕ =>
      torusCoordinateMax (torusSecondCoordinateMax (fun t => Rd.mixedWeight r k *
        ‖fourierBlock k f (planarTorusCoordinates.symm t)‖ₑ)) x)) (ENNReal.ofReal p) μ ≤
      (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ 2 * mixedSobolevNorm p r f := by
  let E := planarTorusCoordinates
  let μ := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
  let G (j : Fin 2 → ℕ) (x : CircleTorus × CircleTorus) :=
    Rd.mixedWeight r j * ‖fourierBlock j f (E.symm x)‖ₑ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hF (j : Fin 2 → ℕ) : Measurable (fourierBlock j f) := by
    have hc : Continuous (fourierBlock j f) := by unfold fourierBlock; fun_prop
    exact hc.measurable
  have hG (j : Fin 2 → ℕ) : Measurable (G j) := ((hF j).comp E.symm.measurable).eNorm.const_mul _
  let e : ℕ ≃ (Fin 2 → ℕ) := ((finTwoArrowEquiv ℕ).trans Nat.pairEquiv).symm
  have h := torusTwoCoordinateMax_sequence_bound (p := ENNReal.ofReal p) (q := 2) (ofReal_one_lt hp) ENNReal.ofReal_ne_top
    (show (1 : ℝ≥0∞) < 2 by norm_num) (fun j => G (e j)) (fun j => hG (e j))
  have h₁ (x : CircleTorus × CircleTorus) :
      ENNReal.lqNorm 2 (fun j => torusCoordinateMax (torusSecondCoordinateMax (G (e j))) x) =
      ENNReal.lqNorm 2 (fun j => torusCoordinateMax (torusSecondCoordinateMax (G j)) x) :=
    ENNReal.lqNorm_comp_equiv e (fun j => torusCoordinateMax (torusSecondCoordinateMax (G j)) x)
  have h₂ (x : CircleTorus × CircleTorus) : ENNReal.lqNorm 2 (fun j => G (e j) x) =
      ENNReal.lqNorm 2 (fun j => G j x) := ENNReal.lqNorm_comp_equiv e (fun j => G j x)
  rw [funext h₁, funext h₂] at h
  have hsumF : Measurable (fun x : UnitAddTorus (Fin 2) => ENNReal.lqNorm 2
      (fun j => Rd.mixedWeight r j * ‖fourierBlock j f x‖ₑ)) :=
    measurable_lqNorm_comp (fun j => (hF j).eNorm.const_mul _) 2
  have hnorm : eLpNorm (fun x : CircleTorus × CircleTorus => ENNReal.lqNorm 2 (fun j => G j x))
      (ENNReal.ofReal p) μ = mixedSobolevNorm p r f := by
    change eLpNorm ((fun x : UnitAddTorus (Fin 2) => ENNReal.lqNorm 2
      (fun j => Rd.mixedWeight r j * ‖fourierBlock j f x‖ₑ)) ∘ E.symm) _ _ = _
    rw [eLpNorm_comp_measurePreserving hsumF.aestronglyMeasurable measurePreserving_planarTorusCoordinates.symm,
      ← trigSquareNorm_eq_vectorLp p r hp0 _ hF, trigSquareNorm_fourierBlock]
  change eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => torusCoordinateMax (torusSecondCoordinateMax (G j)) x)) (ENNReal.ofReal p) μ ≤
    (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ 2 *
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => G j x)) (ENNReal.ofReal p) μ at h
  rw [hnorm] at h
  exact h

end
end SparseGridCertificate
