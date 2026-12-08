import SparseGridCertificate.HaarAnalysisCellBand
import SparseGridCertificate.TensorDyadicMaximal

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- A circle-coordinate dyadic cell mean of a measurable nonnegative
function is dominated by the directional maximal function. -/
theorem dyadicCircleCell_lintegral_le_torusCoordinateMax {Z : Type*} [MeasurableSpace Z]
    (j : ℕ) (g : CircleTorus × Z → ℝ≥0∞) (hg : Measurable g) (x : CircleTorus × Z) :
    (∫⁻ y : UnitAddCircle, g ((fun _ => y), x.2) ∂dyadicCellProbability j (x.1 0)) ≤
      torusCoordinateMax g x := by
  let E := MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
  have he : MeasurePreserving E (volume : Measure CircleTorus) (volume : Measure UnitAddCircle) :=
    measurePreserving_funUnique (volume : Measure UnitAddCircle) (Fin 1)
  have h := (he.restrict_preimage (measurableSet_torusDyadicCell j (dyadicCellIndex j (x.1 0)))).lintegral_comp
    (f := fun y : UnitAddCircle => g ((fun _ => y), x.2))
    (hg.comp ((measurable_pi_iff.mpr fun _ => measurable_id).prodMk measurable_const))
  have hcomp (t : CircleTorus) : ((fun _ : Fin 1 => E t) : CircleTorus) = t := by
    funext a
    fin_cases a
    rfl
  simp only [hcomp] at h
  rw [dyadicCellProbability, lintegral_smul_measure, ← h]
  exact dyadicCircleCell_mean_le_torusCoordinateMax j g hg x

/-- The norm of an actual torus Haar cell average is bounded by the
one-coordinate maximal function, without any bandwidth growth. -/
theorem enorm_torusCellAverage_le_torusCoordinateMax {Z : Type*} [MeasurableSpace Z]
    (j : ℕ) (g : CircleTorus × Z → ℂ) (hg : Measurable g) (x : CircleTorus × Z) :
    ‖torusCellAverage j (fun y => g (fun _ => y, x.2)) (x.1 0)‖ₑ ≤
      torusCoordinateMax (fun z => ‖g z‖ₑ) x := by
  have he : torusCellAverage j (fun y => g (fun _ => y, x.2)) (x.1 0) =
      ∫ y, g (fun _ => y, x.2) ∂dyadicCellProbability j (x.1 0) := by
    unfold torusCellAverage dyadicCellProbability
    simp only [integral_smul_measure, setAverage_eq, measureReal_def,
      volume_torusDyadicCell, ENNReal.toReal_inv, inv_inv]
  rw [he]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (dyadicCircleCell_lintegral_le_torusCoordinateMax j (fun z => ‖g z‖ₑ) hg.eNorm x)

/-- Any positive Haar cell block is bounded by twice the directional maximal
function, independently of the input bandwidth and the Haar level. -/
theorem enorm_torusHaarCellValue_le_torusCoordinateMax {Z : Type*} [MeasurableSpace Z]
    (j : ℕ) (g : CircleTorus × Z → ℂ) (hg : Measurable g) (x : CircleTorus × Z) :
    ‖torusHaarCellValue j (fun t => g (t, x.2)) x.1‖ₑ ≤
      2 * torusCoordinateMax (fun z => ‖g z‖ₑ) x := by
  cases j with
  | zero =>
    have h := enorm_torusCellAverage_le_torusCoordinateMax 0 g hg x
    exact h.trans (by simpa using mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 2 by norm_num) _)
  | succ j =>
    have h1 := enorm_torusCellAverage_le_torusCoordinateMax (j + 1) g hg x
    have h0 := enorm_torusCellAverage_le_torusCoordinateMax j g hg x
    change ‖torusCellAverage (j + 1) (fun y => g (fun _ => y, x.2)) (x.1 0) -
      torusCellAverage j (fun y => g (fun _ => y, x.2)) (x.1 0)‖ₑ ≤ _
    exact eNorm_sub_le.trans ((add_le_add h1 h0).trans_eq (by rw [two_mul]))

end
end SparseGridCertificate
