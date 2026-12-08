import SparseGridCertificate.DyadicProbability
import SparseGridCertificate.DyadicTableIntegral
import SparseGridCertificate.SamplingGeometry
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Set
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- The normalized directional dyadic mean in the cell containing the
coordinate of the evaluation point. -/
noncomputable def torusAxisCellAverage {d : ℕ} (i : Fin (d + 1)) (j : ℕ) (g : X d → ℂ) (x : X d) : ℂ :=
  ∫ y, g (Function.update x i y) ∂dyadicCellProbability j (x i)

/-- The product dyadic mean in the listed axes, with all other coordinates
kept fixed. -/
noncomputable def torusPartialCellAverage {d : ℕ} (is : List (Fin (d + 1)))
    (j : Fin (d + 1) → ℕ) (g : X d → ℂ) (x : X d) : ℂ :=
  ∫ y, g y ∂Measure.pi (dyadicPartialCoordinateMeasure is j x)

/-- The normalized product-cell average on an arbitrary-dimensional torus. -/
noncomputable def tensorCellAverage {d : ℕ} (j : Fin d → ℕ) (g : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ⨍ y in Set.pi Set.univ (fun i => torusDyadicCell (j i) (dyadicCellIndex (j i) (x i))), g y

/-- The table of exact normalized cell means of a function. -/
noncomputable def exactTensorDyadicTable {d : ℕ} (j : Fin d → ℕ) (g : UnitAddTorus (Fin d) → ℂ) : DyadicTable j :=
  fun k => tensorCellAverage j g (tensorDyadicNode j k)

theorem dyadicTableFunction_exactTensorDyadicTable {d : ℕ} (j : Fin d → ℕ) (g : UnitAddTorus (Fin d) → ℂ) :
    dyadicTableFunction (exactTensorDyadicTable j g) = tensorCellAverage j g := by
  funext x
  simp only [dyadicTableFunction, exactTensorDyadicTable, tensorCellAverage, tensorDyadicNode, dyadicCellIndex_node]

theorem torusPartialCellAverage_nil {d : ℕ} (j : Fin (d + 1) → ℕ) (g : X d → ℂ) :
    torusPartialCellAverage [] j g = g := by
  funext x
  unfold torusPartialCellAverage
  have he : dyadicPartialCoordinateMeasure [] j x = fun i => Measure.dirac (x i) := by
    funext i; simp [dyadicPartialCoordinateMeasure]
  rw [he, pi_dirac_unitCircle, integral_dirac]

theorem piFinSuccAbove_symm_replace {d : ℕ} (i : Fin (d + 1)) (x : X d) (y : UnitAddCircle) :
    (MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) i).symm (y, fun a => x (i.succAbove a)) =
      Function.update x i y := by
  funext k
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  induction k using i.succAboveCases with
  | x => simp
  | p k => simp [Fin.succAbove_ne]

/-- Averaging over a new coordinate commutes with the already normalized
averages over the other coordinates, by Fubini for the product cell measure. -/
theorem torusPartialCellAverage_cons {d : ℕ} {i : Fin (d + 1)} (is : List (Fin (d + 1)))
    (hi : i ∉ is) (j : Fin (d + 1) → ℕ) (g : X d → ℂ) (hg : Measurable g)
    (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B) :
    torusPartialCellAverage (i :: is) j g = torusAxisCellAverage i (j i) (torusPartialCellAverage is j g) := by
  funext x
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => UnitAddCircle) i
  let F (y : UnitAddCircle) : X d := E.symm (y, fun a => x (i.succAbove a))
  let μ := dyadicPartialCoordinateMeasure (i :: is) j x
  let ν (y : UnitAddCircle) := dyadicPartialCoordinateMeasure is j (F y)
  have hI {ζ : Measure (X d)} [IsFiniteMeasure ζ] : Integrable g ζ :=
    (integrable_const B).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have hsplit := (measurePreserving_piFinSuccAbove μ i).symm.integral_comp' g
  have hm : μ i = dyadicCellProbability (j i) (x i) := by simp [μ, dyadicPartialCoordinateMeasure]
  change ∫ z, g z ∂Measure.pi μ = _
  rw [← hsplit]
  change (∫ z, (g ∘ E.symm) z ∂(μ i).prod (Measure.pi fun k => μ (i.succAbove k))) = _
  have hmp := (measurePreserving_piFinSuccAbove μ i).symm
  have hme : MeasurableEmbedding E.symm := E.symm.measurableEmbedding
  have hInt : Integrable (g ∘ E.symm) ((μ i).prod (Measure.pi fun k => μ (i.succAbove k))) :=
    hmp.integrable_comp_emb hme |>.mpr hI
  rw [integral_prod _ hInt, hm]
  unfold torusAxisCellAverage
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have hh := (measurePreserving_piFinSuccAbove (ν y) i).symm.integral_comp' g
  have hmp' := (measurePreserving_piFinSuccAbove (ν y) i).symm
  have hInt' : Integrable (g ∘ E.symm) ((ν y i).prod (Measure.pi fun k => ν y (i.succAbove k))) :=
    hmp'.integrable_comp_emb hme |>.mpr hI
  have hdi : ν y i = Measure.dirac y := by
    simp [ν, F, E, Fin.insertNthEquiv_apply, dyadicPartialCoordinateMeasure, hi]
  have he := dyadicPartialCoordinateMeasure_split (i := i) (is := is) j x y
  change (∫ z, (g ∘ E.symm) z ∂(ν y i).prod (Measure.pi fun k => ν y (i.succAbove k))) = _ at hh
  rw [integral_prod _ hInt', hdi, integral_dirac, ← he] at hh
  change (∫ z, (g ∘ E.symm) (y, z) ∂Measure.pi (fun k => dyadicPartialCoordinateMeasure (i :: is) j x (i.succAbove k))) = _
  rw [hh]
  exact congrArg (fun w => torusPartialCellAverage is j g w) (piFinSuccAbove_symm_replace i x y)

/-- Averaging over the full list of coordinates gives the precise
normalized Haar average on the dyadic box. -/
theorem torusPartialCellAverage_finRange {d : ℕ} (j : Fin (d + 1) → ℕ) (g : X d → ℂ) :
    torusPartialCellAverage (List.finRange (d + 1)) j g = tensorCellAverage j g := by
  funext x
  unfold torusPartialCellAverage tensorCellAverage
  have he : dyadicPartialCoordinateMeasure (List.finRange (d + 1)) j x = fun i => dyadicCellProbability (j i) (x i) := by
    funext i; simp [dyadicPartialCoordinateMeasure]
  rw [he, pi_dyadicCellProbability, integral_smul_measure, setAverage_eq, measureReal_def,
    volume_tensorDyadicCell, ENNReal.toReal_inv, inv_inv]

end SparseGridCertificate
