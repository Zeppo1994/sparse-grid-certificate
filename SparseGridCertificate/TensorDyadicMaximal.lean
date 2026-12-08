import SparseGridCertificate.TensorMaximalPower
import SparseGridCertificate.DyadicProbability

open MeasureTheory Set
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

private theorem torusAxisCoordinates_apply {d : ℕ} (i : Fin (d + 1)) (x : X d) :
    torusAxisCoordinates i x = (fun _ => x i, fun j => x (i.succAbove j)) := rfl

private theorem split_dyadicCell_lintegral_le_max {Z : Type*} [MeasurableSpace Z]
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

private theorem lintegral_pi_cellMeasure_le_axesMax {d : ℕ} (is : List (Fin (d + 1))) (hn : is.Nodup)
    (j : Fin (d + 1) → ℕ) (g : X d → ℝ≥0∞) (hg : Measurable g) (x : X d) :
    ∫⁻ z, g z ∂Measure.pi (dyadicPartialCoordinateMeasure is j x) ≤ torusAxesMax is g x := by
  induction is generalizing x with
  | nil =>
    change (∫⁻ z, g z ∂Measure.pi (dyadicPartialCoordinateMeasure [] j x)) ≤ g x
    have he : dyadicPartialCoordinateMeasure [] j x = fun i => Measure.dirac (x i) := by
      funext i; simp [dyadicPartialCoordinateMeasure]
    rw [he, pi_dirac_unitCircle, lintegral_dirac]
  | cons i is ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => UnitAddCircle) i
    let F (y : UnitAddCircle) : X d := E.symm (y, fun a => x (i.succAbove a))
    let μ := dyadicPartialCoordinateMeasure (i :: is) j x
    let ν (y : UnitAddCircle) := dyadicPartialCoordinateMeasure is j (F y)
    have hsplit := (measurePreserving_piFinSuccAbove μ i).symm.lintegral_comp hg
    have hm : μ i = dyadicCellProbability (j i) (x i) := by simp [μ, dyadicPartialCoordinateMeasure]
    change ∫⁻ z, g z ∂Measure.pi μ ≤ torusAxesMax (i :: is) g x
    rw [← hsplit]
    change (∫⁻ z, (g ∘ E.symm) z ∂(μ i).prod (Measure.pi fun k => μ (i.succAbove k))) ≤ _
    rw [lintegral_prod _ (hg.comp E.symm.measurable).aemeasurable, hm]
    apply (lintegral_mono ?_).trans (split_dyadicCell_lintegral_le_max (j i)
      (torusAxesMax is g ∘ (torusAxisCoordinates i).symm)
      ((measurable_torusAxesMax is hg).comp (torusAxisCoordinates i).symm.measurable) (torusAxisCoordinates i x))
    intro y
    have hh := (measurePreserving_piFinSuccAbove (ν y) i).symm.lintegral_comp hg
    have hdi : ν y i = Measure.dirac y := by
      simp [ν, F, E, Fin.insertNthEquiv_apply, dyadicPartialCoordinateMeasure, (List.nodup_cons.mp hn).1]
    have he := dyadicPartialCoordinateMeasure_split (i := i) (is := is) j x y
    change (∫⁻ z, (g ∘ E.symm) z ∂(ν y i).prod (Measure.pi fun k => ν y (i.succAbove k))) = _ at hh
    rw [lintegral_prod _ (hg.comp E.symm.measurable).aemeasurable, hdi, lintegral_dirac, ← he] at hh
    change (∫⁻ u, (g ∘ E.symm) (y, u) ∂Measure.pi (fun k => dyadicPartialCoordinateMeasure (i :: is) j x (i.succAbove k))) ≤
      torusAxesMax is g (F y)
    rw [hh]
    exact ih (List.nodup_cons.mp hn).2 (F y)

/-- The normalized dyadic box mean is bounded by the iterated uncentered
maximal function, in any positive dimension. -/
theorem dyadicTensorCell_mean_le_torusAxesMax {d : ℕ} (j : Fin (d + 1) → ℕ)
    (g : X d → ℝ≥0∞) (hg : Measurable g) (x : X d) :
    let A := Set.pi Set.univ (fun i => torusDyadicCell (j i) (dyadicCellIndex (j i) (x i)))
    (2 : ℝ≥0∞) ^ (∑ i, j i) * ∫⁻ y in A, g y ≤ torusAxesMax (List.finRange (d + 1)) g x := by
  let is := List.finRange (d + 1)
  have he : dyadicPartialCoordinateMeasure is j x = fun i => dyadicCellProbability (j i) (x i) := by
    funext i
    simp [dyadicPartialCoordinateMeasure, is]
  have h := lintegral_pi_cellMeasure_le_axesMax is (List.nodup_finRange _) j g hg x
  rwa [he, pi_dyadicCellProbability, lintegral_smul_measure] at h

end SparseGridCertificate
