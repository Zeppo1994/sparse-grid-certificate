import SparseGridCertificate.ProductPeetreVector
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- Split out an arbitrary coordinate of a finite-dimensional unit torus. -/
noncomputable def torusAxisCoordinates {d : ℕ} (i : Fin (d + 1)) :
    UnitAddTorus (Fin (d + 1)) ≃ᵐ CircleTorus × UnitAddTorus (Fin d) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => UnitAddCircle) i).trans
    ((MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm.prodCongr (MeasurableEquiv.refl _))

theorem measurePreserving_torusAxisCoordinates {d : ℕ} (i : Fin (d + 1)) :
    MeasurePreserving (torusAxisCoordinates i) volume
      ((volume : Measure CircleTorus).prod (volume : Measure (UnitAddTorus (Fin d)))) := by
  have h₁ := measurePreserving_funUnique (volume : Measure UnitAddCircle) (Fin 1)
  have h₂ := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure UnitAddCircle)) i
  exact (h₁.symm.prod (MeasurePreserving.id (volume : Measure (UnitAddTorus (Fin d))))).comp h₂

/-- Directional maximal function on the genuine multivariate torus. -/
noncomputable def torusAxisMax {d : ℕ} (i : Fin (d + 1)) (g : UnitAddTorus (Fin (d + 1)) → ℝ≥0∞) :
    UnitAddTorus (Fin (d + 1)) → ℝ≥0∞ :=
  let E := torusAxisCoordinates i
  torusCoordinateMax (g ∘ E.symm) ∘ E

theorem measurable_torusAxisMax {d : ℕ} (i : Fin (d + 1))
    {g : UnitAddTorus (Fin (d + 1)) → ℝ≥0∞} (hg : Measurable g) : Measurable (torusAxisMax i g) :=
  (measurable_torusCoordinateMax (hg.comp (torusAxisCoordinates i).symm.measurable)).comp
    (torusAxisCoordinates i).measurable

/-- Dimension-independent Fefferman–Stein bound for each coordinate of a
multivariate torus. -/
theorem torusAxisMax_sequence_bound {d : ℕ} (i : Fin (d + 1))
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q)
    (g : ℕ → UnitAddTorus (Fin (d + 1)) → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    eLpNorm (fun x => ENNReal.lqNorm q (fun j => torusAxisMax i (g j) x)) p volume ≤
      (2 * Torus.periodicFSConst (Fin 1) p q) *
        eLpNorm (fun x => ENNReal.lqNorm q (fun j => g j x)) p volume := by
  let E := torusAxisCoordinates i
  let μ := (volume : Measure CircleTorus).prod (volume : Measure (UnitAddTorus (Fin d)))
  let G (j : ℕ) := g j ∘ E.symm
  have hG (j : ℕ) : Measurable (G j) := (hg j).comp E.symm.measurable
  have hE : MeasurePreserving E (volume : Measure (UnitAddTorus (Fin (d + 1)))) μ :=
    measurePreserving_torusAxisCoordinates i
  have h₁ : Measurable (fun x : CircleTorus × UnitAddTorus (Fin d) =>
      ENNReal.lqNorm q (fun j => torusCoordinateMax (G j) x)) :=
    measurable_lqNorm_comp (fun j => measurable_torusCoordinateMax (hG j)) q
  have h₂ : Measurable (fun x : UnitAddTorus (Fin (d + 1)) => ENNReal.lqNorm q (fun j => g j x)) :=
    measurable_lqNorm_comp hg q
  change eLpNorm ((fun x => ENNReal.lqNorm q (fun j => torusCoordinateMax (G j) x)) ∘ E) p volume ≤ _
  rw [eLpNorm_comp_measurePreserving h₁.aestronglyMeasurable hE,
    ← eLpNorm_comp_measurePreserving h₂.aestronglyMeasurable hE.symm]
  exact torusCoordinateMax_sequence_bound (η := (volume : Measure (UnitAddTorus (Fin d)))) hp1 hp hq1 G hG

/-- A list of directional maximal operators, with the last direction
applied first. -/
noncomputable def torusAxesMax {d : ℕ} (is : List (Fin (d + 1)))
    (g : UnitAddTorus (Fin (d + 1)) → ℝ≥0∞) : UnitAddTorus (Fin (d + 1)) → ℝ≥0∞ :=
  is.foldr torusAxisMax g

theorem measurable_torusAxesMax {d : ℕ} (is : List (Fin (d + 1)))
    {g : UnitAddTorus (Fin (d + 1)) → ℝ≥0∞} (hg : Measurable g) : Measurable (torusAxesMax is g) := by
  induction is with
  | nil => exact hg
  | cons i is ih => exact measurable_torusAxisMax i ih

/-- Iterating the coordinatewise vector estimate costs one copy of the
one-dimensional periodic constant per coordinate. -/
theorem torusAxesMax_sequence_bound {d : ℕ} (is : List (Fin (d + 1)))
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q)
    (g : ℕ → UnitAddTorus (Fin (d + 1)) → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    eLpNorm (fun x => ENNReal.lqNorm q (fun j => torusAxesMax is (g j) x)) p volume ≤
      (2 * Torus.periodicFSConst (Fin 1) p q) ^ is.length *
        eLpNorm (fun x => ENNReal.lqNorm q (fun j => g j x)) p volume := by
  induction is with
  | nil => simp [torusAxesMax]
  | cons i is ih =>
    have h := torusAxisMax_sequence_bound i hp1 hp hq1 (fun j => torusAxesMax is (g j))
      (fun j => measurable_torusAxesMax is (hg j))
    refine h.trans ((mul_le_mul_right ih _).trans_eq ?_)
    rw [List.length_cons, pow_succ']
    ac_rfl

end SparseGridCertificate
