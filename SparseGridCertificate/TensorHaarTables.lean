import SparseGridCertificate.TensorCellTables
import SparseGridCertificate.HaarAnalysisAxis
import SparseGridCertificate.TensorOperatorSum
import SparseGridCertificate.TensorResidualPartition

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem torusAxisCoordinates_symm_replace (i : Fin (d + 1)) (x : X d) (y : UnitAddCircle) :
    (torusAxisCoordinates i).symm (fun _ => y, (torusAxisCoordinates i x).2) = Function.update x i y :=
  piFinSuccAbove_symm_replace i x y

private theorem torusAxisCellAverage_eq_section (i : Fin (d + 1)) (j : ℕ) (g : X d → ℂ) (x : X d) :
    torusAxisCellAverage i j g x =
      torusCellAverage j (fun y => g ((torusAxisCoordinates i).symm (fun _ => y, (torusAxisCoordinates i x).2))) (x i) := by
  unfold torusAxisCellAverage torusCellAverage dyadicCellProbability
  simp only [torusAxisCoordinates_symm_replace, integral_smul_measure, setAverage_eq, measureReal_def,
    volume_torusDyadicCell, ENNReal.toReal_inv, inv_inv]

/-- The actual Lp directional dyadic projection agrees with the pointwise
normalized directional average of any representative whose mean is measurable. -/
theorem torusAxisDyadicAverage_ae_cellAverage (hp : p ≠ ∞) (i : Fin (d + 1)) (j : ℕ)
    (f : H d p) {g : X d → ℂ} (hfg : f =ᵐ[volume] g)
    (hg : AEStronglyMeasurable (torusAxisCellAverage i j g) volume) :
    torusAxisDyadicAverage hp i j f =ᵐ[volume] torusAxisCellAverage i j g := by
  let E := torusAxisCoordinates i
  let G := torusAxisDyadicAverage hp i j f
  let A := torusAxisCellAverage i j g
  let F : UnitAddTorus (Fin d) × CircleTorus → X d := E.symm ∘ Prod.swap
  have hF : MeasurePreserving F ((volume : Measure (UnitAddTorus (Fin d))).prod (volume : Measure CircleTorus))
      (volume : Measure (X d)) :=
    (measurePreserving_torusAxisCoordinates i).symm.comp Measure.measurePreserving_swap
  have hS := torusAxisDyadicAverage_ae_ae_cellMean_of_ae hp i j f hfg
  have hsec : ∀ᵐ r ∂(volume : Measure (UnitAddTorus (Fin d))), ∀ᵐ t ∂(volume : Measure CircleTorus),
      (⇑G ∘ F) (r, t) = (A ∘ F) (r, t) := by
    filter_upwards [hS] with r hr
    filter_upwards [hr] with t ht
    have he := torusAxisCellAverage_eq_section i j g (E.symm (t, r))
    change A (E.symm (t, r)) = _ at he
    rw [show (torusAxisCoordinates i (E.symm (t, r))).2 = r by simp [E]] at he
    have hi : E.symm (t, r) i = t 0 := congrArg (fun q : CircleTorus × UnitAddTorus (Fin d) => q.1 0)
      (E.apply_symm_apply (t, r))
    rw [hi] at he
    exact ht.trans he.symm
  have h := ae_eq_prod_of_ae_ae ((Lp.aestronglyMeasurable G).comp_quasiMeasurePreserving hF.quasiMeasurePreserving)
    (hg.comp_quasiMeasurePreserving hF.quasiMeasurePreserving) hsec
  let W : X d → UnitAddTorus (Fin d) × CircleTorus := Prod.swap ∘ E
  have hW : MeasurePreserving W (volume : Measure (X d))
      ((volume : Measure (UnitAddTorus (Fin d))).prod (volume : Measure CircleTorus)) :=
    Measure.measurePreserving_swap.comp (measurePreserving_torusAxisCoordinates i)
  have he := hW.quasiMeasurePreserving.ae_eq_comp h
  simpa only [Function.comp_def, W, F, G, A, Prod.swap_swap, MeasurableEquiv.symm_apply_apply] using he

/-- Compose exact dyadic averages along the listed coordinate axes. -/
noncomputable def torusTensorAverageProjection (hp : p ≠ ∞) (is : List (Fin (d + 1)))
    (j : Fin (d + 1) → ℕ) : H d p →L[ℂ] H d p :=
  is.foldr (fun i A => (torusAxisDyadicAverage hp i (j i)).comp A) (ContinuousLinearMap.id ℂ _)

/-- The composed Lp averaging projection agrees with the exact partial
cell means of an arbitrary finite table on the finer grid. -/
theorem torusTensorAverageProjection_stepTable (hp : p ≠ ∞) (is : List (Fin (d + 1))) (his : is.Nodup)
    (j v : Fin (d + 1) → ℕ) (hj : ∀ i ∈ is, j i ≤ v i) (a : DyadicTable v) :
    torusTensorAverageProjection hp is j (dyadicTableLp a p) =ᵐ[volume]
      torusPartialCellAverage is j (dyadicTableFunction a) := by
  induction is with
  | nil =>
    rw [torusPartialCellAverage_nil]
    exact dyadicTableLp_ae_eq a p
  | cons i is ih =>
    let A := dyadicTableLp a p
    let g := dyadicTableFunction a
    let B := ∑ k : DyadicIndex v, ‖a k‖
    have hb (x : X d) : ‖g x‖ ≤ B :=
      Finset.single_le_sum (f := fun k : DyadicIndex v => ‖a k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    have htail : ∀ i ∈ is, j i ≤ v i := fun k hk => hj k (List.mem_cons_of_mem _ hk)
    have h := torusPartialCellAverage_cons is (List.nodup_cons.mp his).1 j g (measurable_dyadicTableFunction a) B hb
    have hm := memLp_torusPartialCellAverage_stepTable (i :: is) j v hj a p
    rw [h] at hm
    change torusAxisDyadicAverage hp i (j i) (torusTensorAverageProjection hp is j A) =ᵐ[volume]
      torusPartialCellAverage (i :: is) j g
    rw [h]
    exact torusAxisDyadicAverage_ae_cellAverage hp i (j i) _ (ih (List.nodup_cons.mp his).2 htail)
      hm.aestronglyMeasurable

/-- When all axes are used, the Lp operator is the normalized box mean. -/
theorem torusTensorAverageProjection_table_eq_box (hp : p ≠ ∞) (j v : Fin (d + 1) → ℕ)
    (hj : ∀ i, j i ≤ v i) (a : DyadicTable v) :
    torusTensorAverageProjection hp (List.finRange (d + 1)) j (dyadicTableLp a p) =ᵐ[volume]
      tensorCellAverage j (dyadicTableFunction a) := by
  rw [← torusPartialCellAverage_finRange]
  exact torusTensorAverageProjection_stepTable hp _ (List.nodup_finRange _) j v (fun i _ => hj i) a

theorem sum_range_torusAxisHaarProjection (hp : p ≠ ∞) (i : Fin (d + 1)) (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), torusAxisHaarProjection hp i k = torusAxisDyadicAverage hp i j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ih, torusAxisHaarProjection_succ]; abel

/-- The complete rectangular Haar expansion of a table stops at the
coordinatewise levels of the table. -/
theorem sum_torusTensorHaarProjection_table (hp : p ≠ ∞) (v : Fin (d + 1) → ℕ) (a : DyadicTable v) :
    ∑ u ∈ tensorHaarLevelsBelow v, torusTensorHaarProjection hp (List.finRange (d + 1)) u (dyadicTableLp a p) =
      dyadicTableLp a p := by
  let A (i : Fin (d + 1)) (u : ℕ) : H d p →+ H d p := (torusAxisHaarProjection hp i u).toLinearMap.toAddMonoidHom
  have he (u : Fin (d + 1) → ℕ) (x : H d p) :
      Fin.foldr (d + 1) (fun i z => A i (u i) z) x = torusTensorHaarProjection hp (List.finRange (d + 1)) u x := by
    rw [Fin.foldr_eq_finRange_foldr]
    generalize List.finRange (d + 1) = is
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [torusTensorHaarProjection, List.foldr_cons, ContinuousLinearMap.comp_apply]
      exact congrArg (A i (u i)) ih
  have hsum (i : Fin (d + 1)) (x : H d p) : ∑ k ∈ Finset.range (v i + 1), A i k x = torusAxisDyadicAverage hp i (v i) x := by
    rw [← sum_range_torusAxisHaarProjection hp i (v i), sum_apply]
    rfl
  have h := sum_fin_foldr_addHom (fun i : Fin (d + 1) => Finset.range (v i + 1)) A (dyadicTableLp a p)
  simp_rw [he, hsum, Fin.foldr_eq_finRange_foldr] at h
  have hEq : torusTensorAverageProjection hp (List.finRange (d + 1)) v (dyadicTableLp a p) =
    (List.finRange (d + 1)).foldr (fun i z => torusAxisDyadicAverage hp i (v i) z) (dyadicTableLp a p) := by
    generalize List.finRange (d + 1) = is
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [torusTensorAverageProjection, List.foldr_cons, ContinuousLinearMap.comp_apply]
      exact congrArg (torusAxisDyadicAverage hp i (v i)) ih
  change (∑ u ∈ tensorHaarLevelsBelow v, torusTensorHaarProjection hp (List.finRange (d + 1)) u (dyadicTableLp a p)) = _ at h
  rw [h, ← hEq]
  apply Lp.ext
  have ht := torusTensorAverageProjection_table_eq_box hp v v (fun _ => le_rfl) a
  have hself : averageDyadicTable v a = dyadicTableFunction a := funext (averageDyadicTable_self a)
  rw [tensorCellAverage_stepTable v v (fun _ => le_rfl) a, hself] at ht
  exact ht.trans (dyadicTableLp_ae_eq a p).symm

end SparseGridCertificate
