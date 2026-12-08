import SparseGridCertificate.DyadicCellMeasure
import SparseGridCertificate.SamplingProductPeetre

open MeasureTheory Set
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev PairTorus := CircleTorus × CircleTorus

private theorem measurePreserving_lineEval : MeasurePreserving (fun x : Line => x 0) :=
  (measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)).comp (PiLp.volume_preserving_ofLp (Fin 1))

private theorem line_preimage_cell_ae (j : ℕ) (k : Fin (2 ^ j)) :
    ((Torus.quotientProj ⁻¹' (fun t : CircleTorus => t 0) ⁻¹' torusDyadicCell j k) ∩
        Torus.periodBox (0 : Fin 1 → ℝ)) =ᵐ[(volume : Measure Line)]
      lineInterval ((k.val : ℝ) / 2 ^ j) (((k.val : ℝ) + 1) / 2 ^ j) := by
  let a := (k.val : ℝ) / 2 ^ j
  let b := ((k.val : ℝ) + 1) / 2 ^ j
  have h₀ : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := Measure.ae_ne _ _
  have h₁ : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := Measure.ae_ne _ _
  have ha : ∀ᵐ x : ℝ ∂volume, x ≠ a := Measure.ae_ne _ _
  have h₀' := measurePreserving_lineEval.quasiMeasurePreserving.ae h₀
  have h₁' := measurePreserving_lineEval.quasiMeasurePreserving.ae h₁
  have ha' := measurePreserving_lineEval.quasiMeasurePreserving.ae ha
  filter_upwards [h₀', h₁', ha'] with x hx₀ hx₁ hxa
  have hEq : x 0 ∈ Ioc (0 : ℝ) 1 ↔ x 0 ∈ Ico (0 : ℝ) 1 := by
    constructor
    · intro hx; exact ⟨hx.1.le, hx.2.lt_of_ne hx₁⟩
    · intro hx; exact ⟨hx.1.lt_of_ne hx₀.symm, hx.2.le⟩
  have hp : x ∈ Torus.periodBox (0 : Fin 1 → ℝ) ↔ x 0 ∈ Ioc (0 : ℝ) 1 := by
    simp [Torus.periodBox, Fin.forall_fin_one]
  change (((x 0 : ℝ) : UnitAddCircle) ∈ torusDyadicCell j k ∧ x ∈ Torus.periodBox (0 : Fin 1 → ℝ)) ↔
    x 0 ∈ Ioo a b
  rw [hp, hEq]
  change x 0 ∈ (((↑) : ℝ → UnitAddCircle) ⁻¹' torusDyadicCell j k) ∩ Ico 0 1 ↔ _
  rw [torusDyadicCell_preimage_inter]
  change x 0 ∈ Ico a b ↔ x 0 ∈ Ioo a b
  exact ⟨fun h => ⟨h.1.lt_of_ne hxa.symm, h.2⟩, fun h => ⟨h.1.le, h.2⟩⟩

private theorem lintegral_dyadicCircleCell_eq_line (j : ℕ) (k : Fin (2 ^ j))
    (g : CircleTorus → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y in (fun t : CircleTorus => t 0) ⁻¹' torusDyadicCell j k, g y) =
      ∫⁻ y in lineInterval ((k.val : ℝ) / 2 ^ j) (((k.val : ℝ) + 1) / 2 ^ j), g (Torus.quotientProj y) := by
  let c := (fun t : CircleTorus => t 0) ⁻¹' torusDyadicCell j k
  have hm : MeasurableSet c := (measurableSet_torusDyadicCell _ _).preimage (measurable_pi_apply 0)
  have hp := (Torus.measurePreserving_quotientProj_periodBox (0 : Fin 1 → ℝ)).restrict_preimage hm
  rw [← hp.lintegral_comp hg, Measure.restrict_restrict (hp.measurable hm)]
  exact setLIntegral_congr (line_preimage_cell_ae j k)

/-- The noncentered maximal function dominates the mean of the dyadic
cell containing the evaluation point, including points on dyadic boundaries. -/
theorem dyadicCircleCell_mean_le_torusCoordinateMax {Z : Type*} [MeasurableSpace Z]
    (j : ℕ) (g : CircleTorus × Z → ℝ≥0∞) (hg : Measurable g) (x : CircleTorus × Z) :
    (2 : ℝ≥0∞) ^ j * ∫⁻ y in (fun t : CircleTorus => t 0) ⁻¹'
      torusDyadicCell j (dyadicCellIndex j (x.1 0)), g (y, x.2) ≤ torusCoordinateMax g x := by
  let k := dyadicCellIndex j (x.1 0)
  let a := (k.val : ℝ) / 2 ^ j
  let b := ((k.val : ℝ) + 1) / 2 ^ j
  let z := torusCoordinateLift x.1
  have hz : z 0 ∈ Ico (0 : ℝ) 1 := by
    change (AddCircle.equivIco (1 : ℝ) 0 (x.1 0) : ℝ) ∈ Ico (0 : ℝ) 1
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (x.1 0)).property
  have hcell : ((z 0 : ℝ) : UnitAddCircle) ∈ torusDyadicCell j k := by
    change (Torus.quotientProj z) 0 ∈ torusDyadicCell j k
    rw [quotientProj_torusCoordinateLift]
    rfl
  have hz' : z 0 ∈ Ico a b := by
    change z 0 ∈ Ico ((k.val : ℝ) / 2 ^ j) (((k.val : ℝ) + 1) / 2 ^ j)
    rw [← torusDyadicCell_preimage_inter]
    exact ⟨hcell, hz⟩
  have hl : b - a = ((2 : ℝ) ^ j)⁻¹ := by
    dsimp [a, b]
    rw [← sub_div]
    simp
  have he := lintegral_dyadicCircleCell_eq_line j k (fun y => g (y, x.2)) (hg.comp measurable_prodMk_right)
  change (2 : ℝ≥0∞) ^ j * ∫⁻ y in (fun t : CircleTorus => t 0) ⁻¹' torusDyadicCell j k,
    g (y, x.2) ≤ _
  rw [he]
  have h := line_interval_average_le_rationalMax (fun y => g (Torus.quotientProj y, x.2)) z
    (a := a) (b := b) (sub_pos.mp (by rw [hl]; positivity)) hz'.1 hz'.2.le
  rw [hl, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, inv_inv] at h
  exact h

/-- Strong maximal domination of the two-dimensional normalized dyadic
cell integral on the product torus. -/
theorem dyadicProductCell_mean_le_torusTwoCoordinateMax (j : Fin 2 → ℕ)
    (g : PairTorus → ℝ≥0∞) (hg : Measurable g) (x : PairTorus) :
    let μ := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
    let A := (fun t : CircleTorus => t 0) ⁻¹' torusDyadicCell (j 0) (dyadicCellIndex (j 0) (x.1 0))
    let B := (fun t : CircleTorus => t 0) ⁻¹' torusDyadicCell (j 1) (dyadicCellIndex (j 1) (x.2 0))
    (2 : ℝ≥0∞) ^ (∑ i, j i) * ∫⁻ y in A ×ˢ B, g y ∂μ ≤
      torusCoordinateMax (torusSecondCoordinateMax g) x := by
  dsimp only
  rw [Fin.sum_univ_two, pow_add, ← Measure.prod_restrict, lintegral_prod _ hg.aemeasurable]
  rw [mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  have h (y : CircleTorus) := dyadicCircleCell_mean_le_torusCoordinateMax (j 1) (g ∘ Prod.swap)
    (hg.comp measurable_swap) (x.2, y)
  refine (mul_le_mul_right (lintegral_mono h) _).trans ?_
  exact dyadicCircleCell_mean_le_torusCoordinateMax (j 0) _ (measurable_torusSecondCoordinateMax hg) x

private theorem rationalIntervalMax_le_const (g : Line → ℝ≥0∞) (x : Line) {B : ℝ≥0∞}
    (hB : ∀ y, g y ≤ B) : rationalIntervalMax g x ≤ B := by
  unfold rationalIntervalMax
  refine iSup₂_le fun a b => ?_
  by_cases hx : x ∈ lineInterval (a : ℝ) b
  · have hpos : 0 < (b : ℝ) - a := sub_pos.mpr (hx.1.trans hx.2)
    rw [Set.indicator_of_mem hx]
    calc
      _ ≤ (ENNReal.ofReal ((b : ℝ) - a))⁻¹ * ∫⁻ y in lineInterval (a : ℝ) b, B :=
        mul_le_mul_right (lintegral_mono hB) _
      _ = B := by
        rw [setLIntegral_const, volume_lineInterval, mul_comm B, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

theorem torusCoordinateMax_le_const {Z : Type*} (g : CircleTorus × Z → ℝ≥0∞) (x : CircleTorus × Z)
    {B : ℝ≥0∞} (hB : ∀ y, g y ≤ B) : torusCoordinateMax g x ≤ B :=
  rationalIntervalMax_le_const _ _ (fun y => hB (Torus.quotientProj y, x.2))

theorem torusTwoCoordinateMax_le_const (g : PairTorus → ℝ≥0∞) (x : PairTorus)
    {B : ℝ≥0∞} (hB : ∀ y, g y ≤ B) : torusCoordinateMax (torusSecondCoordinateMax g) x ≤ B :=
  torusCoordinateMax_le_const _ _ fun y => torusCoordinateMax_le_const _ _ (fun z => hB z.swap)

/-- The noncentered product maximal function dominates the normalized tensor
cell integral on the actual planar torus. -/
theorem dyadicTensorCell_mean_le_torusTwoCoordinateMax (j : Fin 2 → ℕ)
    (g : UnitAddTorus (Fin 2) → ℝ≥0∞) (hg : Measurable g) (x : UnitAddTorus (Fin 2)) :
    let A := Set.pi Set.univ (fun i => torusDyadicCell (j i) (dyadicCellIndex (j i) (x i)))
    (2 : ℝ≥0∞) ^ (∑ i, j i) * ∫⁻ y in A, g y ≤
      torusCoordinateMax (torusSecondCoordinateMax (g ∘ planarTorusCoordinates.symm))
        (planarTorusCoordinates x) := by
  let E := planarTorusCoordinates
  let μ := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
  let A := Set.pi Set.univ (fun i => torusDyadicCell (j i) (dyadicCellIndex (j i) (x i)))
  let B := ((fun t : CircleTorus => t 0) ⁻¹' torusDyadicCell (j 0) (dyadicCellIndex (j 0) (x 0))) ×ˢ
    ((fun t : CircleTorus => t 0) ⁻¹' torusDyadicCell (j 1) (dyadicCellIndex (j 1) (x 1)))
  have hB : MeasurableSet B := ((measurableSet_torusDyadicCell _ _).preimage (measurable_pi_apply 0)).prod
    ((measurableSet_torusDyadicCell _ _).preimage (measurable_pi_apply 0))
  have hpre : E ⁻¹' B = A := by
    ext y
    simp [E, A, B, Set.mem_pi, Fin.forall_fin_two, planarTorusCoordinates_apply]
  have hE : MeasurePreserving E (volume : Measure (UnitAddTorus (Fin 2))) μ :=
    measurePreserving_planarTorusCoordinates
  have h := (hE.restrict_preimage hB).lintegral_comp (hg.comp E.symm.measurable)
  rw [hpre] at h
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at h
  change (2 : ℝ≥0∞) ^ (∑ i, j i) * ∫⁻ y in A, g y ≤ _
  rw [h]
  exact dyadicProductCell_mean_le_torusTwoCoordinateMax j (g ∘ E.symm) (hg.comp E.symm.measurable) (E x)

end SparseGridCertificate
