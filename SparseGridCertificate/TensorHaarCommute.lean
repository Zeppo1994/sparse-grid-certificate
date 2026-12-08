import SparseGridCertificate.TensorHaarTables
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

/-- The pointwise axis average is measurable: one of finitely many fixed
cell measures is chosen by a measurable dyadic cell index. -/
theorem measurable_torusAxisCellAverage {d : ℕ} (i : Fin (d + 1)) (j : ℕ) {g : X d → ℂ}
    (hg : Measurable g) : Measurable (torusAxisCellAverage i j g) := by
  let cell (k : Fin (2 ^ j)) := (fun x : X d => x i) ⁻¹' torusDyadicCell j k
  let μ (k : Fin (2 ^ j)) : Measure UnitAddCircle :=
    (2 : ℝ≥0∞) ^ j • (volume : Measure UnitAddCircle).restrict (torusDyadicCell j k)
  let U (k : Fin (2 ^ j)) (x : X d) := ∫ y, g (Function.update x i y) ∂μ k
  have hcell (k : Fin (2 ^ j)) : MeasurableSet (cell k) :=
    (measurableSet_torusDyadicCell j k).preimage (measurable_pi_apply i)
  have hμ (k : Fin (2 ^ j)) : SFinite (μ k) := by
    unfold μ
    letI : IsFiniteMeasure ((2 : ℝ≥0∞) ^ j • (volume : Measure UnitAddCircle).restrict (torusDyadicCell j k)) :=
      ⟨calc
        _ = 1 := by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, volume_torusDyadicCell,
          ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
        _ < ∞ := ENNReal.one_lt_top⟩
    infer_instance
  have hU (k : Fin (2 ^ j)) : Measurable (U k) := by
    letI := hμ k
    exact ((hg.comp (measurable_update' (a := i))).stronglyMeasurable.integral_prod_right' (ν := μ k)).measurable
  have he : torusAxisCellAverage i j g = fun x => ∑ k : Fin (2 ^ j), (cell k).indicator (U k) x := by
    funext x
    let k := dyadicCellIndex j (x i)
    symm
    rw [Finset.sum_eq_single k]
    · have h : x ∈ cell k := rfl
      rw [Set.indicator_of_mem h]
      rfl
    · intro l _ hl
      refine Set.indicator_of_notMem (fun hx => hl ?_) _
      apply Fin.ext
      exact hx.symm
    · simp
  rw [he]
  exact Finset.measurable_sum _ fun k _ => (hU k).indicator (hcell k)

private theorem norm_torusAxisCellAverage_le_of_bound {d : ℕ} (i : Fin (d + 1)) (j : ℕ) {g : X d → ℂ}
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (x : X d) : ‖torusAxisCellAverage i j g x‖ ≤ B := by
  unfold torusAxisCellAverage
  let μ := dyadicCellProbability j (x i)
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall fun y => hB (Function.update x i y)))

private theorem torusAxisCellAverage_commute {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j) (l k : ℕ)
    {g : X d → ℂ} (hg : Measurable g) (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B) :
    torusAxisCellAverage i l (torusAxisCellAverage j k g) = torusAxisCellAverage j k (torusAxisCellAverage i l g) := by
  let v : Fin (d + 1) → ℕ := Function.update (fun _ => k) i l
  have hi : v i = l := Function.update_self _ _ _
  have hj : v j = k := Function.update_of_ne hij.symm _ _
  have h₀ (a : Fin (d + 1)) : torusPartialCellAverage [a] v g = torusAxisCellAverage a (v a) g := by
    rw [torusPartialCellAverage_cons [] (by simp) v g hg B hB, torusPartialCellAverage_nil]
  rw [← hi, ← hj, ← h₀ i, ← h₀ j, ← torusPartialCellAverage_cons [j] (by simp [hij]) v g hg B hB,
    ← torusPartialCellAverage_cons [i] (by simp [hij.symm]) v g hg B hB]
  funext x
  have he : dyadicPartialCoordinateMeasure [i, j] v x = dyadicPartialCoordinateMeasure [j, i] v x := by
    funext a
    have hmem : a ∈ [i, j] ↔ a ∈ [j, i] := by simp [or_comm]
    simp [dyadicPartialCoordinateMeasure, hmem]
  unfold torusPartialCellAverage
  rw [he]

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- True Lp dyadic projections in distinct coordinates commute. The
identity follows from Fubini on continuous inputs and extends by density. -/
theorem torusAxisDyadicAverage_commute (hp : p ≠ ∞) {i j : Fin (d + 1)} (hij : i ≠ j) (l k : ℕ) :
    (torusAxisDyadicAverage hp i l).comp (torusAxisDyadicAverage hp j k) =
      (torusAxisDyadicAverage hp j k).comp (torusAxisDyadicAverage hp i l) := by
  let A := torusAxisDyadicAverage hp i l
  let B := torusAxisDyadicAverage hp j k
  let μ : Measure (X d) := volume
  let D := ContinuousMap.toLp (E := ℂ) p μ ℂ
  have hd : DenseRange D := ContinuousMap.toLp_denseRange ℂ μ ℂ hp
  apply ContinuousLinearMap.ext
  have he : (A ∘ B) ∘ D = (B ∘ A) ∘ D := by
    funext g
    apply Lp.ext
    have hg : (D g : X d → ℂ) =ᵐ[μ] ⇑g := ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ g
    have hG := g.continuous.measurable
    have hA := torusAxisDyadicAverage_ae_cellAverage hp i l (D g) hg (measurable_torusAxisCellAverage i l hG).aestronglyMeasurable
    have hB := torusAxisDyadicAverage_ae_cellAverage hp j k (D g) hg (measurable_torusAxisCellAverage j k hG).aestronglyMeasurable
    have hab := torusAxisDyadicAverage_ae_cellAverage hp i l (B (D g)) hB
      (measurable_torusAxisCellAverage i l (measurable_torusAxisCellAverage j k hG)).aestronglyMeasurable
    have hba := torusAxisDyadicAverage_ae_cellAverage hp j k (A (D g)) hA
      (measurable_torusAxisCellAverage j k (measurable_torusAxisCellAverage i l hG)).aestronglyMeasurable
    rw [torusAxisCellAverage_commute hij l k hG ‖g‖ g.norm_coe_le_norm] at hab
    exact hab.trans hba.symm
  exact congrFun (hd.equalizer (A.continuous.comp B.continuous) (B.continuous.comp A.continuous) he)

/-- The actual one-coordinate Haar differences commute in distinct axes. -/
theorem torusAxisHaarProjection_commute (hp : p ≠ ∞) {i j : Fin (d + 1)} (hij : i ≠ j) (l k : ℕ) :
    (torusAxisHaarProjection hp i l).comp (torusAxisHaarProjection hp j k) =
      (torusAxisHaarProjection hp j k).comp (torusAxisHaarProjection hp i l) := by
  cases l <;> cases k <;>
    simp only [torusAxisHaarProjection_zero, torusAxisHaarProjection_succ, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub, torusAxisDyadicAverage_commute hp hij] <;> abel

end SparseGridCertificate
