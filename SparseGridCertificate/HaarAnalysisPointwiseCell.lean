import SparseGridCertificate.HaarAnalysisCellBand
import SparseGridCertificate.HaarAnalysisEnormOscillation

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- The interval cell average at a specified point. -/
def intervalCellValue {𝕜 : Type*} [RCLike 𝕜] (j : ℕ) (g : I → 𝕜) (x : I) : 𝕜 :=
  ⨍ y in TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x), g y

/-- Every interval cell average satisfies the local extended-norm oscillation bound. -/
theorem enorm_intervalCellValue_sub_le {𝕜 : Type*} [RCLike 𝕜]
    (j : ℕ) (g : I → 𝕜) (hg : Integrable g (volume : Measure I)) (x : I) (D : ℝ≥0∞)
    (hlocal : ∀ y, dist x y ≤ 1 / ((2 ^ j : ℕ) : ℝ) → ‖g y - g x‖ₑ ≤ D) :
    ‖intervalCellValue j g x - g x‖ₑ ≤ D := by
  by_cases hD : D = ∞
  · simp [hD]
  let s := TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x)
  have hs0 : (volume : Measure I) s ≠ 0 := by
    apply TauCeti.unitInterval.volume_dyadicCell_ne_zero
    have h := TauCeti.unitInterval.dyadicAtom_mem_Ico (show 0 < 2 ^ j by positivity) x
    exact lt_of_lt_of_le (by positivity) h.1
  have hs : (volume : Measure I) s ≠ ∞ := measure_ne_top _ _
  have h := norm_setAverage_sub_le_of_oscillation hs0 hs hg.integrableOn x
    (show 0 ≤ D.toReal from ENNReal.toReal_nonneg) (by
      intro y hy
      apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      simpa only [ENNReal.ofReal_toReal hD, ofReal_norm] using
        hlocal y (dist_le_dyadicAtom_width j x y hy))
  have hh := ENNReal.ofReal_le_ofReal h
  simpa only [intervalCellValue, ENNReal.ofReal_toReal hD, ofReal_norm] using hh

/-- A pointwise cell average inherits a local extended-norm bound. -/
theorem enorm_intervalCellValue_le {𝕜 : Type*} [RCLike 𝕜]
    (j : ℕ) (g : I → 𝕜) (x : I) (D : ℝ≥0∞)
    (hlocal : ∀ y, dist x y ≤ 1 / ((2 ^ j : ℕ) : ℝ) → ‖g y‖ₑ ≤ D) :
    ‖intervalCellValue j g x‖ₑ ≤ D := by
  by_cases hD : D = ∞
  · simp [hD]
  have h := TauCeti.norm_setAverage_le_of_norm_le_const
    (μ := (volume : Measure I))
    (s := TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x))
    (f := g) (show 0 ≤ D.toReal from ENNReal.toReal_nonneg) (by
      intro y hy
      apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      simpa only [ENNReal.ofReal_toReal hD, ofReal_norm] using
        hlocal y (dist_le_dyadicAtom_width j x y hy))
  have hh := ENNReal.ofReal_le_ofReal h
  simpa only [intervalCellValue, ENNReal.ofReal_toReal hD, ofReal_norm] using hh

/-- The actual torus cell average is the corresponding pointwise interval
cell average away from the single endpoint. -/
theorem intervalCellValue_eq_torusCellAverage {𝕜 : Type*} [RCLike 𝕜]
    (j : ℕ) (g : UnitAddCircle → 𝕜) (hg : AEStronglyMeasurable g volume)
    (x : I) (hx : (x : ℝ) < 1) :
    intervalCellValue j (g ∘ intervalToCircle) x = torusCellAverage j g (intervalToCircle x) := by
  unfold intervalCellValue torusCellAverage
  rw [dyadicAtom_intervalToCircle j hx]
  exact setAverage_dyadicCell_intervalToCircle j (dyadicCellIndex j (intervalToCircle x)) hg

/-- The interval representative of an individual Haar block. -/
def intervalHaarCellValue {𝕜 : Type*} [RCLike 𝕜] (j : ℕ) (g : I → 𝕜) (x : I) : 𝕜 :=
  match j with
  | 0 => intervalCellValue 0 g x
  | n + 1 => intervalCellValue (n + 1) g x - intervalCellValue n g x

/-- The pointwise Haar-cell value is bounded by the parent-cell oscillation. -/
theorem enorm_intervalHaarCellValue_succ_le {𝕜 : Type*} [RCLike 𝕜]
    (j : ℕ) (g : I → 𝕜) (hg : Integrable g (volume : Measure I)) (x : I) (D : ℝ≥0∞)
    (hlocal : ∀ y, dist x y ≤ 1 / ((2 ^ j : ℕ) : ℝ) → ‖g y - g x‖ₑ ≤ D) :
    ‖intervalHaarCellValue (j + 1) g x‖ₑ ≤ 2 * D := by
  have hwidth : 1 / ((2 ^ (j + 1) : ℕ) : ℝ) ≤ 1 / ((2 ^ j : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    push_cast
    rw [pow_succ]
    apply one_div_le_one_div_of_le hpos
    nlinarith
  have hc := enorm_intervalCellValue_sub_le j g hg x D hlocal
  have hf := enorm_intervalCellValue_sub_le (j + 1) g hg x D
    (fun y hy => hlocal y (hy.trans hwidth))
  change ‖intervalCellValue (j + 1) g x - intervalCellValue j g x‖ₑ ≤ _
  have ht : ‖intervalCellValue (j + 1) g x - intervalCellValue j g x‖ₑ ≤
      ‖intervalCellValue (j + 1) g x - g x‖ₑ + ‖g x - intervalCellValue j g x‖ₑ := by
    simpa only [eDist_eq_eNorm_sub] using edist_triangle (intervalCellValue (j + 1) g x) (g x) (intervalCellValue j g x)
  have hc' : ‖g x - intervalCellValue j g x‖ₑ ≤ D := by simpa only [eNorm_sub_rev] using hc
  exact ht.trans (by simpa only [two_mul] using add_le_add hf hc')

/-- Cell and interval versions of the Haar representative agree pointwise. -/
theorem intervalHaarCellValue_eq_torusHaarCellValue
    (j : ℕ) (g : CircleTorus → ℂ)
    (hg : AEStronglyMeasurable (fun z : UnitAddCircle => g (fun _ => z)) volume)
    (x : I) (hx : (x : ℝ) < 1) :
    intervalHaarCellValue j (fun y => g (fun _ => intervalToCircle y)) x =
      torusHaarCellValue j g (fun _ => intervalToCircle x) := by
  cases j with
  | zero => exact intervalCellValue_eq_torusCellAverage 0 _ hg x hx
  | succ j =>
    change intervalCellValue (j + 1) ((fun z => g (fun _ => z)) ∘ intervalToCircle) x -
      intervalCellValue j ((fun z => g (fun _ => z)) ∘ intervalToCircle) x = _
    rw [intervalCellValue_eq_torusCellAverage (j + 1) _ hg x hx,
      intervalCellValue_eq_torusCellAverage j _ hg x hx]
    rfl

end
end SparseGridCertificate
