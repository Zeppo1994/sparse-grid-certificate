import SparseGridCertificate.TrigPeetreVector
import SparseGridCertificate.TensorPeetreMaximal

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

theorem continuous_trigCoordinate {d : ℕ} (j : ℕ) (i : Fin d)
    (f : X d → ℂ) (hf : Continuous f) : Continuous (trigCoordinate j i f) := by
  unfold trigCoordinate trigInterpolant trigSampleCoeff
  have h (z : UnitAddCircle) : Continuous (fun x : X d => f (Function.update x i z)) :=
    hf.comp ((continuous_update i).comp (continuous_id.prodMk continuous_const))
  fun_prop

theorem continuous_trigCoordinateDifference {d : ℕ} (j : ℕ) (i : Fin d)
    (f : X d → ℂ) (hf : Continuous f) : Continuous (trigCoordinateDifference j i f) := by
  by_cases hj : j = 0
  · rw [trigCoordinateDifference, ite_eq_left hj]
    exact continuous_trigCoordinate 0 i f hf
  · rw [trigCoordinateDifference, ite_eq_right hj]
    exact (continuous_trigCoordinate j i f hf).sub (continuous_trigCoordinate (j - 1) i f hf)

set_option maxHeartbeats 1000000 in
/-- The scalar sharp-band estimate for sampled hierarchy differences
extends by Fubini to any coordinate of the product torus. The same
constant works for every coordinate and every dimension. -/
theorem exists_trigCoordinateDifference_vector_le (p a σ : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (hσ : 1 < σ) (hs : 1 < a * σ)
    (hσp : σ < p) (hσ₂ : σ < 2) (M : ℕ) (hM : a * σ ≤ M)
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ {d : ℕ} (i : Fin (d + 1)) (j k : ℕ → ℕ)
      (f : ℕ → X (d + 1) → ℂ), (∀ l, Continuous (f l)) →
      (∀ l, TorusHasAxisBand i (k l) (f l)) →
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖trigCoordinateDifference (j l) i (f l) x‖ₑ))
          (ENNReal.ofReal p) volume ≤
        B * eLpNorm (fun x => ENNReal.lqNorm 2
          (fun l => ENNReal.ofReal (((2 : ℝ) ^ (k l - j l)) ^ a) * ‖f l x‖ₑ))
          (ENNReal.ofReal p) volume := by
  obtain ⟨B, hB, hscalar⟩ := trigDifference_vector_sharpBand_oneWeight_le p a σ hp ha hσ hs hσp hσ₂ M hM m hm hpm
  refine ⟨B, hB, ?_⟩
  intro d i j k f hf hband
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => UnitAddCircle) i
  let ν : Measure UnitAddCircle := AddCircle.haarAddCircle
  let η : Measure (X d) := volume
  let w (l : ℕ) := ENNReal.ofReal (((2 : ℝ) ^ (k l - j l)) ^ a)
  let A (x : UnitAddCircle × X d) := ENNReal.lqNorm 2
    (fun l => ‖trigCoordinateDifference (j l) i (f l) (E.symm x)‖ₑ)
  let F (x : UnitAddCircle × X d) := ENNReal.lqNorm 2 (fun l => w l * ‖f l (E.symm x)‖ₑ)
  have hmp : MeasurePreserving E (volume : Measure (X (d + 1))) (ν.prod η) := by
    change MeasurePreserving E (Measure.pi (fun _ : Fin (d + 1) => (volume : Measure UnitAddCircle)))
      (ν.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
    rw [show ν = (volume : Measure UnitAddCircle) from TorusHaar.volume_eq_haarAddCircle.symm]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure UnitAddCircle)) i
  have hA : Measurable A := measurable_lqNorm_comp (fun l =>
    (((continuous_trigCoordinateDifference (j l) i (f l) (hf l)).measurable).comp E.symm.measurable).eNorm) 2
  have hF : Measurable F := measurable_lqNorm_comp (fun l =>
    ((hf l).measurable.comp E.symm.measurable).eNorm.const_mul (w l)) 2
  have hupd (t z : UnitAddCircle) (y : X d) :
      Function.update (E.symm (t, y)) i z = E.symm (z, y) := by
    funext l
    change Function.update (Fin.insertNth (α := fun _ => UnitAddCircle) i t y) i z l =
      Fin.insertNth (α := fun _ => UnitAddCircle) i z y l
    induction l using i.succAboveCases with
    | x => simp
    | p l => simp [Fin.succAbove_ne]
  have hfirst (t : UnitAddCircle) (y : X d) : E.symm (t, y) i = t := by
    change Fin.insertNth (α := fun _ => UnitAddCircle) i t y i = t
    simp
  have hdiff (l : ℕ) (t : UnitAddCircle) (y : X d) :
      trigCoordinateDifference (j l) i (f l) (E.symm (t, y)) =
        trigDifference (j l) (fun z => f l (E.symm (z, y))) t := by
    have hi (n : ℕ) : trigCoordinate n i (f l) (E.symm (t, y)) =
        trigInterpolant n (fun z => f l (E.symm (z, y))) t := by
      unfold trigCoordinate
      simp only [hfirst, hupd]
    by_cases hj : j l = 0
    · simp only [trigCoordinateDifference, trigDifference, ite_eq_left hj]
      exact hi 0
    · simp only [trigCoordinateDifference, trigDifference, ite_eq_right hj]
      rw [hi, hi]
  have hsection (y : X d) :
      eLpNorm (fun t => A (t, y)) (ENNReal.ofReal p) ν ≤ B *
        eLpNorm (fun t => F (t, y)) (ENNReal.ofReal p) ν := by
    choose c hc using fun l => hband l (E.symm (0, y))
    have he (l : ℕ) : (fun t => ∑ n ∈ frequencyBand (k l), c l n * AddCircle.fourier n t) =
        fun t => f l (E.symm (t, y)) := by
      funext t
      simpa only [hupd, circleBandPolynomial] using (hc l (fun _ => t)).symm
    have hA' : (fun t => A (t, y)) = fun t =>
        (∑' l, ‖trigDifference (j l) (fun z => f l (E.symm (z, y))) t‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
      funext t
      simp only [A, hdiff, ENNReal.lqNorm_eq_tsum (q := 2) (by norm_num) (by simp),
        ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
    have hF' : (fun t => F (t, y)) = fun t =>
        (∑' l, (w l * ‖f l (E.symm (t, y))‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) := by
      funext t
      simp only [F, ENNReal.lqNorm_eq_tsum (q := 2) (by norm_num) (by simp),
        ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
    let G (l : ℕ) (t : UnitAddCircle) := ∑ n ∈ frequencyBand (k l), c l n * AddCircle.fourier n t
    have hg : G = fun l t => f l (E.symm (t, y)) := funext he
    have hh := hscalar j k c
    change eLpNorm (fun t => (∑' l, ‖trigDifference (j l) (G l) t‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        (ENNReal.ofReal p) ν ≤ B * eLpNorm (fun t => (∑' l, (w l * ‖G l t‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
          (ENNReal.ofReal p) ν at hh
    rw [hg] at hh
    rw [hA', hF']
    exact hh
  have h := eLpNorm_prod_le_of_sections (μ := ν) (ν := ν) (η := η)
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne' ENNReal.ofReal_ne_top hB hA hF hsection
  have hAc : A ∘ E = (fun x => ENNReal.lqNorm 2 (fun l => ‖trigCoordinateDifference (j l) i (f l) x‖ₑ)) := by
    funext x
    simp only [Function.comp_apply, A, MeasurableEquiv.symm_apply_apply]
  have hFc : F ∘ E = (fun x => ENNReal.lqNorm 2 (fun l => w l * ‖f l x‖ₑ)) := by
    funext x
    simp only [Function.comp_apply, F, MeasurableEquiv.symm_apply_apply]
  rw [← hAc, ← hFc, eLpNorm_comp_measurePreserving hA.aestronglyMeasurable hmp,
    eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hmp]
  exact h

end SparseGridCertificate
