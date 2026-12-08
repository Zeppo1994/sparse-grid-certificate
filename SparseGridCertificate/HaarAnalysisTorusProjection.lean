import SparseGridCertificate.HaarAnalysisNestedAverage
import SparseGridCertificate.HaarAnalysisPointwiseTorus

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 1500000

private abbrev PairTorus := CircleTorus × CircleTorus

/-- A tensor Haar projection agrees almost everywhere with the two successive
actual torus Haar-cell operations on any finite first-coordinate Fourier
expansion with continuous coefficients and continuous second sections. -/
theorem tensorHaarBlock_ae_ae_torusHaarCellValue {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j k m : ℕ)
    (g : PairTorus → ℂ) (c : ℤ → UnitAddCircle → ℂ)
    (hcoeff : ∀ u v, g (u, v) = circleBandPolynomial m (fun n => c n (v 0)) u)
    (hc : ∀ n, Continuous (c n))
    (hsection : ∀ u, Continuous (fun z : UnitAddCircle => g (u, fun _ => z)))
    (f : Lp ℂ p ((volume : Measure I).prod (volume : Measure I)))
    (hfg : f =ᵐ[(volume : Measure I).prod (volume : Measure I)] fun z =>
      g (fun _ => intervalToCircle z.1, fun _ => intervalToCircle z.2)) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      tensorHaarBlock hp j k f (x, y) =
        torusHaarCellValue j (fun u => torusHaarCellValue k (fun v => g (u, v))
          (fun _ => intervalToCircle y)) (fun _ => intervalToCircle x) := by
  let G (z : I × I) := g (fun _ => intervalToCircle z.1, fun _ => intervalToCircle z.2)
  have hy : ∀ᵐ (y : I) ∂(volume : Measure I), (y : ℝ) < 1 := by
    have hne : ∀ᵐ (y : I) ∂(volume : Measure I), y ≠ 1 := by
      rw [ae_iff]
      simpa using (measure_singleton (1 : I))
    filter_upwards [hne] with y hy
    have hy' : (y : ℝ) ≠ 1 := by intro h; apply hy; exact Subtype.ext h
    exact lt_of_le_of_ne y.property.2 hy'
  have hx := hy
  have hcell (l : ℕ) (y : I) (hy : (y : ℝ) < 1) (u : CircleTorus) :
      intervalCellValue l (fun v => G (circlePointInterval u, v)) y =
        torusCellAverage l (fun z => g (u, fun _ => z)) (intervalToCircle y) := by
    have hm : AEStronglyMeasurable (fun z : UnitAddCircle => g (u, fun _ => z)) volume :=
      (hsection u).measurable.aestronglyMeasurable
    have H := intervalCellValue_eq_torusCellAverage l (fun z => g (u, fun _ => z)) hm y hy
    have hu : (fun _ : Fin 1 => intervalToCircle (circlePointInterval u)) = u := by
      funext i
      fin_cases i
      exact intervalToCircle_circlePointInterval u
    simpa only [G, Function.comp_def, hu] using H
  have houter : ∀ᵐ y ∂(volume : Measure I), ∀ l,
      Integrable (fun u => intervalCellValue l (fun v => G (u, v)) y) (volume : Measure I) := by
    filter_upwards [hy] with y hy l
    let t : CircleTorus := fun _ => intervalToCircle y
    let b (n : ℤ) := torusCellAverage l (c n) (t 0)
    have he (u : I) : intervalCellValue l (fun v => G (u, v)) y =
        circleBandPolynomial m b (fun _ => intervalToCircle u) := by
      let U : CircleTorus := fun _ => intervalToCircle u
      have hm : AEStronglyMeasurable (fun z : UnitAddCircle => g (U, fun _ => z)) volume :=
        (hsection U).measurable.aestronglyMeasurable
      have H := intervalCellValue_eq_torusCellAverage l (fun z => g (U, fun _ => z)) hm y hy
      rw [show (fun z : UnitAddCircle => g (U, fun _ => z)) =
        (fun z => circleBandPolynomial m (fun n => c n z) U) by
          funext z; exact hcoeff U (fun _ => z)] at H
      rw [torusCellAverage_circleBandPolynomial c t
        (fun n hn => ((hc n).integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn) U] at H
      simpa only [G, U, b, t, Function.comp_def, hcoeff] using H
    simp_rw [he]
    have H : Continuous (fun u : I => circleBandPolynomial m b (fun _ => intervalToCircle u)) := by
      apply (continuous_circleBandPolynomial m b).comp
      exact continuous_pi fun _ => (AddCircle.continuous_mk' 1).comp continuous_subtypeVal
    exact H.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrep := tensorHaarBlock_ae_ae_intervalHaarCellValue hp j k f hfg houter
  filter_upwards [hrep, hy] with y hrep hy
  let t : CircleTorus := fun _ => intervalToCircle y
  have Hband : ∃ b, (fun u => torusHaarCellValue k (fun v => g (u, v)) t) =
      circleBandPolynomial m b := by
    obtain ⟨b, hb⟩ := torusHaarCellValue_preserves_circleBand m k c t
      (fun l n hn => ((hc n).integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn)
    refine ⟨b, ?_⟩
    rw [← hb]
    funext u
    congr 1
    funext v
    exact hcoeff u v
  obtain ⟨b, hb⟩ := Hband
  have hfirst : AEStronglyMeasurable (fun z : UnitAddCircle =>
      torusHaarCellValue k (fun v => g (fun _ => z, v)) t) volume := by
    have H : Continuous (fun z : UnitAddCircle =>
      torusHaarCellValue k (fun v => g (fun _ => z, v)) t) := by
      have Hfun : (fun z : UnitAddCircle => torusHaarCellValue k (fun v => g (fun _ => z, v)) t) =
          fun z => circleBandPolynomial m b (fun _ => z) := by
        funext z
        exact congrFun hb (fun _ => z)
      rw [Hfun]
      exact (continuous_circleBandPolynomial m b).comp (continuous_pi fun _ => continuous_id)
    exact H.measurable.aestronglyMeasurable
  have hinner (u : I) : intervalHaarCellValue k (fun v => G (u, v)) y =
      torusHaarCellValue k (fun v => g (fun _ => intervalToCircle u, v)) t := by
    exact intervalHaarCellValue_eq_torusHaarCellValue k
      (fun v : CircleTorus => g (fun _ => intervalToCircle u, v))
      ((hsection (fun _ => intervalToCircle u)).measurable.aestronglyMeasurable) y hy
  filter_upwards [hrep, hx] with x hrep hx
  rw [hrep]
  rw [show (fun u : I => intervalHaarCellValue k (fun v => G (u, v)) y) =
      (fun u => torusHaarCellValue k (fun v => g (fun _ => intervalToCircle u, v)) t) from funext hinner]
  exact intervalHaarCellValue_eq_torusHaarCellValue j
    (fun u : CircleTorus => torusHaarCellValue k (fun v => g (u, v)) t) hfirst x hx

end
end SparseGridCertificate
