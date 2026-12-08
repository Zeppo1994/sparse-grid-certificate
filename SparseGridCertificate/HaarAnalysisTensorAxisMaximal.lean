import SparseGridCertificate.HaarAnalysisCellMaximalKernel
import SparseGridCertificate.TensorPeetreMaximal
import SparseGridCertificate.TensorHaarCommute

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- The actual directional Haar cell value for an arbitrary axis. -/
def torusAxisHaarCellValue {d : ℕ} (i : Fin (d + 1)) (j : ℕ)
    (g : UnitAddTorus (Fin (d + 1)) → ℂ) (x : UnitAddTorus (Fin (d + 1))) : ℂ :=
  torusHaarCellValue j (fun z => g (Function.update x i (z 0))) (fun _ => x i)

/-- Directional cell Haar blocks admit the same exact one-power
Fourier interaction kernel in any dimension. -/
theorem enorm_torusAxisHaarCellValue_le_maximalKernel {d : ℕ} (i : Fin (d + 1))
    (j k M : ℕ) (hM : 1 < M) (g : UnitAddTorus (Fin (d + 1)) → ℂ)
    (hg : Measurable g) (hband : TorusHasAxisBand i k g) (x : UnitAddTorus (Fin (d + 1))) :
    ‖torusAxisHaarCellValue i j g x‖ₑ ≤
      haarCellMaximalConstant M * haarBandFactor j k * torusAxisMax i (fun z => ‖g z‖ₑ) x := by
  let E := torusAxisCoordinates i
  obtain ⟨c, hc⟩ := hband x
  have h := enorm_torusHaarCellValue_le_maximalKernel j k M hM (g ∘ E.symm)
    (hg.comp E.symm.measurable) (E x) c (fun t => by
      simp only [Function.comp_apply, E, torusAxisCoordinates_symm_update]
      exact hc t)
  change ‖torusHaarCellValue j (fun t => g (E.symm (t, (E x).2))) ((E x).1)‖ₑ ≤ _ at h
  have hx : (E x).1 = (fun _ => x i) := by
    funext a
    fin_cases a
    rfl
  rw [hx] at h
  simpa [torusAxisHaarCellValue, torusAxisMax, E, Function.comp_def,
    torusAxisCoordinates_symm_update] using h

private theorem torusAxisCellAverage_eq_haarCell {d : ℕ} (i : Fin (d + 1))
    (j : ℕ) (g : UnitAddTorus (Fin (d + 1)) → ℂ) (x : UnitAddTorus (Fin (d + 1))) :
    torusAxisCellAverage i j g x = torusCellAverage j (fun z => g (Function.update x i z)) (x i) := by
  unfold torusAxisCellAverage torusCellAverage dyadicCellProbability
  simp only [integral_smul_measure, setAverage_eq, measureReal_def,
    volume_torusDyadicCell, ENNReal.toReal_inv, inv_inv]

theorem torusAxisHaarCellValue_measurable {d : ℕ} (i : Fin (d + 1)) (j : ℕ)
    {g : UnitAddTorus (Fin (d + 1)) → ℂ} (hg : Measurable g) :
    Measurable (torusAxisHaarCellValue i j g) := by
  cases j with
  | zero =>
    have he : torusAxisHaarCellValue i 0 g = torusAxisCellAverage i 0 g := by
      funext x
      exact (torusAxisCellAverage_eq_haarCell i 0 g x).symm
    rw [he]
    exact measurable_torusAxisCellAverage i 0 hg
  | succ j =>
    have he : torusAxisHaarCellValue i (j + 1) g =
        torusAxisCellAverage i (j + 1) g - torusAxisCellAverage i j g := by
      funext x
      change _ - _ = _
      simp only [Pi.sub_apply, torusAxisCellAverage_eq_haarCell]
    rw [he]
    exact (measurable_torusAxisCellAverage i (j+1) hg).sub (measurable_torusAxisCellAverage i j hg)

/-- The coordinate Haar Lp operator agrees almost everywhere with the
pointwise directional Haar-cell representative. -/
theorem torusAxisHaarProjection_ae_cellValue {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (j : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    {g : UnitAddTorus (Fin (d + 1)) → ℂ} (hg : Measurable g) (hfg : f =ᵐ[volume] g) :
    torusAxisHaarProjection hp i j f =ᵐ[volume] torusAxisHaarCellValue i j g := by
  have hA (l : ℕ) := torusAxisDyadicAverage_ae_cellAverage hp i l f hfg
    (measurable_torusAxisCellAverage i l hg).aestronglyMeasurable
  cases j with
  | zero =>
    filter_upwards [hA 0] with x hx
    simpa [torusAxisHaarCellValue, torusHaarCellValue, ← torusAxisCellAverage_eq_haarCell] using hx
  | succ j =>
    have hsub := Lp.coeFn_sub (torusAxisDyadicAverage hp i (j+1) f) (torusAxisDyadicAverage hp i j f)
    filter_upwards [hA (j+1), hA j, hsub] with x h1 h0 hs
    change (torusAxisDyadicAverage hp i (j+1) f - torusAxisDyadicAverage hp i j f) x = _
    rw [hs, Pi.sub_apply, h1, h0]
    simp [torusAxisHaarCellValue, torusHaarCellValue, ← torusAxisCellAverage_eq_haarCell]

end
end SparseGridCertificate
