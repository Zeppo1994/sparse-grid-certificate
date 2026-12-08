import SparseGridCertificate.HaarAnalysisCellMaximalKernel
import SparseGridCertificate.HaarAnalysisProductCell
import SparseGridCertificate.ProductPeetreVector

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

private theorem rationalIntervalMax_mono' {g h : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    (H : ∀ x, g x ≤ h x) (x : EuclideanSpace ℝ (Fin 1)) :
    rationalIntervalMax g x ≤ rationalIntervalMax h x := by
  unfold rationalIntervalMax
  apply iSup_le
  intro a
  apply iSup_le
  intro b
  refine le_iSup_of_le a (le_iSup_of_le b ?_)
  by_cases hx : x ∈ lineInterval a b
  · simp only [Set.indicator_of_mem hx]
    exact mul_le_mul_right (lintegral_mono H) _
  · simp [Set.indicator_of_notMem hx]

private theorem torusCoordinateMax_mono' {Z : Type*} {g h : CircleTorus × Z → ℝ≥0∞}
    (H : ∀ x, g x ≤ h x) (x : CircleTorus × Z) :
    torusCoordinateMax g x ≤ torusCoordinateMax h x :=
  rationalIntervalMax_mono' (fun y => H _) _

private theorem haarBandFactor_ne_top (j k : ℕ) : haarBandFactor j k ≠ ∞ := by
  unfold haarBandFactor
  split_ifs
  · exact ENNReal.dyadicWeight_ne_top _ _
  · simp

/-- The two actual Haar cell operators obey the product of the full-range
coarse/fine kernels and the iterated ordinary directional maximal function. -/
theorem torusHaarCellValue_productMaximal
    (j k : Fin 2 → ℕ) (M : ℕ) (hM : 1 < M)
    (g : CircleTorus × CircleTorus → ℂ) (hgm : Measurable g) (hg : HasProductBands k g)
    (c : ℤ → UnitAddCircle → ℂ)
    (hcoeff : ∀ u v, g (u, v) = circleBandPolynomial (k 0) (fun n => c n (v 0)) u)
    (t : CircleTorus × CircleTorus)
    (hc : ∀ l n, n ∈ frequencyBand (k 0) → IntegrableOn (c n)
      (torusDyadicCell l (dyadicCellIndex l (t.2 0))) volume) :
    ‖torusHaarCellValue (j 0) (fun u => torusHaarCellValue (j 1) (fun v => g (u, v)) t.2) t.1‖ₑ ≤
      (haarCellMaximalConstant M * haarBandFactor (j 0) (k 0)) *
      (haarCellMaximalConstant M * haarBandFactor (j 1) (k 1)) *
        torusCoordinateMax (torusSecondCoordinateMax (fun z => ‖g z‖ₑ)) t := by
  let H : CircleTorus → ℂ := fun u => torusHaarCellValue (j 1) (fun v => g (u, v)) t.2
  obtain ⟨b, hb⟩ := torusHaarCellValue_preserves_circleBand (k 0) (j 1) c t.2 hc
  have hband : H = circleBandPolynomial (k 0) b := by
    dsimp [H]
    rw [← hb]
    funext u
    congr 1
    funext v
    exact hcoeff u v
  have hHm : Measurable H := by
    rw [hband]
    exact (continuous_circleBandPolynomial _ _).measurable
  let G : CircleTorus × CircleTorus → ℂ := fun z => H z.1
  have hfirst := enorm_torusHaarCellValue_le_maximalKernel (j 0) (k 0) M hM G
    (hHm.comp measurable_fst) t b (fun u => congrFun hband u)
  have hsecond (u : CircleTorus) : ‖H u‖ₑ ≤
      (haarCellMaximalConstant M * haarBandFactor (j 1) (k 1)) *
        torusSecondCoordinateMax (fun z => ‖g z‖ₑ) (u,t.2) := by
    obtain ⟨a, ha⟩ := hg.2 u
    exact enorm_torusHaarCellValue_le_maximalKernel (j 1) (k 1) M hM (g ∘ Prod.swap)
      (hgm.comp measurable_swap) (t.2,u) a ha
  have hfin : haarCellMaximalConstant M * haarBandFactor (j 1) (k 1) ≠ ∞ :=
    ENNReal.mul_ne_top (haarCellMaximalConstant_ne_top hM) (haarBandFactor_ne_top _ _)
  refine hfirst.trans ?_
  have hm := torusCoordinateMax_mono' (g := fun z : CircleTorus × CircleTorus => ‖H z.1‖ₑ)
    (h := fun z => (haarCellMaximalConstant M * haarBandFactor (j 1) (k 1)) *
      torusSecondCoordinateMax (fun z => ‖g z‖ₑ) (z.1,t.2)) (fun z => hsecond z.1) t
  rw [torusCoordinateMax_const_mul hfin] at hm
  have heq : torusCoordinateMax (fun z : CircleTorus × CircleTorus =>
      torusSecondCoordinateMax (fun z => ‖g z‖ₑ) (z.1,t.2)) t =
      torusCoordinateMax (torusSecondCoordinateMax (fun z => ‖g z‖ₑ)) t := rfl
  rw [heq] at hm
  exact (mul_le_mul_right hm _).trans_eq (by ring)

end
end SparseGridCertificate
