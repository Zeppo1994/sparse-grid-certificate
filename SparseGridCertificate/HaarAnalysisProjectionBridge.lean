import SparseGridCertificate.HaarAnalysisNestedAverage
import SparseGridCertificate.TensorHaarCommute
import SparseGridCertificate.HaarTableBox
import SparseGridCertificate.HaarAnalysisTensorProjection

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 800000

private abbrev X := UnitAddTorus (Fin 2)
private abbrev ν : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)

/-- The product of the two genuine axis averages is the pullback of the
square-model rectangular dyadic average. -/
theorem torusToSquareLp_tensorAverage {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (j : Fin 2 → ℕ) (f : Lp ℂ p (volume : Measure X)) :
    torusToSquareLp (torusTensorAverageProjection hp (List.finRange 2) j f) =
      rectangleAverage hp (j 0) (j 1) (torusToSquareLp f) := by
  let E := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ squareToTorus measurePreserving_squareToTorus
  let A := torusTensorAverageProjection hp (List.finRange 2) j
  let B := (liftFirstL (𝕜 := ℂ) hp (dyadicAverage (j 0))).comp (liftSecondL hp (dyadicAverage (j 1)))
  let C := E.toContinuousLinearMap.comp A
  let D := B.comp E.toContinuousLinearMap
  let T := ContinuousMap.toLp (E := ℂ) p (volume : Measure X) ℂ
  have hd : DenseRange T := ContinuousMap.toLp_denseRange ℂ (volume : Measure X) ℂ hp
  have he : (C ∘ T) = (D ∘ T) := by
    funext g
    apply Lp.ext
    have hg : (T g : X → ℂ) =ᵐ[volume] ⇑g := ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) volume g
    have hgm := g.continuous.measurable
    have h1 := torusAxisDyadicAverage_ae_cellAverage hp (1 : Fin 2) (j 1) (T g) hg
      (measurable_torusAxisCellAverage 1 (j 1) hgm).aestronglyMeasurable
    have h0 := torusAxisDyadicAverage_ae_cellAverage hp (0 : Fin 2) (j 0)
      (torusAxisDyadicAverage hp 1 (j 1) (T g)) h1
      (measurable_torusAxisCellAverage 0 (j 0) (measurable_torusAxisCellAverage 1 (j 1) hgm)).aestronglyMeasurable
    have hcell : tensorCellAverage j (⇑g) =
        torusAxisCellAverage 0 (j 0) (torusAxisCellAverage 1 (j 1) (⇑g)) := by
      rw [← torusPartialCellAverage_finRange]
      change torusPartialCellAverage [0, 1] j (⇑g) = _
      rw [torusPartialCellAverage_cons [1] (by simp) j (⇑g) hgm ‖g‖ g.norm_coe_le_norm,
        torusPartialCellAverage_cons [] (by simp) j (⇑g) hgm ‖g‖ g.norm_coe_le_norm,
        torusPartialCellAverage_nil]
    have hA : A (T g) =ᵐ[volume] tensorCellAverage j (⇑g) := by
      rw [hcell]
      simpa [A, torusTensorAverageProjection, List.finRange] using h0
    have hpull := Lp.coeFn_compMeasurePreserving (A (T g)) measurePreserving_squareToTorus
    have hA' := measurePreserving_squareToTorus.quasiMeasurePreserving.ae_eq_comp hA
    have hrect := tensorDyadicAverage_ae_eq_torusCellAverage hp j (T g)
    have hcell' : torusTensorCellAverage j (T g) = tensorCellAverage j (T g) := rfl
    have hcellg : tensorCellAverage j (T g) = tensorCellAverage j (⇑g) := by
      funext x
      unfold tensorCellAverage
      rw [setAverage_eq, setAverage_eq]
      congr 1
      exact integral_congr_ae (ae_restrict_of_ae hg)
    change torusToSquareLp (A (T g)) =ᵐ[ν] rectangleAverage hp (j 0) (j 1) (torusToSquareLp (T g))
    rw [show rectangleAverage hp (j 0) (j 1) (torusToSquareLp (T g)) =
      liftFirst hp (dyadicAverage (j 0)) (liftSecond hp (dyadicAverage (j 1)) (torusToSquareLp (T g))) from rfl]
    rw [hcell', hcellg] at hrect
    exact hpull.trans (hA'.trans hrect.symm)
  have heq : C = D := by
    apply ContinuousLinearMap.ext
    exact congrFun (hd.equalizer C.continuous D.continuous he)
  exact congrArg (fun L => L f) heq

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
noncomputable section

/-- The actual two-coordinate torus Haar projection is intertwined with
its tensor Haar block on the canonical square. -/
theorem torusToSquareLp_tensorHaarProjection {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (j : Fin 2 → ℕ) (f : Lp ℂ p (volume : Measure X)) :
    torusToSquareLp (torusTensorHaarProjection hp (List.finRange 2) j f) =
      tensorHaarBlock hp (j 0) (j 1) (torusToSquareLp f) := by
  have H (a b : ℕ) : torusToSquareLp
      (torusAxisDyadicAverage hp (0 : Fin 2) a (torusAxisDyadicAverage hp 1 b f)) =
        rectangleAverage hp a b (torusToSquareLp f) := by
    have h := torusToSquareLp_tensorAverage hp ![a,b] f
    simpa [torusTensorAverageProjection, List.finRange] using h
  have hj : j = ![j 0,j 1] := by funext i; fin_cases i <;> rfl
  rw [hj]
  generalize j 0 = a
  generalize j 1 = b
  cases a with
  | zero =>
    cases b with
    | zero =>
      simpa [torusTensorHaarProjection, List.finRange, tensorHaarBlock, haarBlockSecond, haarBlock,
        rectangleAverage] using H 0 0
    | succ b =>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [tensorHaarBlock_zero_succ_eq]
      simpa [torusTensorHaarProjection, List.finRange, torusToSquareLp, map_sub, rectangleAverage] using
        congrArg₂ (· - ·) (H 0 (b + 1)) (H 0 b)
  | succ a =>
    cases b with
    | zero =>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [tensorHaarBlock_succ_zero_eq]
      simpa [torusTensorHaarProjection, List.finRange, torusToSquareLp, map_sub, rectangleAverage] using
        congrArg₂ (· - ·) (H (a + 1) 0) (H a 0)
    | succ b =>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [tensorHaarBlock_succ_succ_eq]
      have h := congrArg₂ (· - ·) (congrArg₂ (· - ·) (H (a + 1) (b + 1)) (H (a + 1) b))
          (congrArg₂ (· - ·) (H a (b + 1)) (H a b))
      simp [torusTensorHaarProjection, List.finRange, torusToSquareLp, map_sub, rectangleAverage] at h ⊢
      rw [← h]
      abel

end
end SparseGridCertificate
