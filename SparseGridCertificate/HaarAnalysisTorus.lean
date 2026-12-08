import SparseGridCertificate.HaarAnalysisTensorSquare
import Mathlib.Analysis.Fourier.AddCircleMulti
import FunctionSpaces.Torus.HaarMeasure

open MeasureTheory Set
open scoped ENNReal unitInterval TorusHaar

namespace SparseGridCertificate
noncomputable section

/-- Quotienting the closed unit interval gives the unit circle, preserving
Lebesgue measure; the duplicate endpoint is a null set. -/
def intervalToCircle (x : I) : UnitAddCircle := ((x : ℝ) : UnitAddCircle)

theorem measurePreserving_intervalToCircle :
    MeasurePreserving intervalToCircle (volume : Measure I) (volume : Measure UnitAddCircle) := by
  have h := AddCircle.measurePreserving_mk 1 0
  simp only [zero_add, restrict_Ioc_eq_restrict_Icc, AddCircle.volume_eq_smul_haarAddCircle,
    ENNReal.ofReal_one, one_smul, ← TorusHaar.volume_eq_haarAddCircle] at h
  change MeasurePreserving (fun x : I => ((x : ℝ) : UnitAddCircle)) volume volume
  exact h.comp unitInterval.measurePreserving_subtypeVal

/-- The canonical map from the unit square to the two-dimensional torus. -/
def squareToTorus (x : I × I) : UnitAddTorus (Fin 2) :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm
    (intervalToCircle x.1, intervalToCircle x.2)

theorem measurePreserving_squareToTorus :
    MeasurePreserving squareToTorus ((volume : Measure I).prod volume)
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  have h := (volume_preserving_piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm
  exact h.comp (MeasurePreserving.prod measurePreserving_intervalToCircle
    measurePreserving_intervalToCircle)

/-- Pulling a torus function back to the closed unit square preserves its Lp
seminorm, including the endpoints p = 0 and p = ∞. -/
theorem eLpNorm_comp_squareToTorus {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {f : UnitAddTorus (Fin 2) → E}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (f ∘ squareToTorus) p ((volume : Measure I).prod volume) = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf measurePreserving_squareToTorus


/-- Pull a torus Lp class back to the closed unit square. -/
def torusToSquareLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    (f : Lp 𝕜 p (volume : Measure (UnitAddTorus (Fin 2)))) :
    Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) :=
  Lp.compMeasurePreserving squareToTorus measurePreserving_squareToTorus f

/-- The infinite tensor Haar square bound for a torus Lp function, expressed
on its canonical square pullback. -/
theorem eLpNorm_torus_pullback_tensorHaarSquare_le {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (f : Lp 𝕜 p (volume : Measure (UnitAddTorus (Fin 2)))) :
    eLpNorm (fun x => (∑' u : ℕ × ℕ,
      ‖tensorHaarBlock hp u.2 u.1 (torusToSquareLp f) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
      ((volume : Measure I).prod volume) ≤
      9 * ENNReal.ofReal ((2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2 * ‖f‖) := by
  have h := eLpNorm_tensorHaarSquare_tsum_le hp1 hp (torusToSquareLp f)
  simpa only [torusToSquareLp, Lp.norm_compMeasurePreserving] using h

end
end SparseGridCertificate
