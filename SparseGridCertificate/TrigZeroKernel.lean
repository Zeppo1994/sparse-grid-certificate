import SparseGridCertificate.PeriodicDirectionalMaximal
import FunctionSpaces.Rd.LocalMeans.KernelMajorants
import FunctionSpaces.Torus.PeriodicLift

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev Circle := UnitAddTorus (Fin 1)

/-- Every periodic smooth Littlewood–Paley convolution is controlled
pointwise by the same noncentered maximal function, with a constant
independent of the level and the input. -/
theorem periodicLpBlock_enorm_le_maximal :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (j : ℕ) (f : Circle → ℂ) (t : Circle),
      ‖Torus.periodicEconv (Rd.lpBlockKernel (V := Line) j) f t‖ₑ ≤
        C * rationalIntervalMax (fun y : Line => ‖f (Torus.quotientProj y)‖ₑ) (torusCoordinateLift t) := by
  let C := Rd.decayMaximalConst Line 2 * Rd.lpBlockKernelDecayConst Line 2
  have hdim : Module.finrank ℝ Line < 2 := by rw [finrank_euclideanSpace]; norm_num
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (Rd.decayMaximalConst_ne_top hdim)
    (Rd.lpBlockKernelDecayConst_ne_top 2)
  refine ⟨C, hC, ?_⟩
  intro j f t
  have hh := Rd.enorm_conv_le_maximalFunction_of_decay hdim
    (Rd.lpBlockKernelDecayConst_ne_top (V := Line) 2)
    (Filter.Eventually.of_forall (Rd.enorm_lpBlockKernel_le (V := Line) j 2))
    (f ∘ Torus.quotientProj) (torusCoordinateLift t)
  rw [← Torus.periodicEconv_quotientProj, quotientProj_torusCoordinateLift] at hh
  exact hh.trans (mul_le_mul_right (show Rd.maximalFunction
    (fun y : Line => ‖f (Torus.quotientProj y)‖ₑ) (torusCoordinateLift t) ≤ _ from
      maximalFunction_le_torusCoordinateMax (fun w : Circle × Unit => ‖f w.1‖ₑ) (t, ())) C)

/-- Fefferman–Stein lifts the uniform smooth-kernel maximal estimate to
independently chosen levels and measurable circle inputs. -/
theorem periodicLpBlock_vector_le {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j : ℕ → ℕ) (f : ℕ → Circle → ℂ) (hf : ∀ l, Measurable (f l)),
      eLpNorm (fun t => ENNReal.lqNorm q (fun l =>
        ‖Torus.periodicEconv (Rd.lpBlockKernel (V := Line) (j l)) (f l) t‖ₑ)) p volume ≤
      B * eLpNorm (fun t => ENNReal.lqNorm q (fun l => ‖f l t‖ₑ)) p volume := by
  let C := Rd.decayMaximalConst Line 2 * Rd.lpBlockKernelDecayConst Line 2
  have hdim : Module.finrank ℝ Line < 2 := by rw [finrank_euclideanSpace]; norm_num
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (Rd.decayMaximalConst_ne_top hdim)
    (Rd.lpBlockKernelDecayConst_ne_top 2)
  refine ⟨C * Torus.periodicFSConst (Fin 1) p q,
    ENNReal.mul_ne_top hC (Torus.periodicFSConst_ne_top hp1 hp hq1), ?_⟩
  intro j f hf
  let A (l : ℕ) (t : Circle) := ‖Torus.periodicEconv (Rd.lpBlockKernel (V := Line) (j l)) (f l) t‖ₑ
  let G (l : ℕ) (t : Circle) := ‖f l t‖ₑ
  have hA (l : ℕ) : AEStronglyMeasurable (A l) volume :=
    (Torus.aestronglyMeasurable_periodicEconv (Rd.integrable_lpBlockKernel (j l)).aestronglyMeasurable (hf l)).eNorm.aestronglyMeasurable
  have hsum : AEStronglyMeasurable (fun t => ENNReal.lqNorm q (fun l => A l t)) volume :=
    (aemeasurable_lqNorm_comp (fun l => (hA l).aemeasurable) q).aestronglyMeasurable
  have hMP := Torus.measurePreserving_quotientProj_periodBox (0 : Fin 1 → ℝ)
  have hA' (l : ℕ) : AEMeasurable (fun x : Line => A l (Torus.quotientProj x))
      (volume.restrict (Torus.periodBox (0 : Fin 1 → ℝ))) :=
    ((hA l).comp_quasiMeasurePreserving hMP.quasiMeasurePreserving).aemeasurable
  have hbound := periodic_dominated_sequence_bound (d := Fin 1) hp1 hp hq1 G
    (fun l => (hf l).eNorm.aemeasurable) (fun l x => A l (Torus.quotientProj x)) hA' C
    (by
      intro x l
      rw [show A l (Torus.quotientProj x) = ‖Rd.conv (Rd.lpBlockKernel (V := Line) (j l))
        (f l ∘ Torus.quotientProj) volume x‖ₑ by
          simp only [A, Torus.periodicEconv_quotientProj]]
      exact Rd.enorm_conv_le_maximalFunction_of_decay hdim
        (Rd.lpBlockKernelDecayConst_ne_top (V := Line) 2)
        (Filter.Eventually.of_forall (Rd.enorm_lpBlockKernel_le (V := Line) (j l) 2)) _ _)
  rw [← eLpNorm_comp_measurePreserving hsum hMP]
  exact hbound

end SparseGridCertificate
