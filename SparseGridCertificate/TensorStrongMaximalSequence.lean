import SparseGridCertificate.TensorRectangleMaximal

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- The powered Fefferman–Stein inequality for the actual strong maximal
function over arbitrary rectangles, including the supremum sequence norm. -/
theorem torusStrongMax_power_sequence_bound {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Countable I] [Infinite I] {d : ℕ} {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) {σ : ℝ} (hσ : 0 < σ)
    (g : I → X d → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ)
        (fun j => torusStrongMax (fun y => g j y ^ σ) x ^ σ⁻¹))
        (p * ENNReal.ofReal σ) volume ≤
      ((2 * Torus.periodicFSConst (Fin 1) p q) ^ (d + 1)) ^ σ⁻¹ *
        eLpNorm (fun x => ENNReal.lqNorm (q * ENNReal.ofReal σ) (fun j => g j x))
          (p * ENNReal.ofReal σ) volume := by
  let is := List.finRange (d + 1)
  have hc := torusAxesMaxPower_countable_sequence_bound is hp1 hp hq1 hσ g hg
  rw [show is.length = d + 1 by simp [is]] at hc
  refine (eLpNorm_mono_eNorm (measurable_lqNorm_comp
    (fun j => (measurable_torusStrongMax fun y => g j y ^ σ).pow_const _) _).aestronglyMeasurable
    (fun x => ?_)).trans hc
  simp only [eNorm_eq_self]
  exact ENNReal.lqNorm_mono (fun j => ENNReal.rpow_le_rpow
    (torusStrongMax_le_axesMax (fun y => g j y ^ σ) ((hg j).pow_const σ) x) (inv_nonneg.mpr hσ.le))

/-- The rectangular maximal operator satisfies the unpowered sequence
bound for all Banach exponents. -/
theorem torusStrongMax_sequence_bound {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Countable I] [Infinite I] {d : ℕ} {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q)
    (g : I → X d → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    eLpNorm (fun x => ENNReal.lqNorm q (fun j => torusStrongMax (g j) x)) p volume ≤
      (2 * Torus.periodicFSConst (Fin 1) p q) ^ (d + 1) *
        eLpNorm (fun x => ENNReal.lqNorm q (fun j => g j x)) p volume := by
  simpa only [ENNReal.ofReal_one, mul_one, ENNReal.rpow_one, inv_one] using
    torusStrongMax_power_sequence_bound hp1 hp hq1 (by norm_num : (0 : ℝ) < 1) g hg

end SparseGridCertificate
