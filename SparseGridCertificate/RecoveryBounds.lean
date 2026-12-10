import SparseGridCertificate.MixedSobolev
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

abbrev TorusFunctions (d : ℕ) := UnitAddTorus (Fin d) → ℂ

noncomputable def recoveryDecay (r : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (-r * (N : ℝ)))

theorem recoveryDecay_add (r s : ℝ) (N : ℕ) :
    recoveryDecay (r + s) N = recoveryDecay r N * recoveryDecay s N := by
  unfold recoveryDecay
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

/-- A level-uniform recovery estimate in `L^p` for the continuous
representatives of the manuscript's Sobolev class. -/
def HaarRecoveryBoundAt {d : ℕ} (p r : ℝ) (C : ℝ≥0∞)
    (A : ℕ → TorusFunctions d → TorusFunctions d) : Prop :=
  ∀ N (f : C(UnitAddTorus (Fin d), ℂ)), InMixedSobolev p r f →
    eLpNorm ((f : TorusFunctions d) - A N f) (ENNReal.ofReal p) volume ≤
      C * recoveryDecay r N * mixedSobolevNorm p r f

/-- The two-norm trigonometric residual estimate of Proposition 24. -/
def TrigResidualBoundAt {d : ℕ} (p r s : ℝ) (C : ℝ≥0∞)
    (T : ℕ → TorusFunctions d → TorusFunctions d) : Prop :=
  ∀ N (f : C(UnitAddTorus (Fin d), ℂ)), InMixedSobolev p r f →
    mixedSobolevNorm p s ((f : TorusFunctions d) - T N f) ≤
      C * recoveryDecay (r - s) N * mixedSobolevNorm p r f

/-- The residual identity in the diagram preceding Corollary 25. -/
theorem blend_residual_identity {d : ℕ} (A T : TorusFunctions d → TorusFunctions d)
    (f : TorusFunctions d) : f - (T f + A (f - T f)) = (f - T f) - A (f - T f) := by
  abel

/-- Corollary 25's composition of estimates, including verification that
the continuous residual belongs to the lower-smoothness class. -/
theorem blendedRecoveryBound_of_residual {d : ℕ} {p r s : ℝ}
    {A T : ℕ → TorusFunctions d → TorusFunctions d} {C₁ C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hcont : ∀ N (f : C(UnitAddTorus (Fin d), ℂ)), Continuous (T N f))
    (hA : HaarRecoveryBoundAt p s C₁ A) (hT : TrigResidualBoundAt p r s C₂ T) :
    HaarRecoveryBoundAt p r (C₁ * C₂) (fun N f => T N f + A N (f - T N f)) := by
  intro N f hf
  let g : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨(f : TorusFunctions d) - T N f, f.continuous.sub (hcont N f)⟩
  have hg : InMixedSobolev p s g := by
    refine ⟨g.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
    exact (hT N f hf).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_ne_top hC₂ ENNReal.ofReal_ne_top).lt_top hf.2)
  change eLpNorm ((f : TorusFunctions d) - (T N f + A N (f - T N f))) (ENNReal.ofReal p) volume ≤ _
  rw [blend_residual_identity]
  calc
    _ ≤ C₁ * recoveryDecay s N * mixedSobolevNorm p s g := hA N g hg
    _ ≤ C₁ * recoveryDecay s N * (C₂ * recoveryDecay (r - s) N * mixedSobolevNorm p r f) := by
      gcongr
      exact hT N f hf
    _ = _ := by
      have hd : recoveryDecay s N * recoveryDecay (r - s) N = recoveryDecay r N := by
        rw [← recoveryDecay_add, add_sub_cancel]
      calc
        _ = (C₁ * C₂) * (recoveryDecay s N * recoveryDecay (r - s) N) *
            mixedSobolevNorm p r f := by ac_rfl
        _ = _ := by rw [hd]

/-- Every admissible `p,r` admits an intermediate smoothness in the range of
the Haar estimate. -/
theorem exists_blend_smoothness {p r : ℝ} (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) :
    ∃ s : ℝ, max p⁻¹ (1 / 2) < s ∧ s < 1 ∧ s < r := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hinv : p⁻¹ < 1 := by rw [← one_div]; exact (div_lt_one hp0).mpr hp
  have hmax : max p⁻¹ (1 / 2) < min 1 r := lt_min (max_lt hinv (by norm_num)) hr
  obtain ⟨s, hs, hs'⟩ := exists_between hmax
  exact ⟨s, hs, hs'.trans_le (min_le_left _ _), hs'.trans_le (min_le_right _ _)⟩

end SparseGridCertificate
