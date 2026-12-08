import SparseGridCertificate.TrigZeroKernel
import SparseGridCertificate.TorusAxisFamilySquare
import SparseGridCertificate.HaarAnalysisZeroFrequencyOverlap
import FunctionSpaces.Torus.TriebelLizorkin

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev Circle := UnitAddTorus (Fin 1)

/-- The periodic smooth Littlewood–Paley blocks act uniformly on Lp square families,
with an independent level for each entry. -/
theorem periodicLpBlockLp_vector_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j : ℕ → ℕ) (u : ℕ → Lp ℂ p (volume : Measure Circle)),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖Torus.periodicLpBlock hp (j l) (u l) x‖ₑ)) p volume ≤
        B * eLpNorm (fun x => ENNReal.lqNorm 2 (fun l => ‖u l x‖ₑ)) p volume := by
  obtain ⟨B, hB, hconv⟩ := periodicLpBlock_vector_le hp1 hp (by norm_num : (1 : ℝ≥0∞) < 2)
  refine ⟨B, hB, ?_⟩
  intro j u
  have he : (fun x => ENNReal.lqNorm 2 (fun l => ‖Torus.periodicLpBlock hp (j l) (u l) x‖ₑ)) =ᵐ[volume]
      (fun x => ENNReal.lqNorm 2 (fun l => ‖Torus.periodicEconv (Rd.lpBlockKernel (V := EuclideanSpace ℝ (Fin 1)) (j l)) (u l) x‖ₑ)) := by
    filter_upwards [ae_all_iff.2 (fun l => Torus.periodicLpBlock_ae_eq_periodicBlockFun hp (j l) (u l))] with x hx
    exact congrArg (ENNReal.lqNorm 2) (funext fun l => congrArg eNorm (hx l))
  rw [eLpNorm_congr_ae he]
  exact hconv j (fun l => u l) (fun l => (Lp.stronglyMeasurable (u l)).measurable)

/-- Tensor products of independently selected periodic smooth blocks enjoy the
same vector square estimate, with one constant per coordinate. -/
theorem periodicMixedLpBlocks_vector_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ {d : ℕ}
      (F : (Fin (d + 1) → ℕ) → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ =>
        ‖((List.finRange (d + 1)).foldr
          (fun i A => (torusAxisOperator hp i (Torus.periodicLpBlock hp (k i))).comp A)
          (ContinuousLinearMap.id ℂ _)) (F k) x‖ₑ)) p volume ≤
        B ^ (d + 1) * eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => ‖F k x‖ₑ)) p volume := by
  obtain ⟨B, hB, h⟩ := periodicLpBlockLp_vector_le hp1 hp
  exact ⟨B, hB, fun F => eLpNorm_torusTensorOperator_level_le hp (Torus.periodicLpBlock hp) B h F⟩

/-- A fixed coordinatewise nonnegative shift cannot increase an ℓ² norm. -/
theorem lqNorm_two_shift_levels_le {d : ℕ} (e : Fin d → ℕ) (u : (Fin d → ℕ) → ℝ≥0∞) :
    ENNReal.lqNorm 2 (fun k : Fin d → ℕ => u (k + e)) ≤ ENNReal.lqNorm 2 u := by
  simp only [ENNReal.lqNorm_eq_tsum (q := 2) (by norm_num) (by simp)]
  exact ENNReal.rpow_le_rpow (tsum_comp_le_tsum_of_injective (f := fun k : Fin d → ℕ => k + e) (fun k l h => by
    funext i
    exact Nat.add_right_cancel (congrFun h i)) (fun k => u k ^ (2 : ℝ))) (by positivity)

/-- The sum over all adjacent rectangular shifts costs at most one factor of
2 per coordinate in the ℓ² norm. -/
theorem lqNorm_two_sum_adjacent_levels_le {d : ℕ} (u : (Fin d → ℕ) → ℝ≥0∞) :
    ENNReal.lqNorm 2 (fun k : Fin d → ℕ => ∑ e : Fin d → Fin 2, u (k + fun i => (e i : ℕ))) ≤
      (2 : ℝ≥0∞) ^ d * ENNReal.lqNorm 2 u := by
  calc
    _ ≤ ∑ e : Fin d → Fin 2, ENNReal.lqNorm 2 (fun k : Fin d → ℕ => u (k + fun i => (e i : ℕ))) :=
      ENNReal.lqNorm_sum_le (by norm_num) _ _
    _ ≤ ∑ _e : Fin d → Fin 2, ENNReal.lqNorm 2 u := by
      apply Finset.sum_le_sum
      intro e he
      exact lqNorm_two_shift_levels_le (fun i => (e i : ℕ)) u
    _ = _ := by simp

/-- A nondecreasing level weight preserves the finite-overlap estimate. -/
theorem lqNorm_two_weighted_sum_adjacent_levels_le {d : ℕ}
    (w a : (Fin d → ℕ) → ℝ≥0∞)
    (hw : ∀ k e, w k ≤ w (k + e)) :
    ENNReal.lqNorm 2 (fun k : Fin d → ℕ => w k * ∑ e : Fin d → Fin 2, a (k + fun i => (e i : ℕ))) ≤
      (2 : ℝ≥0∞) ^ d * ENNReal.lqNorm 2 (fun k => w k * a k) := by
  refine (ENNReal.lqNorm_mono (q := 2) (fun k => ?_)).trans
    (lqNorm_two_sum_adjacent_levels_le (fun k => w k * a k))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  exact mul_le_mul_left (hw k (fun i => (e i : ℕ))) _

end SparseGridCertificate
