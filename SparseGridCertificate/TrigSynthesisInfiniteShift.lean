import SparseGridCertificate.TrigSynthesisShifts

open scoped ENNReal Classical
namespace SparseGridCertificate

/-- An arbitrary valid synthesis shift, extended by zero, contracts the
infinite ℓ² norm. No finite-support assumption is needed. -/
theorem lqNorm_trigSynthesisShift_infinite_le {d : ℕ} (h : Fin d → ℕ)
    (v : (Fin d → ℕ) → ℝ≥0∞) :
    ENNReal.lqNorm 2 (fun u => if trigSynthesisShiftValid u h then v (trigSynthesisSource u h) else 0) ≤
      ENNReal.lqNorm 2 v := by
  let V := {u | trigSynthesisShiftValid u h}
  rw [ENNReal.lqNorm_eq_tsum (by norm_num) (by simp), ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  let a := fun k => v k ^ ((2 : ℝ≥0∞).toReal)
  calc
    _ = ∑' u : V, a (trigSynthesisSource u.val h) := by
      rw [tsum_subtype V (fun u => a (trigSynthesisSource u h))]
      apply tsum_congr
      intro u
      by_cases hu : u ∈ V
      · have hv : trigSynthesisShiftValid u h := hu
        rw [Set.indicator_of_mem hu]
        simp [a, hv]
      · have hv : ¬ trigSynthesisShiftValid u h := hu
        rw [Set.indicator_of_notMem hu]
        simp [hv]
    _ ≤ ∑' k, a k := by
      apply tsum_comp_le_tsum_of_injective (f := fun u : V => trigSynthesisSource u.val h) _ a
      intro u v huv
      exact Subtype.ext (trigSynthesisSource_injOn h u.property v.property huv)

end SparseGridCertificate
