import SparseGridCertificate.HaarAnalysisLpLowerSemi

open MeasureTheory
open scoped ENNReal
namespace SparseGridCertificate
noncomputable section

/-- The square norm of adjacent sums is at most twice the original square
norm, for arbitrary Lp-valued sequences. -/
theorem eLpNorm_adjacentLpSum_square_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ℕ → Lp ℂ p μ) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖(f j + f (j+1)) x‖ₑ)) p μ ≤
      2 * eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖f j x‖ₑ)) p μ := by
  let S (x : X) := ENNReal.lqNorm 2 (fun j => ‖(f j + f (j+1)) x‖ₑ)
  let W (x : X) := ENNReal.lqNorm 2 (fun j => ‖f j x‖ₑ)
  have hS : AEMeasurable S μ := aemeasurable_lqNorm_comp
    (fun j : ℕ => (Lp.aestronglyMeasurable (f j + f (j+1))).eNorm) 2
  have hpoint : ∀ᵐ x ∂μ, S x ≤ 2 * W x := by
    filter_upwards [ae_all_iff.2 (fun j => Lp.coeFn_add (f j) (f (j+1)))] with x hx
    have hb (j : ℕ) : ‖(f j + f (j+1)) x‖ₑ ≤ ‖f j x‖ₑ + ‖f (j+1) x‖ₑ := by
      rw [hx j, Pi.add_apply]
      exact eNorm_add_le _ _
    calc
      _ ≤ ENNReal.lqNorm 2 (fun j => ‖f j x‖ₑ + ‖f (j+1) x‖ₑ) := ENNReal.lqNorm_mono (q := 2) hb
      _ ≤ ENNReal.lqNorm 2 (fun j => ‖f j x‖ₑ) + ENNReal.lqNorm 2 (fun j => ‖f (j+1) x‖ₑ) :=
        ENNReal.lqNorm_add_le (q := 2) (by norm_num) (fun j => ‖f j x‖ₑ) (fun j => ‖f (j+1) x‖ₑ)
      _ ≤ W x + W x := by
        change ENNReal.lqNorm 2 (fun j => ‖f j x‖ₑ) + ENNReal.lqNorm 2 (fun j => ‖f (j+1) x‖ₑ) ≤
          ENNReal.lqNorm 2 (fun j => ‖f j x‖ₑ) + ENNReal.lqNorm 2 (fun j => ‖f j x‖ₑ)
        exact add_le_add le_rfl (ENNReal.lqNorm_shift_le (q := 2) (fun j => ‖f j x‖ₑ))
      _ = _ := by rw [two_mul]
  have h := eLpNorm_mono_eNorm_ae (p := p) (g := fun x => 2 * W x)
    hS.aestronglyMeasurable (hpoint.mono fun x hx => by simpa only [eNorm_eq_self] using hx)
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  rw [eLpNorm_const_mul_ennreal_of_pos hp0] at h
  exact h

end
end SparseGridCertificate
