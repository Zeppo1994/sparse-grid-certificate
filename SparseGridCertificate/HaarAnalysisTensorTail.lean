import SparseGridCertificate.HaarAnalysisTailWeights
import SparseGridCertificate.TensorHaarSparseProjection
import SparseGridCertificate.HaarAnalysisTensorReverse

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 600000

/-- The sparse projection residual has no retained Haar levels; every
remaining level is bounded by the recovery factor times its weighted block. -/
theorem torusHyperbolicResidual_block_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {r : ℝ} (hr : 0 ≤ r) (N : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))), ∀ j : Fin (d + 1) → ℕ,
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) j
        (f - torusHyperbolicHaarProjection hp N f) x‖ₑ ≤
        recoveryDecay r N * (Rd.mixedWeight r j *
          ‖torusTensorHaarProjection hp (List.finRange (d + 1)) j f x‖ₑ) := by
  let P := torusHyperbolicHaarProjection hp N f
  have he : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))), ∀ j : Fin (d + 1) → ℕ,
      torusTensorHaarProjection hp (List.finRange (d + 1)) j (f - P) x =
        torusTensorHaarProjection hp (List.finRange (d + 1)) j f x -
          torusTensorHaarProjection hp (List.finRange (d + 1)) j P x := by
    apply ae_all_iff.2
    intro j
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hz : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))),
      (0 : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) x = 0 := Lp.coeFn_zero _ _ _
  filter_upwards [he, hz] with x hx hz j
  rw [hx j, torusTensorHaarProjection_hyperbolic]
  split_ifs with hj
  · simp
  · rw [hz, sub_zero]
    have hj' : N ≤ ∑ i, j i := by omega
    calc
      _ = 1 * ‖torusTensorHaarProjection hp (List.finRange (d + 1)) j f x‖ₑ := by simp
      _ ≤ (recoveryDecay r N * Rd.mixedWeight r j) *
          ‖torusTensorHaarProjection hp (List.finRange (d + 1)) j f x‖ₑ :=
        mul_le_mul_left (one_le_recoveryDecay_mul_mixedWeight hr j hj') _
      _ = _ := by ring

/-- In every dimension, the genuine sparse Haar projection tail is bounded
by the weighted square of the original Haar blocks. -/
theorem torusHyperbolicHaarProjection_tail_le_weightedSquare
    {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q) (hq : q ≠ ∞)
    (mp mq : ℕ) (hmp : 0 < mp) (hmq : 0 < mq)
    (hpm : p ≤ (2 * mp : ℕ)) (hqm : q ≤ (2 * mq : ℕ))
    {r : ℝ} (hr : 0 ≤ r) (N : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ‖f - torusHyperbolicHaarProjection hp N f‖ₑ ≤
      (1 + (torusAxisVectorSquareConstant q mq) ^ (d + 1)) * recoveryDecay r N *
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) j f x‖ₑ)) p volume := by
  let μ : Measure (UnitAddTorus (Fin (d + 1))) := volume
  let R := f - torusHyperbolicHaarProjection hp N f
  let S (x : UnitAddTorus (Fin (d + 1))) := ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ =>
    ‖torusTensorHaarProjection hp (List.finRange (d + 1)) j R x‖ₑ)
  let W (x : UnitAddTorus (Fin (d + 1))) := ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ =>
    Rd.mixedWeight r j * ‖torusTensorHaarProjection hp (List.finRange (d + 1)) j f x‖ₑ)
  have hS : AEMeasurable S μ := aemeasurable_lqNorm_comp
    (fun j : Fin (d + 1) → ℕ => (Lp.aestronglyMeasurable
      (torusTensorHaarProjection hp (List.finRange (d + 1)) j R)).eNorm) 2
  have hpoint : ∀ᵐ x ∂μ, S x ≤ recoveryDecay r N * W x := by
    filter_upwards [torusHyperbolicResidual_block_le hp hr N f] with x hx
    exact (ENNReal.lqNorm_mono hx).trans_eq (ENNReal.lqNorm_const_mul _ _)
  have hbound := eLpNorm_mono_eNorm_ae (p := p) (g := fun x => recoveryDecay r N * W x)
    hS.aestronglyMeasurable (hpoint.mono fun x hx => by simpa only [eNorm_eq_self] using hx)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  rw [eLpNorm_const_mul_ennreal_of_pos (bot_lt_iff_ne_bot.mpr hp0)] at hbound
  have hrev := eLpNorm_le_torusTensorHaarSquare hp1 hp hq1 hq mp mq hmp hmq hpm hqm R
  have he (x : UnitAddTorus (Fin (d + 1))) : S x =
      (∑' u : Fin (d + 1) → ℕ,
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u R x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    dsimp only [S]
    rw [ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
    simp [ENNReal.rpow_two, one_div]
  rw [← funext he, ← Lp.eNorm_def] at hrev
  change ‖R‖ₑ ≤ _
  exact hrev.trans ((mul_le_mul_right hbound _).trans_eq (by ring))

end
end SparseGridCertificate
