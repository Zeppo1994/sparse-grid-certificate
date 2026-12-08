import SparseGridCertificate.HaarAnalysisTensorFourierFinite
import SparseGridCertificate.TensorSamplingSquare

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 600000

/-- The weighted square of a finite sharp Fourier sum is controlled by the
vector of iterated ordinary directional maximal functions. -/
theorem torusTensorHaarProjection_finite_weighted_pointwise {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {r : ℝ} (hr : 0 ≤ r) (M : ℕ) (hM : 1 < M)
    (f : UnitAddTorus (Fin (d + 1)) → ℂ) (K : Finset (Fin (d + 1) → ℕ))
    (F : (Fin (d + 1) → ℕ) → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (hF : ∀ k ∈ K, F k =ᵐ[volume] fourierBlock k f) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (d + 1)))),
      ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
        ‖torusTensorHaarProjection hp (List.finRange (d + 1)) j (∑ k ∈ K, F k) x‖ₑ) ≤
      (haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ (d + 1) *
        ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ => torusAxesMax (List.finRange (d + 1))
          (fun x => Rd.mixedWeight r k * ‖fourierBlock k f x‖ₑ) x) := by
  have hh (j : Fin (d + 1) → ℕ) := torusTensorHaarProjection_finite_fourierBlocks_ae_le hp j M hM f K F hF
  filter_upwards [ae_all_iff.2 hh] with x hx
  let C := haarCellMaximalConstant M
  let V (k : Fin (d + 1) → ℕ) := torusAxesMax (List.finRange (d + 1)) (fun x => ‖fourierBlock k f x‖ₑ) x
  have hu (j : Fin (d + 1) → ℕ) :
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) j (∑ k ∈ K, F k) x‖ₑ ≤
        C ^ (d + 1) * ∑' k, (∏ i, samplingBandFactor 0 (j i) (k i)) * V k := by
    have H := hx j
    simp only [← haarBandFactor_eq_samplingBandFactor] at H ⊢
    exact H.trans (mul_le_mul_right (ENNReal.sum_le_tsum K) _)
  refine (sampling_weighted_lqNorm_le (a := 0) hr (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu).trans_eq ?_
  simp only [sub_zero]
  congr 1
  apply congrArg (ENNReal.lqNorm 2)
  funext k
  rw [torusAxesMax_const_mul (List.finRange (d + 1)) (Rd.mixedWeight_ne_top _ _)]

/-- Integrated finite-sum estimate in arbitrary positive dimension. -/
theorem torusTensorHaarProjection_finite_weighted_Lp {d : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 0 ≤ r) (M : ℕ) (hM : 1 < M)
    (f : UnitAddTorus (Fin (d + 1)) → ℂ) (K : Finset (Fin (d + 1) → ℕ))
    (F : (Fin (d + 1) → ℕ) → Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (hF : ∀ k ∈ K, F k =ᵐ[volume] fourierBlock k f) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
      ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j (∑ k ∈ K, F k) x‖ₑ))
      (ENNReal.ofReal p) volume ≤
      ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ (d + 1) *
       (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ (d + 1)) * mixedSobolevNorm p r f := by
  let X := UnitAddTorus (Fin (d + 1))
  let is := List.finRange (d + 1)
  let U := ∑ k ∈ K, F k
  let G (j : Fin (d + 1) → ℕ) (x : X) := Rd.mixedWeight r j * ‖fourierBlock j f x‖ₑ
  let V (j : Fin (d + 1) → ℕ) := torusAxesMax is (G j)
  let C := (haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ (d + 1)
  let D := (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ (d + 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hFmeas (j : Fin (d + 1) → ℕ) : Measurable (fourierBlock j f) := (continuous_fourierBlock j f).measurable
  have hG (j : Fin (d + 1) → ℕ) : Measurable (G j) := (hFmeas j).eNorm.const_mul _
  have hSq : AEMeasurable (fun x : X => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ =>
      Rd.mixedWeight r j * ‖torusTensorHaarProjection ENNReal.ofReal_ne_top is j U x‖ₑ)) volume :=
    aemeasurable_lqNorm_comp (fun j : Fin (d + 1) → ℕ =>
      ((Lp.aestronglyMeasurable (torusTensorHaarProjection ENNReal.ofReal_ne_top is j U)).eNorm).const_mul _) 2
  have hpoint := torusTensorHaarProjection_finite_weighted_pointwise ENNReal.ofReal_ne_top hr M hM f K F hF
  have hmain := eLpNorm_mono_eNorm_ae (p := ENNReal.ofReal p)
    (g := fun x : X => C * ENNReal.lqNorm 2 (fun j => V j x)) hSq.aestronglyMeasurable
    (hpoint.mono fun x hx => by simpa only [eNorm_eq_self] using hx)
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp0)] at hmain
  letI : Infinite (Fin (d + 1) → ℕ) := Infinite.of_injective (fun n _ => n) (fun _ _ h => congrFun h 0)
  obtain ⟨de⟩ := nonempty_denumerable (Fin (d + 1) → ℕ)
  letI : Denumerable (Fin (d + 1) → ℕ) := de
  let e : ℕ ≃ (Fin (d + 1) → ℕ) := (Denumerable.eqv (Fin (d + 1) → ℕ)).symm
  have hv := torusAxesMax_sequence_bound is (ofReal_one_lt hp) ENNReal.ofReal_ne_top
    (show (1 : ℝ≥0∞) < 2 by norm_num) (fun n => G (e n)) (fun n => hG (e n))
  have hlen : is.length = d + 1 := List.length_finRange
  rw [hlen] at hv
  change eLpNorm (fun x : X => ENNReal.lqNorm 2 (fun n => V (e n) x)) _ _ ≤
    D * eLpNorm (fun x : X => ENNReal.lqNorm 2 (fun n => G (e n) x)) _ _ at hv
  have he1 (x : X) : ENNReal.lqNorm 2 (fun n => V (e n) x) = ENNReal.lqNorm 2 (fun j => V j x) :=
    ENNReal.lqNorm_comp_equiv e (fun j => V j x)
  have he2 (x : X) : ENNReal.lqNorm 2 (fun n => G (e n) x) = ENNReal.lqNorm 2 (fun j => G j x) :=
    ENNReal.lqNorm_comp_equiv e (fun j => G j x)
  rw [funext he1, funext he2, ← trigSquareNorm_eq_vectorLp p r hp0 _ hFmeas, trigSquareNorm_fourierBlock] at hv
  exact hmain.trans ((mul_le_mul_right hv C).trans_eq (by ring))

end
end SparseGridCertificate
