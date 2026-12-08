import SparseGridCertificate.HaarAnalysisFourierMaximalNorm

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 800000

/-- The weighted Haar square of a finite sharp Fourier sum is controlled
in Lp by the full mixed Fourier square, throughout the p > 1 range. -/
theorem tensorHaarBlock_finite_fourierBlocks_weighted_Lp
    {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 0 ≤ r) (M : ℕ) (hM : 1 < M)
    (f : UnitAddTorus (Fin 2) → ℂ) (K : Finset (Fin 2 → ℕ))
    (F : (Fin 2 → ℕ) → Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin 2))))
    (hF : ∀ k ∈ K, F k =ᵐ[(volume : Measure (UnitAddTorus (Fin 2)))] fourierBlock k f) :
    let μ := (volume : Measure I).prod (volume : Measure I)
    eLpNorm (fun z => ENNReal.lqNorm 2 (fun j : Fin 2 → ℕ => Rd.mixedWeight r j *
      ‖tensorHaarBlock (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top (j 0) (j 1)
        (∑ k ∈ K, torusToSquareLp (F k)) z‖ₑ)) (ENNReal.ofReal p) μ ≤
      ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ 2 *
       (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ 2) * mixedSobolevNorm p r f := by
  let μ := (volume : Measure I).prod (volume : Measure I)
  let ν := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
  let U (j : Fin 2 → ℕ) := tensorHaarBlock (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top (j 0) (j 1)
        (∑ k ∈ K, torusToSquareLp (F k))
  let V (j : Fin 2 → ℕ) := (Lp.aestronglyMeasurable (U j)).mk (U j)
  let A (z : I × I) := ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j * ‖U j z‖ₑ)
  let B (z : I × I) := ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j * ‖V j z‖ₑ)
  let Q (z : CircleTorus × CircleTorus) := ENNReal.lqNorm 2 (fun k : Fin 2 → ℕ =>
      torusCoordinateMax (torusSecondCoordinateMax (fun t => Rd.mixedWeight r k *
        ‖fourierBlock k f (planarTorusCoordinates.symm t)‖ₑ)) z)
  let C := (haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ 2
  let T (z : I × I) : CircleTorus × CircleTorus := (fun _ => intervalToCircle z.1, fun _ => intervalToCircle z.2)
  have hV (j : Fin 2 → ℕ) : Measurable (V j) := (Lp.aestronglyMeasurable (U j)).stronglyMeasurable_mk.measurable
  have hB : Measurable B := measurable_lqNorm_comp (fun j => (hV j).eNorm.const_mul _) 2
  have hQ : Measurable Q := by
    apply measurable_lqNorm_comp
    intro j
    apply measurable_torusCoordinateMax
    apply measurable_torusSecondCoordinateMax
    have hf : Continuous (fourierBlock j f) := by unfold fourierBlock; fun_prop
    exact (hf.measurable.comp planarTorusCoordinates.symm.measurable).eNorm.const_mul _
  have hT : Measurable T := by
    have he : T = planarTorusCoordinates ∘ squareToTorus := rfl
    rw [he]
    exact planarTorusCoordinates.measurable.comp measurePreserving_squareToTorus.measurable
  have hAB : A =ᵐ[μ] B := by
    filter_upwards [ae_all_iff.2 (fun j => (Lp.aestronglyMeasurable (U j)).ae_eq_mk)] with z hz
    dsimp [A, B]
    congr 1
    funext j
    rw [hz j]
  have hpoint := tensorHaarBlock_finite_fourierBlocks_weighted_maximal_pointwise
    ENNReal.ofReal_ne_top hr M hM f K F hF
  have hAB' := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hAB)
  have hsec : ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I), B (x,y) ≤ C * Q (T (x,y)) := by
    filter_upwards [hpoint, hAB'] with y hy he
    filter_upwards [hy, he] with x hx he
    exact he ▸ hx
  have hset : MeasurableSet {z : I × I | B z ≤ C * Q (T z)} :=
    measurableSet_le hB (measurable_const.mul (hQ.comp hT))
  have hprodSwap := (Measure.ae_prod_iff_ae_ae (measurable_swap hset)).2 hsec
  have hprod : ∀ᵐ z ∂μ, B z ≤ C * Q (T z) := by
    have h := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprodSwap
    simpa only [Prod.swap_swap, Set.mem_setOf_eq] using h
  have hmain := eLpNorm_mono_eNorm_ae (p := ENNReal.ofReal p) (g := fun z => C * Q (T z)) hB.aestronglyMeasurable
    (hprod.mono fun z hz => by simpa only [eNorm_eq_self] using hz)
  have hmp : MeasurePreserving T μ ν := measurePreserving_planarTorusCoordinates.comp measurePreserving_squareToTorus
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)),
    show (fun z => Q (T z)) = Q ∘ T from rfl,
    eLpNorm_comp_measurePreserving hQ.aestronglyMeasurable hmp] at hmain
  have hmax := fourierBlock_productMaximal_vectorLp_le (r := r) hp f
  change eLpNorm Q _ ν ≤ _ at hmax
  have heq : eLpNorm A (ENNReal.ofReal p) μ = eLpNorm B (ENNReal.ofReal p) μ := eLpNorm_congr_ae hAB
  change eLpNorm A (ENNReal.ofReal p) μ ≤ _
  rw [heq]
  exact hmain.trans ((mul_le_mul_right hmax C).trans_eq (by ring))

end
end SparseGridCertificate

namespace SparseGridCertificate
open scoped ENNReal
noncomputable section

/-- The constant in the finite Haar/Fourier estimate is finite on
precisely the positive smoothness interval used in Proposition 5. -/
theorem haarFourierFiniteConstant_ne_top {p r : ℝ} (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    {M : ℕ} (hM : 1 < M) :
    ((haarCellMaximalConstant M * ENNReal.almostDiagonalConst r 1) ^ 2 *
      (2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal p) 2) ^ 2) ≠ ∞ := by
  apply ENNReal.mul_ne_top
  · exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (haarCellMaximalConstant_ne_top hM)
      (ENNReal.almostDiagonalConst_ne_top hr (by linarith)))
  · exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (Torus.periodicFSConst_ne_top (ofReal_one_lt hp) ENNReal.ofReal_ne_top (by norm_num)))

end
end SparseGridCertificate
