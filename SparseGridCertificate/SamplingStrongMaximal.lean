import SparseGridCertificate.DyadicStrongMaximal
import SparseGridCertificate.SamplingSquare

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)
private abbrev PairTorus := CircleTorus × CircleTorus

/-- The strong maximal majorant for the weighted sampling piece, with the
power needed in the net quadrature estimate. -/
noncomputable def samplingStrongMajorant (r σ : ℝ) (f : X → ℂ) (v : Fin 2 → ℕ) (x : X) : ℝ≥0∞ :=
  productMaximalPower σ
    (fun y => Rd.mixedWeight r v * ‖tensorSamplingPiece2 (v 0) (v 1) f (planarTorusCoordinates.symm y)‖ₑ)
    (planarTorusCoordinates x)

theorem measurable_samplingStrongMajorant (r σ : ℝ) (f : X → ℂ) (v : Fin 2 → ℕ) :
    Measurable (samplingStrongMajorant r σ f v) :=
  (measurable_productMaximalPower σ (((measurable_tensorSamplingPiece2 (v 0) (v 1) f).comp
    planarTorusCoordinates.symm.measurable).eNorm.const_mul _)).comp planarTorusCoordinates.measurable

/-- A sampling piece is a bounded table, so its strong maximal majorant is
finite at every point. -/
theorem samplingStrongMajorant_ne_top (r σ : ℝ) (hσ : 0 < σ) (f : X → ℂ) (v : Fin 2 → ℕ) (x : X) :
    samplingStrongMajorant r σ f v x ≠ ∞ := by
  let T := tensorSamplingPieceTable v f
  let B := ∑ k : DyadicIndex v, ‖T k‖ₑ
  have hB : B ≠ ∞ := ENNReal.sum_ne_top.mpr (fun k _ => eNorm_ne_top)
  have hU (y : X) : ‖tensorSamplingPiece2 (v 0) (v 1) f y‖ₑ ≤ B := by
    rw [← coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2 v f, tensorSamplingPieceList_eq_dyadicTableFunction]
    let k : DyadicIndex v := fun i => dyadicCellIndex (v i) (y i)
    change ‖T k‖ₑ ≤ ∑ j : DyadicIndex v, ‖T j‖ₑ
    exact Finset.single_le_sum (f := fun j : DyadicIndex v => ‖T j‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_univ k)
  let C := (Rd.mixedWeight r v * B) ^ σ
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hσ.le (ENNReal.mul_ne_top (Rd.mixedWeight_ne_top _ _) hB)
  apply ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hσ.le) hC)
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hσ.le)
  exact torusTwoCoordinateMax_le_const _ _ (fun y =>
    ENNReal.rpow_le_rpow (mul_le_mul_right (hU (planarTorusCoordinates.symm y)) _) hσ.le)

/-- The maximal majorants satisfy the same weighted square-norm bound, with
only the constant from the upstream Fefferman–Stein inequality. -/
theorem samplingStrongMajorant_vector_bound {p r σ : ℝ} (hσ : 0 < σ) (hσp : σ < p) (hσ₂ : σ < 2)
    (f : X → ℂ) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun v => samplingStrongMajorant r σ f v x))
        (ENNReal.ofReal p) volume ≤
      ((2 * Torus.periodicFSConst (Fin 1) (ENNReal.ofReal (p / σ)) (ENNReal.ofReal (2 / σ))) ^ (2 : ℕ)) ^ σ⁻¹ *
        trigSquareNorm p r (fun v => tensorSamplingPiece2 (v 0) (v 1) f) := by
  let E := planarTorusCoordinates
  let μ := (volume : Measure CircleTorus).prod (volume : Measure CircleTorus)
  let p₀ := ENNReal.ofReal (p / σ)
  let q₀ := ENNReal.ofReal (2 / σ)
  let t := ENNReal.ofReal σ
  let C := ((2 * Torus.periodicFSConst (Fin 1) p₀ q₀) ^ (2 : ℕ)) ^ σ⁻¹
  let V (v : Fin 2 → ℕ) := tensorSamplingPiece2 (v 0) (v 1) f
  let B (v : Fin 2 → ℕ) (x : X) := Rd.mixedWeight r v * ‖V v x‖ₑ
  let G (v : Fin 2 → ℕ) := B v ∘ E.symm
  let H (v : Fin 2 → ℕ) := productMaximalPower σ (G v)
  let e : ℕ ≃ (Fin 2 → ℕ) := ((finTwoArrowEquiv ℕ).trans Nat.pairEquiv).symm
  have hV (v : Fin 2 → ℕ) : Measurable (V v) := measurable_tensorSamplingPiece2 (v 0) (v 1) f
  have hB (v : Fin 2 → ℕ) : Measurable (B v) := (hV v).eNorm.const_mul _
  have hG (v : Fin 2 → ℕ) : Measurable (G v) := (hB v).comp E.symm.measurable
  have hH (v : Fin 2 → ℕ) : Measurable (H v) := measurable_productMaximalPower σ (hG v)
  have h₀ {s : ℝ} (hs : 1 < s) : (1 : ℝ≥0∞) < ENNReal.ofReal s := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hs) |>.mpr hs
  have hp₀ : 1 < p₀ := h₀ ((one_lt_div hσ).mpr hσp)
  have hq₀ : 1 < q₀ := h₀ ((one_lt_div hσ).mpr hσ₂)
  have hpσ : p₀ * t = ENNReal.ofReal p := by
    have hp := hσ.trans hσp
    rw [← ENNReal.ofReal_mul (div_nonneg hp.le hσ.le), div_mul_cancel₀ _ hσ.ne']
  have hqσ : q₀ * t = 2 := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) hσ.le), div_mul_cancel₀ _ hσ.ne', ENNReal.ofReal_ofNat]
  let gn (j : ℕ) := G (e j)
  let hn (j : ℕ) := H (e j)
  have hh := productMaximalPower_sequence_nat hp₀ ENNReal.ofReal_ne_top hq₀ hσ gn (fun j => hG (e j))
  change eLpNorm (fun y => ENNReal.lqNorm (q₀ * t) (fun j => hn j y)) (p₀ * t) μ ≤
    C * eLpNorm (fun y => ENNReal.lqNorm (q₀ * t) (fun j => gn j y)) (p₀ * t) μ at hh
  rw [hpσ, hqσ] at hh
  have h₁ (x : PairTorus) : ENNReal.lqNorm 2 (fun j => hn j x) = ENNReal.lqNorm 2 (fun j => H j x) :=
    ENNReal.lqNorm_comp_equiv e (fun j => H j x)
  have h₂ (x : PairTorus) : ENNReal.lqNorm 2 (fun j => gn j x) = ENNReal.lqNorm 2 (fun j => G j x) :=
    ENNReal.lqNorm_comp_equiv e (fun j => G j x)
  rw [funext h₁, funext h₂] at hh
  have hE : MeasurePreserving E (volume : Measure X) μ := measurePreserving_planarTorusCoordinates
  have hQ : Measurable (fun y : PairTorus => ENNReal.lqNorm 2 (fun v => H v y)) := measurable_lqNorm_comp hH 2
  have hR : Measurable (fun x : X => ENNReal.lqNorm 2 (fun v => B v x)) := measurable_lqNorm_comp hB 2
  change eLpNorm ((fun y : PairTorus => ENNReal.lqNorm 2 (fun v => H v y)) ∘ E) (ENNReal.ofReal p) volume ≤
    C * trigSquareNorm p r V
  rw [eLpNorm_comp_measurePreserving hQ.aestronglyMeasurable hE, trigSquareNorm_eq_vectorLp p r (hσ.trans hσp) V hV]
  have he : eLpNorm (fun y : PairTorus => ENNReal.lqNorm 2 (fun v => G v y)) (ENNReal.ofReal p) μ =
      eLpNorm (fun x : X => ENNReal.lqNorm 2 (fun v => B v x)) (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving hR.aestronglyMeasurable hE.symm
  rwa [he] at hh

/-- Pointwise power-average estimate in the form applied to each net cell. -/
theorem samplingPiece_cell_power_le_majorant (r σ : ℝ) (hσ : 0 < σ) (j v : Fin 2 → ℕ)
    (f : X → ℂ) (x : X) :
    let A := Set.pi Set.univ (fun i => torusDyadicCell (j i) (dyadicCellIndex (j i) (x i)))
    Rd.mixedWeight r v *
      ((2 : ℝ≥0∞) ^ (∑ i, j i) * ∫⁻ y in A, ‖tensorSamplingPiece2 (v 0) (v 1) f y‖ₑ ^ σ) ^ σ⁻¹ ≤
        samplingStrongMajorant r σ f v x := by
  let V := tensorSamplingPiece2 (v 0) (v 1) f
  let E := planarTorusCoordinates
  have h := dyadicTensorCell_mean_le_torusTwoCoordinateMax j (fun y => ‖V y‖ₑ ^ σ)
    ((measurable_tensorSamplingPiece2 (v 0) (v 1) f).eNorm.pow_const _) x
  have hh := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hσ.le)
  unfold samplingStrongMajorant
  rw [productMaximalPower_const_mul hσ (Rd.mixedWeight_ne_top _ _)]
  exact mul_le_mul_right hh _

end SparseGridCertificate
