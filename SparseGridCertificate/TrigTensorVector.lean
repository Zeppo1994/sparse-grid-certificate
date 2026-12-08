import SparseGridCertificate.TrigSharpSampling
import TauCeti.MeasureTheory.Function.Lp.Iterated
import SparseGridCertificate.TensorSamplingBands

open MeasureTheory AddCircle
open scoped ENNReal

namespace SparseGridCertificate

variable {Z : Type*} [MeasurableSpace Z]

/-- The hierarchy-difference square function in a circle fiber of a product. -/
noncomputable def trigProductDifferenceSquare (j : ℕ → ℕ)
    (f : ℕ → UnitAddCircle × Z → ℂ) (w : UnitAddCircle × Z) : ℝ≥0∞ :=
  (∑' i, ‖trigDifference (j i) (fun x => f i (x, w.2)) w.1‖ₑ ^ 2) ^ (2⁻¹ : ℝ)

/-- The weighted Peetre square function in a circle fiber of a product. -/
noncomputable def trigProductPeetreSquare (a : ℝ) (j k : ℕ → ℕ)
    (f : ℕ → UnitAddCircle × Z → ℂ) (w : UnitAddCircle × Z) : ℝ≥0∞ :=
  (∑' i, (ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a) *
    trigCirclePeetre (k i) a (fun x => f i (x, w.2)) w.1) ^ 2) ^ (2⁻¹ : ℝ)

/-- Integrating the one-axis bound over the other coordinates preserves its
constant. The measurability assumptions are automatic for the finite
trigonometric polynomials used in the sparse-grid proof. -/
theorem trigDifference_product_vector_peetre_le (p a : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (m : ℕ) (hm : 1 ≤ m)
    (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) (η : Measure Z) [SFinite η] :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j k : ℕ → ℕ) (f : ℕ → UnitAddCircle × Z → ℂ),
      AEStronglyMeasurable (trigProductDifferenceSquare j f) ((haarAddCircle : Measure UnitAddCircle).prod η) →
      AEStronglyMeasurable (trigProductPeetreSquare a j k f) ((haarAddCircle : Measure UnitAddCircle).prod η) →
      AEStronglyMeasurable (trigProductPeetreSquare a (fun i => j i - 1) k f) ((haarAddCircle : Measure UnitAddCircle).prod η) →
      eLpNorm (trigProductDifferenceSquare j f) (ENNReal.ofReal p) ((haarAddCircle : Measure UnitAddCircle).prod η) ≤
        B * (eLpNorm (trigProductPeetreSquare a j k f) (ENNReal.ofReal p) ((haarAddCircle : Measure UnitAddCircle).prod η) +
          eLpNorm (trigProductPeetreSquare a (fun i => j i - 1) k f) (ENNReal.ofReal p) ((haarAddCircle : Measure UnitAddCircle).prod η)) := by
  obtain ⟨B, hB, hslice⟩ := trigDifference_vector_peetre_le p a hp ha m hm hpm
  refine ⟨B, hB, ?_⟩
  intro j k f hU hV hW
  let U := trigProductDifferenceSquare j f
  let V := trigProductPeetreSquare a j k f
  let W := trigProductPeetreSquare a (fun i => j i - 1) k f
  have hsection (z : Z) :
      eLpNorm (fun x => U (x, z)) (ENNReal.ofReal p) haarAddCircle ≤
        B * (eLpNorm (fun x => V (x, z)) (ENNReal.ofReal p) haarAddCircle +
          eLpNorm (fun x => W (x, z)) (ENNReal.ofReal p) haarAddCircle) :=
    hslice j k (fun i x => f i (x, z))
  have hmono : eLpNorm (fun z => eLpNorm (fun x => U (x, z)) (ENNReal.ofReal p) haarAddCircle)
      (ENNReal.ofReal p) η ≤ eLpNorm (fun z => B *
        (eLpNorm (fun x => V (x, z)) (ENNReal.ofReal p) haarAddCircle +
          eLpNorm (fun x => W (x, z)) (ENNReal.ofReal p) haarAddCircle)) (ENNReal.ofReal p) η := by
    apply eLpNorm_mono_eNorm hU.eLpNorm_prod_left
    intro z
    simpa only [eNorm_eq_self] using hsection z
  rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)] at hmono
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hU,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hV,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hW]
  refine hmono.trans (mul_le_mul_right ?_ B)
  exact eLpNorm_add_le Fact.out

/-- The Peetre supremum varies measurably in a circle point and an
independent continuous circle parameter. -/
theorem measurable_trigCirclePeetre_section (k : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (f : UnitAddCircle × UnitAddCircle → ℂ) (hf : Continuous f) :
    Measurable (fun w : UnitAddCircle × UnitAddCircle =>
      trigCirclePeetre k a (fun x => f (x, w.2)) w.1) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let F : E × UnitAddCircle → ℝ≥0∞ := fun w =>
    periodicPeetre k a (fun y => f (((y 0 : ℝ) : UnitAddCircle), w.2)) w.1
  have hF : Measurable F := by
    apply LowerSemicontinuous.measurable
    unfold F periodicPeetre
    apply lowerSemicontinuous_iSup
    intro y
    have hv : Continuous (fun w : E × UnitAddCircle => ‖f (((y 0 : ℝ) : UnitAddCircle), w.2)‖ₑ) :=
      (hf.comp (continuous_const.prodMk continuous_snd)).enorm
    have hw : Continuous (fun w : E × UnitAddCircle =>
        ((1 + (2 : ℝ≥0∞) ^ k * ‖w.1 - y‖ₑ) ^ a)⁻¹) := by
      apply continuous_inv.comp
      apply ENNReal.continuous_rpow_const.comp
      exact continuous_const.add ((ENNReal.continuous_const_mul
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).comp ((continuous_fst.sub continuous_const).enorm))
    apply (hv.ennreal_mul hw ?_ ?_).lowerSemicontinuous
    · intro w
      right
      apply ENNReal.inv_ne_top.mpr
      exact (ENNReal.rpow_pos_of_nonneg (zero_lt_one.trans_le le_self_add) ha).ne'
    · intro w
      exact Or.inr eNorm_ne_top
  have hl : Continuous trigRealLinePoint := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => continuous_id)
  have he : Measurable (fun x : UnitAddCircle => trigRealLinePoint (AddCircle.equivIco 1 0 x)) :=
    hl.measurable.comp (measurable_subtypeVal.comp ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable))
  have hh := hF.comp ((he.comp measurable_fst).prodMk measurable_snd)
  exact hh

/-- The weighted product Peetre square function is measurable for continuous
input families. -/
theorem measurable_trigProductPeetreSquare (a : ℝ) (ha : 0 ≤ a) (j k : ℕ → ℕ)
    (f : ℕ → UnitAddCircle × UnitAddCircle → ℂ) (hf : ∀ i, Continuous (f i)) :
    Measurable (trigProductPeetreSquare a j k f) := by
  unfold trigProductPeetreSquare
  apply Measurable.pow_const
  apply Measurable.tsum
  intro i
  exact ((measurable_trigCirclePeetre_section (k i) a ha (f i) (hf i)).const_mul _).pow_const 2

/-- The exact sampled hierarchy difference is jointly continuous for a
continuous input on a two-circle product. -/
theorem continuous_trigDifference_section (j : ℕ) (f : UnitAddCircle × UnitAddCircle → ℂ)
    (hf : Continuous f) : Continuous (fun w : UnitAddCircle × UnitAddCircle =>
      trigDifference j (fun x => f (x, w.2)) w.1) := by
  have hI (l : ℕ) : Continuous (fun w : UnitAddCircle × UnitAddCircle =>
      trigInterpolant l (fun x => f (x, w.2)) w.1) := by
    unfold trigInterpolant trigSampleCoeff
    fun_prop
  by_cases hj : j = 0
  · simp only [trigDifference, hj, if_true]
    exact hI 0
  · simp only [trigDifference, hj, if_false]
    exact (hI j).sub (hI (j - 1))

/-- The product square function of actual trigonometric hierarchy differences
is measurable for continuous input families. -/
theorem measurable_trigProductDifferenceSquare (j : ℕ → ℕ)
    (f : ℕ → UnitAddCircle × UnitAddCircle → ℂ) (hf : ∀ i, Continuous (f i)) :
    Measurable (trigProductDifferenceSquare j f) := by
  unfold trigProductDifferenceSquare
  apply Measurable.pow_const
  apply Measurable.tsum
  intro i
  exact ((continuous_trigDifference_section (j i) (f i) (hf i)).enorm.measurable).pow_const 2

/-- The actual hierarchy vector bound on two circle coordinates, with all
measurability discharged for continuous input families. -/
theorem trigDifference_twoCircle_vector_peetre_le (p a : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (m : ℕ) (hm : 1 ≤ m)
    (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (j k : ℕ → ℕ)
      (f : ℕ → UnitAddCircle × UnitAddCircle → ℂ), (∀ i, Continuous (f i)) →
      eLpNorm (trigProductDifferenceSquare j f) (ENNReal.ofReal p)
          ((haarAddCircle : Measure UnitAddCircle).prod haarAddCircle) ≤
        B * (eLpNorm (trigProductPeetreSquare a j k f) (ENNReal.ofReal p)
            ((haarAddCircle : Measure UnitAddCircle).prod haarAddCircle) +
          eLpNorm (trigProductPeetreSquare a (fun i => j i - 1) k f) (ENNReal.ofReal p)
            ((haarAddCircle : Measure UnitAddCircle).prod haarAddCircle)) := by
  obtain ⟨B, hB, h⟩ := trigDifference_product_vector_peetre_le p a hp ha m hm hpm
    (haarAddCircle : Measure UnitAddCircle)
  refine ⟨B, hB, ?_⟩
  intro j k f hf
  exact h j k f (measurable_trigProductDifferenceSquare j f hf).aestronglyMeasurable
    (measurable_trigProductPeetreSquare a ha j k f hf).aestronglyMeasurable
    (measurable_trigProductPeetreSquare a ha (fun i => j i - 1) k f hf).aestronglyMeasurable

/-- The circle Peetre function in a coordinate section is exactly the
axis Peetre operator used by the tensor maximal theorem. -/
theorem trigCirclePeetre_eq_torusAxisPeetre {d : ℕ} (i : Fin d) (k : ℕ) (a : ℝ)
    (g : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    trigCirclePeetre k a (fun z => g (Function.update x i z)) (x i) =
      torusAxisPeetre i k a (fun z => ‖g z‖ₑ) x := by
  rfl

end SparseGridCertificate
