import SparseGridCertificate.HaarAnalysisZeroAllDimensions
import SparseGridCertificate.HaarAnalysisZeroHilbert

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- The weighted Haar square bound in Proposition 5, in any positive
dimension and throughout its positive-smoothness range. -/
theorem exists_torusTensorHaarSquare_mixedSobolev_bound_pos {d : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (X d))),
      mixedSobolevNorm p r f ≠ ∞ →
        eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
          ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j f x‖ₑ))
          (ENNReal.ofReal p) volume ≤ C * mixedSobolevNorm p r f :=
  ⟨_, torusTensorHaarSquareConstant_ne_top hp hr hr₁ (by decide : 1 < 2),
    fun f hf => torusTensorHaarSquare_le_mixedSobolevNorm hp hr f hf 2 (by decide)⟩

/-- Uniform error of the hyperbolic Haar projection. The constant depends
on the dimension, smoothness and Banach exponent. -/
theorem exists_torusHyperbolicHaarProjection_mixedSobolev_bound_pos {d : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ)
      (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (X d))),
      mixedSobolevNorm p r f ≠ ∞ →
        ‖f - torusHyperbolicHaarProjection ENNReal.ofReal_ne_top N f‖ₑ ≤
          C * recoveryDecay r N * mixedSobolevNorm p r f := by
  let P := ENNReal.ofReal p
  let q := (1 - P⁻¹)⁻¹
  have hp1 : 1 < P := ofReal_one_lt hp
  letI : P.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp1.le
  have hpFin : P ≠ ∞ := ENNReal.ofReal_ne_top
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt P q).1 hpFin.lt_top
  have hqFin : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q P).2 hp1.ne'
  obtain ⟨mp, hmp, hpm⟩ := exists_torusHaarMomentParameter hp1 hpFin
  obtain ⟨mq, hmq, hqm⟩ := exists_torusHaarMomentParameter hq1 hqFin
  exact ⟨_, torusHyperbolicHaarTailConstant_ne_top hp hr hr₁ hmq (by decide : 1 < 2),
    fun N f hf => torusHyperbolicHaarProjection_tail_all_dimensions hp hq1 hqFin hr mp mq
      hmp hmq hpm hqm f hf N 2 (by decide)⟩

/-- Proposition 5 and its dimension extension, including zero smoothness. -/
theorem exists_torusTensorHaarSquare_mixedSobolev_bound {d : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 0 ≤ r) (hr₁ : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (X d))),
      mixedSobolevNorm p r f ≠ ∞ →
        eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ => Rd.mixedWeight r j *
          ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j f x‖ₑ))
          (ENNReal.ofReal p) volume ≤ C * mixedSobolevNorm p r f := by
  rcases hr.eq_or_lt with h | h
  · subst r
    obtain ⟨C, hC, hSquare⟩ := exists_torusTensorHaarSquare_zero_bound (d := d) hp
    refine ⟨C, hC, fun f _ => ?_⟩
    simpa [trig_mixedWeight_eq_ofReal] using hSquare f
  · exact exists_torusTensorHaarSquare_mixedSobolev_bound_pos hp h hr₁

/-- The hyperbolic Haar approximation bound for the full manuscript range
`0 ≤ r < 1` in every positive dimension. -/
theorem exists_torusHyperbolicHaarProjection_mixedSobolev_bound {d : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 0 ≤ r) (hr₁ : r < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ)
      (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (X d))),
      mixedSobolevNorm p r f ≠ ∞ →
        ‖f - torusHyperbolicHaarProjection ENNReal.ofReal_ne_top N f‖ₑ ≤
          C * recoveryDecay r N * mixedSobolevNorm p r f := by
  rcases hr.eq_or_lt with h | h
  · subst r
    obtain ⟨C, hC, hTail⟩ := exists_torusHyperbolicHaarProjection_zero_bound (d := d) hp
    exact ⟨C, hC, fun N f _ => hTail N f⟩
  · exact exists_torusHyperbolicHaarProjection_mixedSobolev_bound_pos hp h hr₁

/-- The zero-smoothness instance of the projection estimate at `p = 2`. -/
theorem exists_torusHyperbolicHaarProjection_zero_two_bound {d : ℕ} :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ)
      (f : Lp ℂ 2 (volume : Measure (X d))),
      ‖f - torusHyperbolicHaarProjection (by norm_num) N f‖ₑ ≤ C * mixedSobolevNorm 2 0 f := by
  obtain ⟨C, hC, h⟩ := exists_torusHyperbolicHaarProjection_tail_Lp (d := d) (p := 2)
    (by norm_num) (by norm_num)
  refine ⟨C, hC, fun N f => ?_⟩
  simpa only [Lp.eNorm_def, mixedSobolevNorm_two_zero f] using h N f

end SparseGridCertificate
