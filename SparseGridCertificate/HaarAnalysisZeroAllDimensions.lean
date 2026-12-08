import SparseGridCertificate.HaarAnalysisZeroTensorDual
import SparseGridCertificate.HaarAnalysisProjectionBounds

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- The manuscript's sharp Fourier norm at zero smoothness is equivalent
to the Lp norm in every positive dimension. -/
theorem exists_mixedSobolevNorm_zero_equivalence {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ C D : ℝ≥0∞, C ≠ ∞ ∧ D ≠ ∞ ∧ ∀ (f : Lp ℂ (ENNReal.ofReal p)
      (volume : Measure (UnitAddTorus (Fin (d + 1))))),
      mixedSobolevNorm p 0 f ≤ C * ‖f‖ₑ ∧ ‖f‖ₑ ≤ D * mixedSobolevNorm p 0 f := by
  let P := ENNReal.ofReal p
  let q := (1 - P⁻¹)⁻¹
  have hp1 : 1 < P := ofReal_one_lt hp
  have hpFin : P ≠ ∞ := ENNReal.ofReal_ne_top
  letI : P.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp1.le
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt P q).1 hpFin.lt_top
  have hqFin : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q P).2 hp1.ne'
  letI : Fact (1 ≤ q) := ⟨le_of_lt hq1⟩
  obtain ⟨Cp, hCp, hpUpper⟩ := exists_sharpFourierSquare_upper_all_dimensions_of_circle (d := d) hpFin
    (exists_sharpFourierSquare_upper hp1 hpFin)
  obtain ⟨Cq, hCq, hqUpper⟩ := exists_sharpFourierSquare_upper_all_dimensions_of_circle (d := d) hqFin
    (exists_sharpFourierSquare_upper hq1 hqFin)
  refine ⟨Cp, 1 + Cq, hCp, ENNReal.add_ne_top.mpr ⟨by simp, hCq⟩, ?_⟩
  intro f
  constructor
  · rw [mixedSobolevNorm_zero_eq_sharpFourierSquare (zero_lt_one.trans hp) f]
    exact hpUpper f
  · have hF := eLpNorm_le_sharpFourierSquare hp1 hpFin hq1 hqFin Cp Cq hCp hCq hpUpper hqUpper f
    rw [← mixedSobolevNorm_zero_eq_sharpFourierSquare (zero_lt_one.trans hp) f, ← Lp.eNorm_def] at hF
    exact hF

/-- The zero-smoothness endpoint of Proposition 5, in every positive
dimension and for all 1 < p < ∞. -/
theorem exists_torusTensorHaarSquare_zero_bound {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : Lp ℂ (ENNReal.ofReal p)
      (volume : Measure (UnitAddTorus (Fin (d + 1))))),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ =>
        ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j f x‖ₑ))
        (ENNReal.ofReal p) volume ≤ C * mixedSobolevNorm p 0 f := by
  have hp1 : 1 < ENNReal.ofReal p := ofReal_one_lt hp
  obtain ⟨_, D, _, hD, hEq⟩ := exists_mixedSobolevNorm_zero_equivalence (d := d) hp
  obtain ⟨m, hm, hpm⟩ := exists_torusHaarMomentParameter hp1 ENNReal.ofReal_ne_top
  let A := (torusAxisVectorSquareConstant (ENNReal.ofReal p) m) ^ (d + 1)
  have hA : A ≠ ∞ := ENNReal.pow_ne_top (torusAxisVectorSquareConstant_ne_top _ hm)
  refine ⟨A * D, ENNReal.mul_ne_top hA hD, ?_⟩
  intro f
  have hH := eLpNorm_torusTensorHaarSquare_tsum_le hp1 ENNReal.ofReal_ne_top m hm hpm f
  have he (x : UnitAddTorus (Fin (d + 1))) : ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ =>
      ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j f x‖ₑ) =
      (∑' j : Fin (d + 1) → ℕ, ‖torusTensorHaarProjection ENNReal.ofReal_ne_top (List.finRange (d + 1)) j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    rw [ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
    simp [one_div]
  rw [← funext he] at hH
  exact hH.trans ((mul_le_mul_right (hEq f).2 A).trans_eq (by ring))

/-- The actual hyperbolic Haar projection satisfies the manuscript's
zero-smoothness tail bound for every 1 < p < ∞ and positive dimension. -/
theorem exists_torusHyperbolicHaarProjection_zero_bound {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ)
      (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin (d + 1))))),
      ‖f - torusHyperbolicHaarProjection ENNReal.ofReal_ne_top N f‖ₑ ≤
        C * recoveryDecay 0 N * mixedSobolevNorm p 0 f := by
  have hp1 : 1 < ENNReal.ofReal p := ofReal_one_lt hp
  obtain ⟨_, D, _, hD, hEq⟩ := exists_mixedSobolevNorm_zero_equivalence (d := d) hp
  obtain ⟨B, hB, htail⟩ := exists_torusHyperbolicHaarProjection_tail_Lp (d := d) hp1 ENNReal.ofReal_ne_top
  refine ⟨B * D, ENNReal.mul_ne_top hB hD, ?_⟩
  intro N f
  have h := (htail N f).trans (mul_le_mul_right (hEq f).2 B)
  simpa [recoveryDecay, mul_assoc] using h

end
end SparseGridCertificate
