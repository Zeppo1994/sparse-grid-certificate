import SparseGridCertificate.HaarAnalysisTensorTail

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- A finite even-moment order above a finite Banach exponent. -/
theorem exists_torusHaarMomentParameter {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ m : ℕ, 0 < m ∧ p ≤ (2 * m : ℕ) := by
  have hpR : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  obtain ⟨m, hm⟩ := exists_nat_gt p.toReal
  have hm0 : 0 < m := by
    have h : (0 : ℝ) < m := by linarith
    exact_mod_cast h
  refine ⟨m, hm0, (ENNReal.toReal_le_toReal hp (ENNReal.natCast_ne_top _)).1 ?_⟩
  have h : p.toReal ≤ ((2 * m : ℕ) : ℝ) := by push_cast; nlinarith
  simpa using h

/-- Sparse Haar projection residuals are uniformly bounded on the
unweighted Banach space in every positive dimension. -/
theorem exists_torusHyperbolicHaarProjection_tail_Lp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ) (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))),
      ‖f - torusHyperbolicHaarProjection hp N f‖ₑ ≤ C * ‖f‖ₑ := by
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  letI : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp1.le
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp.lt_top
  have hq : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp1.ne'
  obtain ⟨mp, hmp, hpm⟩ := exists_torusHaarMomentParameter hp1 hp
  obtain ⟨mq, hmq, hqm⟩ := exists_torusHaarMomentParameter hq1 hq
  let C₁ := 1 + (torusAxisVectorSquareConstant q mq) ^ (d + 1)
  let C₂ := (torusAxisVectorSquareConstant p mp) ^ (d + 1)
  have hC₁ : C₁ ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.pow_ne_top (torusAxisVectorSquareConstant_ne_top q hmq)⟩
  have hC₂ : C₂ ≠ ∞ := ENNReal.pow_ne_top (torusAxisVectorSquareConstant_ne_top p hmp)
  refine ⟨C₁ * C₂, ENNReal.mul_ne_top hC₁ hC₂, ?_⟩
  intro N f
  have hw (j : Fin (d + 1) → ℕ) : Rd.mixedWeight 0 j = 1 := by
    rw [trig_mixedWeight_eq_ofReal, zero_mul, Real.rpow_zero, ENNReal.ofReal_one]
  have h := torusHyperbolicHaarProjection_tail_le_weightedSquare hp1 hp hq1 hq mp mq hmp hmq hpm hqm
    (r := 0) le_rfl N f
  simp only [hw, recoveryDecay, neg_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, mul_one, one_mul] at h
  have hu := eLpNorm_torusTensorHaarSquare_tsum_le hp1 hp mp hmp hpm f
  simp only [ENNReal.lqNorm_eq_tsum (q := 2) (by norm_num) (by simp), ENNReal.toReal_ofNat,
    ENNReal.rpow_two, one_div] at h
  exact h.trans ((mul_le_mul' le_rfl hu).trans_eq (mul_assoc _ _ _).symm)

end SparseGridCertificate
