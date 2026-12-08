import SparseGridCertificate.HaarAnalysisFourierProjection

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 800000

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

private theorem mixedSobolevNorm_eq_weightedLpFourierSquare {d : ℕ} {p : ℝ} (hp : 0 < p) (r : ℝ)
    (f : H d (ENNReal.ofReal p)) :
    mixedSobolevNorm p r f = eLpNorm (fun x => ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ =>
      Rd.mixedWeight r j * ‖fourierBlockLp (ENNReal.ofReal p) j f x‖ₑ)) (ENNReal.ofReal p) volume := by
  rw [← trigSquareNorm_fourierBlock, trigSquareNorm_eq_vectorLp p r hp _
    (fun j => (continuous_fourierBlock j f).measurable)]
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.2 (fun j : Fin (d + 1) → ℕ => fourierBlockLp_ae (ENNReal.ofReal p) j f)] with x hx
  exact congrArg (ENNReal.lqNorm 2) (funext fun j => by rw [hx j])

private theorem fourierBlockLp_hyperbolic {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (N : ℕ) (j : Fin (d + 1) → ℕ) (f : H d p) :
    fourierBlockLp p j (torusHyperbolicFourierProjection N f) =
      if (∑ i, j i) ≤ N then fourierBlockLp p j f else 0 := by
  simpa only [fourierBlockCLM_apply] using fourierBlockCLM_hyperbolic hp N j f

/-- The unweighted sharp Fourier square of the hyperbolic projection is no
larger than that of the original function. -/
theorem mixedSobolevNorm_zero_hyperbolicFourier_le {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (N : ℕ) (f : H d (ENNReal.ofReal p)) :
    mixedSobolevNorm p 0 (torusHyperbolicFourierProjection N f) ≤ mixedSobolevNorm p 0 f := by
  rw [mixedSobolevNorm_zero_eq_sharpFourierSquare (zero_lt_one.trans hp),
    mixedSobolevNorm_zero_eq_sharpFourierSquare (zero_lt_one.trans hp)]
  let P := torusHyperbolicFourierProjection N f
  let S (x : X d) := ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ =>
    ‖fourierBlockLp (ENNReal.ofReal p) j P x‖ₑ)
  have hS : AEMeasurable S volume := aemeasurable_lqNorm_comp
    (fun j : Fin (d + 1) → ℕ => (Lp.aestronglyMeasurable (fourierBlockLp (ENNReal.ofReal p) j P)).eNorm) 2
  apply eLpNorm_mono_eNorm_ae hS.aestronglyMeasurable
  filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) (volume : Measure (X d))] with x hx
  simp only [eNorm_eq_self]
  apply ENNReal.lqNorm_mono
  intro j
  rw [fourierBlockLp_hyperbolic ENNReal.ofReal_ne_top N j f]
  split_ifs <;> simp [hx]

/-- The residual sharp square has only omitted blocks and hence carries the
hyperbolic weighted tail factor. -/
theorem mixedSobolevNorm_zero_hyperbolicFourierResidual_le {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) {r : ℝ} (hr : 0 ≤ r)
    (N : ℕ) (f : H d (ENNReal.ofReal p)) :
    mixedSobolevNorm p 0 (f - torusHyperbolicFourierProjection N f) ≤
      recoveryDecay r N * mixedSobolevNorm p r f := by
  rw [mixedSobolevNorm_zero_eq_sharpFourierSquare (zero_lt_one.trans hp),
    mixedSobolevNorm_eq_weightedLpFourierSquare (zero_lt_one.trans hp) r f]
  let P := torusHyperbolicFourierProjection N f
  let R := f - P
  let S (x : X d) := ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ =>
    ‖fourierBlockLp (ENNReal.ofReal p) j R x‖ₑ)
  let W (x : X d) := ENNReal.lqNorm 2 (fun j : Fin (d + 1) → ℕ =>
    Rd.mixedWeight r j * ‖fourierBlockLp (ENNReal.ofReal p) j f x‖ₑ)
  have hS : AEMeasurable S volume := aemeasurable_lqNorm_comp
    (fun j : Fin (d + 1) → ℕ => (Lp.aestronglyMeasurable (fourierBlockLp (ENNReal.ofReal p) j R)).eNorm) 2
  have he : ∀ᵐ x ∂(volume : Measure (X d)), ∀ j : Fin (d + 1) → ℕ,
      fourierBlockLp (ENNReal.ofReal p) j R x =
        fourierBlockLp (ENNReal.ofReal p) j f x - fourierBlockLp (ENNReal.ofReal p) j P x := by
    apply ae_all_iff.2
    intro j
    have hR : fourierBlockLp (ENNReal.ofReal p) j R =
        fourierBlockLp (ENNReal.ofReal p) j f - fourierBlockLp (ENNReal.ofReal p) j P := by
      rw [← fourierBlockCLM_apply, show R = f - P from rfl, map_sub,
        fourierBlockCLM_apply, fourierBlockCLM_apply]
    rw [hR]
    exact Lp.coeFn_sub _ _
  have hpoint : ∀ᵐ x ∂(volume : Measure (X d)), S x ≤ recoveryDecay r N * W x := by
    filter_upwards [he, Lp.coeFn_zero ℂ (ENNReal.ofReal p) (volume : Measure (X d))] with x hx hz
    simp only [Pi.zero_apply] at hz
    have hb (j : Fin (d + 1) → ℕ) :
        ‖fourierBlockLp (ENNReal.ofReal p) j R x‖ₑ ≤
          recoveryDecay r N * (Rd.mixedWeight r j * ‖fourierBlockLp (ENNReal.ofReal p) j f x‖ₑ) := by
      rw [hx j, fourierBlockLp_hyperbolic ENNReal.ofReal_ne_top N j f]
      split_ifs with hj
      · simp
      · rw [hz, sub_zero]
        have hj' : N ≤ ∑ i, j i := by omega
        calc
          _ = 1 * ‖fourierBlockLp (ENNReal.ofReal p) j f x‖ₑ := by simp
          _ ≤ (recoveryDecay r N * Rd.mixedWeight r j) * ‖fourierBlockLp (ENNReal.ofReal p) j f x‖ₑ :=
            mul_le_mul_left (one_le_recoveryDecay_mul_mixedWeight hr j hj') _
          _ = _ := by ring
    exact (ENNReal.lqNorm_mono hb).trans_eq (ENNReal.lqNorm_const_mul _ _)
  have h := eLpNorm_mono_eNorm_ae (p := ENNReal.ofReal p) (g := fun x => recoveryDecay r N * W x)
    hS.aestronglyMeasurable (hpoint.mono fun x hx => by simpa only [eNorm_eq_self] using hx)
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp))] at h
  exact h

/-- Hyperbolic Fourier projections are uniformly bounded on Lp for 1<p<∞. -/
theorem exists_torusHyperbolicFourierProjection_Lp_bound {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ N (f : H d (ENNReal.ofReal p)),
      ‖torusHyperbolicFourierProjection N f‖ₑ ≤ C * ‖f‖ₑ := by
  obtain ⟨C, D, hC, hD, hEq⟩ := exists_mixedSobolevNorm_zero_equivalence (d := d) hp
  refine ⟨D * C, ENNReal.mul_ne_top hD hC, ?_⟩
  intro N f
  exact ((hEq _).2.trans (mul_le_mul_right (mixedSobolevNorm_zero_hyperbolicFourier_le hp N f) D)).trans
    ((mul_le_mul_right (hEq f).1 D).trans_eq (by ring))

/-- The sharp hyperbolic Fourier projection has the manuscript's weighted
tail decay in all positive dimensions. -/
theorem exists_torusHyperbolicFourierProjection_tail {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {r : ℝ} (hr : 0 ≤ r) N (f : H d (ENNReal.ofReal p)),
      ‖f - torusHyperbolicFourierProjection N f‖ₑ ≤
        C * recoveryDecay r N * mixedSobolevNorm p r f := by
  obtain ⟨_, D, _, hD, hEq⟩ := exists_mixedSobolevNorm_zero_equivalence (d := d) hp
  refine ⟨D, hD, ?_⟩
  intro r hr N f
  exact ((hEq _).2.trans (mul_le_mul_right (mixedSobolevNorm_zero_hyperbolicFourierResidual_le hp hr N f) D)).trans_eq (by ring)

end
end SparseGridCertificate
