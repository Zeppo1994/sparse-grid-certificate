import SparseGridCertificate.SamplingNumbersUpper
import SparseGridCertificate.CorrectedSamplingLp
import SparseGridCertificate.CorrectionCost

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

/-- A finite-data linear map with Lp output furnishes an admissible
reconstruction basis for the sampling number. -/
theorem linearSamplingNumber_le_of_finite_reconstruction {d M : ℕ} (p r : ℝ)
    (nodes : Finset (UnitAddTorus (Fin d))) (hcard : nodes.card ≤ M)
    (R : (nodes → ℂ) →ₗ[ℂ] (UnitAddTorus (Fin d) → ℂ))
    (hR : ∀ a, MemLp (R a) (ENNReal.ofReal p) volume)
    (B : ℝ≥0∞) (herr : ∀ f : C(UnitAddTorus (Fin d), ℂ), mixedSobolevNorm p r f ≤ 1 →
      eLpNorm (⇑f - R (fun x => f x.val)) (ENNReal.ofReal p) volume ≤ B) :
    linearSamplingNumber d M p r ≤ B := by
  let X := UnitAddTorus (Fin d)
  let E (i : nodes) : nodes → ℂ := Pi.single i 1
  let Ψ (i : nodes) := (hR (E i)).toLp (R (E i))
  apply linearSamplingNumber_le_of_finset p r nodes hcard Ψ B
  intro f hf
  let a (i : nodes) := f i.val
  have hsum : (∑ i : nodes, a i • E i) = a := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [Pi.single_eq_of_ne h.symm]
    · simp
  have heq : R a = ∑ i : nodes, a i • R (E i) := by
    have he := map_sum R (fun i : nodes => a i • E i) Finset.univ
    simpa only [hsum, map_smul] using he
  have hAE : (∑ i : nodes, a i • (Ψ i : X → ℂ)) =ᵐ[volume] R a := by
    rw [heq]
    exact eventuallyEq_sum fun i _ => (MemLp.coeFn_toLp (hR (E i))).const_smul (a i)
  rw [eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hAE)]
  exact herr f hf

private theorem planar_corrected_level_budget {C : ℕ}
    (hC : 1 + 192 * planarCostSeries ≤ C) (N M : ℕ) (h : C * (N + 1) ^ 1 * 2 ^ N ≤ M) :
    (correctedNodes2 N).card ≤ M := by
  have h₁ := correctedNodes2_card_le N
  have h₂ : (1 + 192 * planarCostSeries) * (N + 1) * (2 : ℝ) ^ N ≤ (M : ℝ) := by
    calc
      _ ≤ (C : ℝ) * (N + 1) * (2 : ℝ) ^ N := by gcongr
      _ ≤ _ := by exact_mod_cast (show C * (N + 1) * 2 ^ N ≤ M by simpa using h)
  exact_mod_cast h₁.trans h₂

private theorem inMixedSobolev_of_unit {d : ℕ} {p r : ℝ} (f : C(UnitAddTorus (Fin d), ℂ))
    (hf : mixedSobolevNorm p r f ≤ 1) : InMixedSobolev p r f :=
  ⟨f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), hf.trans_lt ENNReal.one_lt_top⟩

/-- An upper rate for the linear sampling numbers follows from the actual
planar Haar recovery bound and the verified dyadic site budget. -/
theorem exists_linearSamplingNumber_upper_planar_corrected {p r : ℝ} (hr : 0 ≤ r)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hrec : HaarRecoveryBoundAt p r B correctedSparseGrid2) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      linearSamplingNumber 2 M p r ≤ D * samplingRate 1 r M := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max 1 (1 + 192 * planarCostSeries))
  have hC₀ : 0 < C := by exact_mod_cast ((zero_lt_one.trans_le (le_max_left _ _)).trans hC)
  have hlevel (N M : ℕ) (hN : C * (N + 1) ^ 1 * 2 ^ N ≤ M) :
      linearSamplingNumber 2 M p r ≤ B * recoveryDecay r N := by
    refine linearSamplingNumber_le_of_finite_reconstruction p r (correctedNodes2 N)
      (planar_corrected_level_budget ((le_max_right _ _).trans hC.le) N M hN) (correctedReconstruction2 N) ?_ _ ?_
    · intro a
      exact memLp_correctedSparseGrid_two N _ _
    · intro f hf
      rw [correctedReconstruction2_samples]
      refine (hrec N f (inMixedSobolev_of_unit f hf)).trans ?_
      simpa only [mul_one] using mul_le_mul_right hf (B * recoveryDecay r N)
  obtain ⟨D, hD, h⟩ := exists_linearSamplingNumber_upper_of_level_bounds hC₀ hr hB hlevel
  exact ⟨D, hD, max C 2, h⟩

/-- The same sample budget applies to the actual blended reconstruction. -/
theorem exists_linearSamplingNumber_upper_planar_blended {p r : ℝ} (hr : 0 ≤ r)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hrec : HaarRecoveryBoundAt p r B blendedSparseGrid2) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      linearSamplingNumber 2 M p r ≤ D * samplingRate 1 r M := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max 1 (1 + 192 * planarCostSeries))
  have hC₀ : 0 < C := by exact_mod_cast ((zero_lt_one.trans_le (le_max_left _ _)).trans hC)
  have hlevel (N M : ℕ) (hN : C * (N + 1) ^ 1 * 2 ^ N ≤ M) :
      linearSamplingNumber 2 M p r ≤ B * recoveryDecay r N := by
    refine linearSamplingNumber_le_of_finite_reconstruction p r (correctedNodes2 N)
      (planar_corrected_level_budget ((le_max_right _ _).trans hC.le) N M hN) (blendedReconstruction2 N) ?_ _ ?_
    · intro a
      exact memLp_blendedSparseGrid_two N _ _
    · intro f hf
      rw [blendedReconstruction2_samples]
      refine (hrec N f (inMixedSobolev_of_unit f hf)).trans ?_
      simpa only [mul_one] using mul_le_mul_right hf (B * recoveryDecay r N)
  obtain ⟨D, hD, h⟩ := exists_linearSamplingNumber_upper_of_level_bounds hC₀ hr hB hlevel
  exact ⟨D, hD, max C 2, h⟩

end SparseGridCertificate
