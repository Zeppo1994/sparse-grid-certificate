import SparseGridCertificate.FourierSharpBlockSynthesis
import SparseGridCertificate.HaarAnalysisFractionalTransfer

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ) :=
  Lp ℂ (ENNReal.ofReal p) (volume : Measure (X d))

/-- The manuscript's mixed Sobolev classes are exactly the domain of the
classical product fractional derivative on periodic Lp. The derivative is
unique and has Fourier multiplier `∏ i, (max 1 |n i|)^r`. -/
theorem mixedSobolevNorm_finite_iff_existsUnique_mixedFractionalDerivative {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ) (f : H d p) :
    mixedSobolevNorm p r f < ∞ ↔ ∃! g : H d p, IsMixedFractionalDerivative r f g := by
  constructor
  · intro hf
    let B (k : Fin (d + 1) → ℕ) := mixedFractionalTensorMultiplier r (ENNReal.ofReal p)
      ENNReal.ofReal_ne_top k (mixedWeightedFourierBlockLp p r k f)
    have hB (k : Fin (d + 1) → ℕ) (n : Fin (d + 1) → ℤ) :
        mFourierCoeff (B k) n =
          if n ∈ frequencyBox k then (mixedFractionalMultiplier r n : ℂ) * mFourierCoeff f n else 0 :=
      mFourierCoeff_mixedFractionalTensorMultiplier_weightedBlock r f k n
    obtain ⟨C, hC, hvec⟩ := exists_mixedFractionalTensorMultiplier_vector_le (d := d) hp r
    have hfinite : eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => ‖B k x‖ₑ)) (ENNReal.ofReal p) volume < ∞ := by
      have h := hvec (fun k => mixedWeightedFourierBlockLp p r k f)
      rw [← mixedSobolevNorm_eq_weightedBlockSquare (zero_lt_one.trans hp) r f] at h
      exact h.trans_lt (ENNReal.mul_lt_top hC.lt_top hf)
    obtain ⟨g, hg⟩ := exists_Lp_of_sharpFourierBlocks hp B
      (fun k n hn => (hB k n).trans (ite_eq_right hn)) hfinite
    have hfg : IsMixedFractionalDerivative r f g := by
      intro n
      let k := ((frequencyBoxEquiv (d + 1)).symm n).1
      have hn : n ∈ frequencyBox k := by
        have h : ((frequencyBoxEquiv (d + 1)).symm n).2.val = n :=
          (frequencyBoxEquiv (d + 1)).apply_symm_apply n
        exact (congrArg (fun z => z ∈ frequencyBox k) h).mp
          ((frequencyBoxEquiv (d + 1)).symm n).2.2
      exact (hg k n hn).trans ((hB k n).trans (ite_eq_left hn))
    refine ⟨g, hfg, fun z hz => ?_⟩
    exact IsMixedFractionalDerivative.unique hz hfg
  · rintro ⟨g, hfg, _⟩
    obtain ⟨C, _, hC, _, h⟩ := exists_mixedFractionalGraph_equivalence (d := d) hp r
    exact (h f g hfg).1.trans_lt (ENNReal.mul_lt_top hC.lt_top (by finiteness))

end SparseGridCertificate
