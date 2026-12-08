import SparseGridCertificate.HaarAnalysisFractionalAlgebra
import SparseGridCertificate.TrigFractionalMultiplier

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 1500000

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev TLp (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))
private noncomputable abbrev CLp (p : ℝ≥0∞) := Lp ℂ p (volume : Measure CircleTorus)

/-- The tensor product of the normalized one-dimensional fractional multipliers. -/
def mixedFractionalTensorMultiplier {d : ℕ} (r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (k : Fin (d + 1) → ℕ) : TLp d p →L[ℂ] TLp d p :=
  (List.finRange (d + 1)).foldr
    (fun i A => (torusAxisOperator hp i (fractionalAnnulusLp r p hp (k i))).comp A)
    (ContinuousLinearMap.id ℂ _)

/-- The positive and negative fractional tensor multipliers intertwine the
weighted Fourier blocks with the actual fractional derivative blocks. -/
theorem mixedFractionalTensorMultiplier_forward {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (r : ℝ)
    (f g : TLp d (ENNReal.ofReal p)) (hfg : IsMixedFractionalDerivative r f g)
    (k : Fin (d + 1) → ℕ) :
    mixedFractionalTensorMultiplier r (ENNReal.ofReal p) ENNReal.ofReal_ne_top k
      (mixedWeightedFourierBlockLp p r k f) = fourierBlockLp (ENNReal.ofReal p) k g := by
  apply mixedFractionalGraph_forward_block r f g hfg k _
    (fun n => ∏ i, (((max 1 ((n i).natAbs : ℝ) / (2 : ℝ) ^ k i) ^ r : ℝ) : ℂ))
  · intro n
    exact mFourierCoeff_torusTensorOperator_fourierBlock ENNReal.ofReal_ne_top k
      (fun i => fractionalAnnulusLp r _ ENNReal.ofReal_ne_top (k i))
      (fun i m => (((max 1 (m.natAbs : ℝ) / (2 : ℝ) ^ k i) ^ r : ℝ) : ℂ))
      (fun i m hm => fractionalAnnulusLp_fourier r _ ENNReal.ofReal_ne_top (k i) m hm) f n
  · intro n hn
    exact mixedFractional_forward_symbol r k n

theorem mixedFractionalTensorMultiplier_reverse {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (r : ℝ)
    (f g : TLp d (ENNReal.ofReal p)) (hfg : IsMixedFractionalDerivative r f g)
    (k : Fin (d + 1) → ℕ) :
    mixedFractionalTensorMultiplier (-r) (ENNReal.ofReal p) ENNReal.ofReal_ne_top k
      (fourierBlockLp (ENNReal.ofReal p) k g) = mixedWeightedFourierBlockLp p r k f := by
  apply mixedFractionalGraph_reverse_block r f g hfg k _
    (fun n => ∏ i, (((max 1 ((n i).natAbs : ℝ) / (2 : ℝ) ^ k i) ^ (-r) : ℝ) : ℂ))
  · intro n
    exact mFourierCoeff_torusTensorOperator_fourierBlock ENNReal.ofReal_ne_top k
      (fun i => fractionalAnnulusLp (-r) _ ENNReal.ofReal_ne_top (k i))
      (fun i m => (((max 1 (m.natAbs : ℝ) / (2 : ℝ) ^ k i) ^ (-r) : ℝ) : ℂ))
      (fun i m hm => fractionalAnnulusLp_fourier (-r) _ ENNReal.ofReal_ne_top (k i) m hm) g n
  · intro n hn
    exact mixedFractional_reverse_symbol r k n

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar
noncomputable section
set_option maxHeartbeats 1500000

/-- The tensor normalized fractional multiplier inherits a one-dimensional
vector-valued estimate, with one constant per coordinate. -/
theorem mixedFractionalTensorMultiplier_vector_le {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (r : ℝ) (C : ℝ≥0∞)
    (hC : ∀ (k : ℕ → ℕ) (u : ℕ → CLp (ENNReal.ofReal p)),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖fractionalAnnulusLp r _ ENNReal.ofReal_ne_top (k j) (u j) x‖ₑ))
        (ENNReal.ofReal p) volume ≤ C * eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖u j x‖ₑ)) (ENNReal.ofReal p) volume)
    (u : (Fin (d + 1) → ℕ) → TLp d (ENNReal.ofReal p)) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun k =>
      ‖mixedFractionalTensorMultiplier r (ENNReal.ofReal p) ENNReal.ofReal_ne_top k (u k) x‖ₑ))
      (ENNReal.ofReal p) volume ≤ C ^ (d + 1) *
        eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => ‖u k x‖ₑ)) (ENNReal.ofReal p) volume := by
  exact eLpNorm_torusTensorOperator_level_le ENNReal.ofReal_ne_top
    (fractionalAnnulusLp r _ ENNReal.ofReal_ne_top) C hC u

/-- For an actual mixed derivative graph, the manuscript norm and derivative
Lp norm are equivalent uniformly, given the normalized circle vector bounds. -/
theorem exists_mixedFractionalGraph_equivalence_of_circle {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ)
    (A B : ℝ≥0∞) (hA : A ≠ ∞) (hB : B ≠ ∞)
    (hA' : ∀ (k : ℕ → ℕ) (u : ℕ → CLp (ENNReal.ofReal p)),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖fractionalAnnulusLp r _ ENNReal.ofReal_ne_top (k j) (u j) x‖ₑ))
        (ENNReal.ofReal p) volume ≤ A * eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖u j x‖ₑ)) (ENNReal.ofReal p) volume)
    (hB' : ∀ (k : ℕ → ℕ) (u : ℕ → CLp (ENNReal.ofReal p)),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖fractionalAnnulusLp (-r) _ ENNReal.ofReal_ne_top (k j) (u j) x‖ₑ))
        (ENNReal.ofReal p) volume ≤ B * eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖u j x‖ₑ)) (ENNReal.ofReal p) volume) :
    ∃ C D : ℝ≥0∞, C ≠ ∞ ∧ D ≠ ∞ ∧ ∀ (f g : TLp d (ENNReal.ofReal p)),
      IsMixedFractionalDerivative r f g →
        mixedSobolevNorm p r f ≤ C * ‖g‖ₑ ∧ ‖g‖ₑ ≤ D * mixedSobolevNorm p r f := by
  obtain ⟨C, D, hC, hD, hEq⟩ := exists_mixedSobolevNorm_zero_equivalence (d := d) hp
  refine ⟨B ^ (d + 1) * C, D * A ^ (d + 1),
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hB) hC,
    ENNReal.mul_ne_top hD (ENNReal.pow_ne_top hA), ?_⟩
  intro f g hfg
  constructor
  · have h := mixedFractionalTensorMultiplier_vector_le (-r) B hB'
      (fun k => fourierBlockLp (ENNReal.ofReal p) k g)
    simp_rw [mixedFractionalTensorMultiplier_reverse r f g hfg] at h
    rw [← mixedSobolevNorm_eq_weightedBlockSquare (zero_lt_one.trans hp) r f,
      ← mixedSobolevNorm_zero_eq_sharpFourierSquare (zero_lt_one.trans hp) g] at h
    exact h.trans ((mul_le_mul_right (hEq g).1 _).trans_eq (by ring))
  · have h := mixedFractionalTensorMultiplier_vector_le r A hA'
      (fun k => mixedWeightedFourierBlockLp p r k f)
    simp_rw [mixedFractionalTensorMultiplier_forward r f g hfg] at h
    rw [← mixedSobolevNorm_eq_weightedBlockSquare (zero_lt_one.trans hp) r f,
      ← mixedSobolevNorm_zero_eq_sharpFourierSquare (zero_lt_one.trans hp) g] at h
    exact (hEq g).2.trans ((mul_le_mul_right h D).trans_eq (by ring))

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar
noncomputable section

/-- The transformed weighted sharp block has exactly the Fourier coefficients
of the mixed derivative restricted to its frequency box. -/
theorem mFourierCoeff_mixedFractionalTensorMultiplier_weightedBlock {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (r : ℝ) (f : TLp d (ENNReal.ofReal p))
    (k : Fin (d + 1) → ℕ) (n : Fin (d + 1) → ℤ) :
    mFourierCoeff (mixedFractionalTensorMultiplier r (ENNReal.ofReal p) ENNReal.ofReal_ne_top k
      (mixedWeightedFourierBlockLp p r k f)) n =
      if n ∈ frequencyBox k then (mixedFractionalMultiplier r n : ℂ) * mFourierCoeff f n else 0 := by
  rw [mixedWeightedFourierBlockLp, map_smul, Torus.mFourierCoeff_smul]
  rw [show mFourierCoeff (mixedFractionalTensorMultiplier r (ENNReal.ofReal p) ENNReal.ofReal_ne_top k
      (fourierBlockLp (ENNReal.ofReal p) k f)) n = _ from
    mFourierCoeff_torusTensorOperator_fourierBlock ENNReal.ofReal_ne_top k
      (fun i => fractionalAnnulusLp r _ ENNReal.ofReal_ne_top (k i))
      (fun i m => (((max 1 (m.natAbs : ℝ) / (2 : ℝ) ^ k i) ^ r : ℝ) : ℂ))
      (fun i m hm => fractionalAnnulusLp_fourier r _ ENNReal.ofReal_ne_top (k i) m hm) f n]
  by_cases hn : n ∈ frequencyBox k
  · simp only [hn, ↓reduceIte]
    rw [← mul_assoc, mixedFractional_forward_symbol]
  · simp [hn]

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar
noncomputable section

/-- The normalized tensor fractional multiplier has a finite vector-valued
Lp bound, uniformly in all multi-indices. -/
theorem exists_mixedFractionalTensorMultiplier_vector_le {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (u : (Fin (d + 1) → ℕ) → TLp d (ENNReal.ofReal p)),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun k =>
        ‖mixedFractionalTensorMultiplier r (ENNReal.ofReal p) ENNReal.ofReal_ne_top k (u k) x‖ₑ))
        (ENNReal.ofReal p) volume ≤ C * eLpNorm (fun x => ENNReal.lqNorm 2 (fun k => ‖u k x‖ₑ))
          (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hvec⟩ := fractionalAnnulusLp_vector_le r (ofReal_one_lt hp) ENNReal.ofReal_ne_top
  exact ⟨C ^ (d + 1), ENNReal.pow_ne_top hC,
    mixedFractionalTensorMultiplier_vector_le r C hvec⟩

/-- In every positive dimension and for every 1 < p < ∞, the manuscript's
sharp Fourier norm is equivalent to the Lp norm of the actual periodic mixed
fractional derivative whenever the latter exists. -/
theorem exists_mixedFractionalGraph_equivalence {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (r : ℝ) :
    ∃ C D : ℝ≥0∞, C ≠ ∞ ∧ D ≠ ∞ ∧ ∀ (f g : TLp d (ENNReal.ofReal p)),
      IsMixedFractionalDerivative r f g →
        mixedSobolevNorm p r f ≤ C * ‖g‖ₑ ∧ ‖g‖ₑ ≤ D * mixedSobolevNorm p r f := by
  obtain ⟨A, hA, hAvec⟩ := fractionalAnnulusLp_vector_le r (ofReal_one_lt hp) ENNReal.ofReal_ne_top
  obtain ⟨B, hB, hBvec⟩ := fractionalAnnulusLp_vector_le (-r) (ofReal_one_lt hp) ENNReal.ofReal_ne_top
  exact exists_mixedFractionalGraph_equivalence_of_circle hp r A B hA hB hAvec hBvec

end
end SparseGridCertificate
