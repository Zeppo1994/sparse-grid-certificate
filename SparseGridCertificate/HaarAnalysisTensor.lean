import SparseGridCertificate.HaarAnalysisSigns
import TauCeti.MeasureTheory.Function.Lp.Curry
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal unitInterval

namespace SparseGridCertificate

set_option maxHeartbeats 1000000
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Lift an Lp operator to the second coordinate of the unit square using the
isometric Fubini identification. -/
def liftSecond (hp : p ≠ ∞)
    (L : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) :=
  (Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp).symm
    (L.compLpL p (volume : Measure I)
      ((Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp) f))

/-- The second-coordinate lift has no larger operator bound. -/
theorem norm_liftSecond_le (hp : p ≠ ∞)
    (L : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ‖liftSecond hp L f‖ ≤ ‖L‖ * ‖f‖ := by
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  change ‖E.symm (L.compLpL p (volume : Measure I) (E f))‖ ≤ ‖L‖ * ‖f‖
  rw [E.symm.norm_map]
  calc
    ‖L.compLpL p (volume : Measure I) (E f)‖ ≤
        ‖L.compLpL p (volume : Measure I)‖ * ‖E f‖ :=
      (L.compLpL p (volume : Measure I)).le_opNorm _
    _ ≤ ‖L‖ * ‖f‖ := by
      rw [E.norm_map]
      exact mul_le_mul_of_nonneg_right L.norm_compLpL_le (norm_nonneg _)

/-- The Haar projection in the second coordinate. -/
def haarBlockSecond (hp : p ≠ ∞) (j : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) :=
  liftSecond hp (haarBlock j) f

/-- The finite signed Haar-level transform as a continuous linear map. -/
def signedHaarLevels (ε : ℕ → ℝ) (J : ℕ) :
    Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I) :=
  ∑ j ∈ Finset.range (J + 1), (ε j : 𝕜) • haarBlock j

/-- The sign transform bound is uniform as an operator bound. -/
theorem norm_signedHaarLevels_le (hp1 : 1 < p) (hp : p ≠ ∞)
    (ε : ℕ → ℝ) (hε : ∀ j, |ε j| = 1) (J : ℕ) :
    ‖signedHaarLevels (𝕜 := 𝕜) (p := p) ε J‖ ≤
      2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) := by
  have hr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hC : 0 ≤ 2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) := by
    have := le_max_left p.toReal (p.toReal / (p.toReal - 1))
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  simpa [signedHaarLevels] using norm_sum_signed_haarBlocks_le hp1 hp ε hε J f

/-- A signed Haar transform in the second coordinate obeys the same Lp bound
on the product square. -/
theorem norm_liftSecond_signedHaarLevels_le (hp1 : 1 < p) (hp : p ≠ ∞)
    (ε : ℕ → ℝ) (hε : ∀ j, |ε j| = 1) (J : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ‖liftSecond hp (signedHaarLevels ε J) f‖ ≤
      2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) * ‖f‖ := by
  exact (norm_liftSecond_le hp (signedHaarLevels ε J) f).trans
    (mul_le_mul_of_nonneg_right (norm_signedHaarLevels_le hp1 hp ε hε J) (norm_nonneg _))

/-- Lift an Lp operator to the first coordinate, interchanging the two
iterated Lp spaces through Fubini. -/
def liftFirst (hp : p ≠ ∞)
    (L : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) :=
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  let S := TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp
  E.symm (S.symm (L.compLpL p (volume : Measure I) (S (E f))))

/-- The first-coordinate lift preserves the one-dimensional operator bound. -/
theorem norm_liftFirst_le (hp : p ≠ ∞)
    (L : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ‖liftFirst hp L f‖ ≤ ‖L‖ * ‖f‖ := by
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  let S := TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp
  change ‖E.symm (S.symm (L.compLpL p (volume : Measure I) (S (E f))))‖ ≤ ‖L‖ * ‖f‖
  rw [E.symm.norm_map, S.symm.norm_map]
  calc
    ‖L.compLpL p (volume : Measure I) (S (E f))‖ ≤
        ‖L.compLpL p (volume : Measure I)‖ * ‖S (E f)‖ :=
      (L.compLpL p (volume : Measure I)).le_opNorm _
    _ ≤ ‖L‖ * ‖f‖ := by
      rw [S.norm_map, E.norm_map]
      exact mul_le_mul_of_nonneg_right L.norm_compLpL_le (norm_nonneg _)

/-- Composed signs in the two coordinates obey the product of the one-dimensional
transform constants on the unit square. -/
theorem norm_liftFirst_liftSecond_signed_le (hp1 : 1 < p) (hp : p ≠ ∞)
    (ε δ : ℕ → ℝ) (hε : ∀ j, |ε j| = 1) (hδ : ∀ j, |δ j| = 1) (J K : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ‖liftFirst hp (signedHaarLevels ε J) (liftSecond hp (signedHaarLevels δ K) f)‖ ≤
      (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2 * ‖f‖ := by
  let C : ℝ := 2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)
  have hC : 0 ≤ C := by
    have hr : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
    have := le_max_left p.toReal (p.toReal / (p.toReal - 1))
    dsimp [C]
    linarith
  calc
    ‖liftFirst hp (signedHaarLevels ε J) (liftSecond hp (signedHaarLevels δ K) f)‖ ≤
        ‖signedHaarLevels ε J‖ * ‖liftSecond hp (signedHaarLevels δ K) f‖ :=
      norm_liftFirst_le hp _ _
    _ ≤ C * (C * ‖f‖) := by
      apply mul_le_mul (norm_signedHaarLevels_le hp1 hp ε hε J)
        (norm_liftSecond_signedHaarLevels_le hp1 hp δ hδ K f) (norm_nonneg _) hC
    _ = C ^ 2 * ‖f‖ := by ring

/-- Lifting commutes with finite sums of one-dimensional operators. -/
theorem compLpL_finset_sum (s : Finset ℕ)
    (L : ℕ → (Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))) :
    (∑ j ∈ s, L j).compLpL p (volume : Measure I) =
      ∑ j ∈ s, (L j).compLpL p (volume : Measure I) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply norm_le_zero_iff.mp
    simpa using (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := (volume : Measure I))
      (0 : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I)))
  | @insert j s hj ih =>
    simp [Finset.sum_insert hj, ContinuousLinearMap.add_compLpL, ih]

/-- The second-coordinate lift of a signed transform is the corresponding
finite sum of second-coordinate Haar blocks. -/
theorem liftSecond_signedHaarLevels (hp : p ≠ ∞) (ε : ℕ → ℝ) (J : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    liftSecond hp (signedHaarLevels ε J) f =
      ∑ j ∈ Finset.range (J + 1), (ε j : 𝕜) • haarBlockSecond hp j f := by
  simp [liftSecond, signedHaarLevels, haarBlockSecond, compLpL_finset_sum,
    ContinuousLinearMap.smul_compLpL]
  apply Finset.sum_congr rfl
  intro j hj
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  change E.symm ((ε j : 𝕜) • (haarBlock (𝕜 := 𝕜) (p := p) j).compLpL p
    (volume : Measure I) (E f)) =
    (ε j : 𝕜) • E.symm ((haarBlock (𝕜 := 𝕜) (p := p) j).compLpL p
      (volume : Measure I) (E f))
  exact E.symm.map_smul (ε j : 𝕜) _

/-- The first-coordinate lift of a signed transform is the corresponding
finite sum of first-coordinate Haar blocks. -/
theorem liftFirst_signedHaarLevels (hp : p ≠ ∞) (ε : ℕ → ℝ) (J : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    liftFirst hp (signedHaarLevels ε J) f =
      ∑ j ∈ Finset.range (J + 1), (ε j : 𝕜) • liftFirst hp (haarBlock j) f := by
  simp [liftFirst, signedHaarLevels, compLpL_finset_sum, ContinuousLinearMap.smul_compLpL]
  apply Finset.sum_congr rfl
  intro j hj
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  let S := TauCeti.lpLpComm 𝕜 𝕜 (volume : Measure I) (volume : Measure I) p hp
  simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  change E.symm ((ε j : 𝕜) • S.symm ((haarBlock (𝕜 := 𝕜) (p := p) j).compLpL p
    (volume : Measure I) (S (E f)))) =
    (ε j : 𝕜) • E.symm (S.symm ((haarBlock (𝕜 := 𝕜) (p := p) j).compLpL p
      (volume : Measure I) (S (E f))))
  exact E.symm.map_smul (ε j : 𝕜) _

/-- First-coordinate lifts preserve finite sums in their input. -/
theorem liftFirst_finset_sum (hp : p ≠ ∞)
    (L : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (s : Finset ℕ) (f : ℕ → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    liftFirst hp L (∑ j ∈ s, f j) = ∑ j ∈ s, liftFirst hp L (f j) := by
  simp [liftFirst, map_sum]

/-- First-coordinate lifts preserve scalar multiplication. -/
theorem liftFirst_smul (hp : p ≠ ∞)
    (L : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
    (c : 𝕜) (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    liftFirst hp L (c • f) = c • liftFirst hp L f := by
  simp [liftFirst]

/-- Signed sums of the actual tensor Haar blocks are uniformly bounded on
the product square, independently of both cutoffs. -/
theorem norm_sum_tensorHaar_signed_le (hp1 : 1 < p) (hp : p ≠ ∞)
    (ε δ : ℕ → ℝ) (hε : ∀ j, |ε j| = 1) (hδ : ∀ j, |δ j| = 1) (J K : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ‖∑ j ∈ Finset.range (J + 1), ∑ k ∈ Finset.range (K + 1),
      (ε j : 𝕜) • ((δ k : 𝕜) • liftFirst hp (haarBlock j) (haarBlockSecond hp k f))‖ ≤
      (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)) ^ 2 * ‖f‖ := by
  have h := norm_liftFirst_liftSecond_signed_le hp1 hp ε δ hε hδ J K f
  rw [liftFirst_signedHaarLevels, liftSecond_signedHaarLevels] at h
  simp_rw [liftFirst_finset_sum, liftFirst_smul, Finset.smul_sum] at h
  exact h

end
end SparseGridCertificate
