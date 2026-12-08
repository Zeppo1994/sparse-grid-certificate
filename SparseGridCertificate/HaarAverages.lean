import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

open Filter MeasureTheory
open scoped ENNReal Topology unitInterval

namespace SparseGridCertificate

noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- One-coordinate dyadic averaging at level `j`, using Tau Ceti's rank
`2 ^ j` projection on the unit interval. -/
def dyadicAverage (j : ℕ) :
    Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I) :=
  TauCeti.unitInterval.dyadicProj 𝕜 p (2 ^ j)

/-- The level-zero Haar block is the constant projection. Each higher block is
the difference of the two consecutive dyadic averages. -/
def haarBlock : ℕ → (Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I))
  | 0 => dyadicAverage 0
  | j + 1 => dyadicAverage (j + 1) - dyadicAverage j

theorem norm_dyadicAverage_le (j : ℕ) :
    ‖(dyadicAverage (𝕜 := 𝕜) (p := p) j)‖ ≤ 1 :=
  TauCeti.unitInterval.norm_dyadicProj_le 𝕜 p (2 ^ j)

/-- One-coordinate telescoping identity underlying the paper's Haar expansion. -/
theorem sum_haarBlock_eq_dyadicAverage (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), haarBlock (𝕜 := 𝕜) (p := p) k = dyadicAverage j := by
  induction j with
  | zero => simp [haarBlock]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, haarBlock]
    abel

end

end SparseGridCertificate
