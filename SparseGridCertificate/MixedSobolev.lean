import FunctionSpaces.Torus.HaarMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- The one-coordinate band in the manuscript's sharp Fourier decomposition.
For level zero the lower endpoint is zero. -/
def frequencyBand (k : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k)).filter
    (fun n => (2 : ℕ) ^ k / 2 ≤ n.natAbs ∧ n.natAbs < (2 : ℕ) ^ k)

theorem mem_frequencyBand (k : ℕ) (n : ℤ) :
    n ∈ frequencyBand k ↔ (2 : ℕ) ^ k / 2 ≤ n.natAbs ∧ n.natAbs < (2 : ℕ) ^ k := by
  rw [frequencyBand, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro hn
    have hu : (n.natAbs : ℤ) < (2 ^ k : ℤ) := by exact_mod_cast hn.2
    exact ⟨by omega, hn⟩

/-- The tensor frequency band `ρ(k)` of the manuscript. -/
def frequencyBox {d : ℕ} (k : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun i => frequencyBand (k i))

theorem mem_frequencyBox {d : ℕ} (k : Fin d → ℕ) (n : Fin d → ℤ) :
    n ∈ frequencyBox k ↔
      ∀ i, (2 : ℕ) ^ k i / 2 ≤ (n i).natAbs ∧ (n i).natAbs < (2 : ℕ) ^ k i := by
  simp [frequencyBox, Fintype.mem_piFinset, mem_frequencyBand]

/-- The sharp Fourier block, using Mathlib's torus characters and coefficients. -/
noncomputable def fourierBlock {d : ℕ} (k : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ n ∈ frequencyBox k, UnitAddTorus.mFourierCoeff f n * UnitAddTorus.mFourier n x

/-- The mixed Sobolev norm from Definition 2, as an extended nonnegative real.
The exponent `p / 2` combines the square root with the outer `Lᵖ` power. -/
noncomputable def mixedSobolevNorm {d : ℕ} (p r : ℝ) (f : UnitAddTorus (Fin d) → ℂ) :
    ℝ≥0∞ :=
  (∫⁻ x, (∑' k : Fin d → ℕ,
    ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ i, k i : ℕ)) * ‖fourierBlock k f x‖ ^ 2)) ^
      (p / 2)) ^ p⁻¹

/-- Membership in the manuscript's dominating mixed Sobolev class. -/
def InMixedSobolev {d : ℕ} (p r : ℝ) (f : UnitAddTorus (Fin d) → ℂ) : Prop :=
  MemLp f (ENNReal.ofReal p) volume ∧ mixedSobolevNorm p r f < ∞

end SparseGridCertificate
