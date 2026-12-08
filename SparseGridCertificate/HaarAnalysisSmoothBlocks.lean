import SparseGridCertificate.TrigSmoothMixed
import SparseGridCertificate.FourierLpConvergence
import SparseGridCertificate.TrigSharpSynthesisAxis

open MeasureTheory UnitAddTorus FourierTransform
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 1000000

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev TLp (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

/-- The actual periodic tensor-product smooth Littlewood–Paley block. -/
def torusMixedSmoothBlock {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j : Fin (d + 1) → ℕ) : TLp d p →L[ℂ] TLp d p :=
  (List.finRange (d + 1)).foldr
    (fun i A => (torusAxisOperator hp i (Torus.periodicLpBlock hp (j i))).comp A)
    (ContinuousLinearMap.id ℂ _)

/-- The circle smooth symbol at an integer frequency. -/
def circleSmoothSymbol (j : ℕ) (n : ℤ) : ℂ :=
  𝓕 (Rd.lpBlockKernel (V := EuclideanSpace ℝ (Fin 1)) j) (Torus.latticeVec (fun _ => n))

/-- The tensor smooth block is diagonal on the full torus Fourier basis. -/
theorem torusMixedSmoothBlock_character {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j : Fin (d + 1) → ℕ) (n : Fin (d + 1) → ℤ) :
    torusMixedSmoothBlock hp j (mFourierLp p n) =
      (∏ i, circleSmoothSymbol (j i) (n i)) • mFourierLp p n := by
  let M (axes : List (Fin (d + 1))) : TLp d p →L[ℂ] TLp d p :=
    axes.foldr (fun i A => (torusAxisOperator hp i (Torus.periodicLpBlock hp (j i))).comp A)
      (ContinuousLinearMap.id ℂ _)
  have he (axes : List (Fin (d + 1))) :
      M axes (mFourierLp p n) = (axes.map (fun i => circleSmoothSymbol (j i) (n i))).prod • mFourierLp p n := by
    induction axes with
    | nil => simp [M]
    | cons i axes ih =>
      change torusAxisOperator hp i (Torus.periodicLpBlock hp (j i)) (M axes (mFourierLp p n)) = _
      rw [ih, map_smul, torusAxisOperator_character hp i (Torus.periodicLpBlock hp (j i)) n
        (circleSmoothSymbol (j i) (n i)) (by
          exact Torus.periodicEconvLp_mFourierLp hp (Rd.integrable_lpBlockKernel (j i)) _),
        smul_smul, List.map_cons, List.prod_cons, mul_comm]
  change M (List.finRange (d + 1)) (mFourierLp p n) = _
  rw [he, ← List.prod_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

/-- The Fourier coefficients of a smooth tensor block are multiplied by
the product of its one-dimensional symbols. -/
theorem mFourierCoeff_torusMixedSmoothBlock {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j : Fin (d + 1) → ℕ) (f : TLp d p) (n : Fin (d + 1) → ℤ) :
    mFourierCoeff (torusMixedSmoothBlock hp j f) n =
      (∏ i, circleSmoothSymbol (j i) (n i)) * mFourierCoeff f n := by
  let T := (Torus.coeffCLM p n).comp (torusMixedSmoothBlock hp j)
  let S := (∏ i, circleSmoothSymbol (j i) (n i)) • Torus.coeffCLM p n
  have hTS : T = S := by
    apply Torus.ext_mFourierLp hp
    intro m
    change Torus.coeffCLM p n (torusMixedSmoothBlock hp j (mFourierLp p m)) =
      (∏ i, circleSmoothSymbol (j i) (n i)) * Torus.coeffCLM p n (mFourierLp p m)
    rw [torusMixedSmoothBlock_character, map_smul, Torus.coeffCLM_apply,
      Torus.mFourierCoeff_mFourierLp]
    by_cases h : m = n
    · subst m; simp
    · simp [h]
  have H := congrArg (fun F => F f) hTS
  change mFourierCoeff (torusMixedSmoothBlock hp j f) n =
    (∏ i, circleSmoothSymbol (j i) (n i)) * mFourierCoeff f n at H
  exact H

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus FourierTransform
open scoped ENNReal TorusHaar
noncomputable section

/-- Sharp levels that can meet a given tensor smooth block. -/
def smoothAdjacentLevels {d : ℕ} (j : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i => {j i, j i + 1})

/-- Finite product-frequency support of the tensor smooth block. -/
def smoothFrequencySupport {d : ℕ} (j : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  (smoothAdjacentLevels j).biUnion frequencyBox

/-- Every nonzero tensor smooth symbol has frequency in one of the adjacent
sharp boxes. -/
theorem mem_smoothFrequencySupport_of_symbol_ne_zero {d : ℕ}
    (j : Fin d → ℕ) (n : Fin d → ℤ) (h : (∏ i, circleSmoothSymbol (j i) (n i)) ≠ 0) :
    n ∈ smoothFrequencySupport j := by
  classical
  let k : Fin d → ℕ := fun i => frequencyLevel (n i)
  have hk : k ∈ smoothAdjacentLevels j := by
    rw [smoothAdjacentLevels, Fintype.mem_piFinset]
    intro i
    have hi : circleSmoothSymbol (j i) (n i) ≠ 0 := by
      intro hzero
      apply h
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
    have hband := mem_frequencyBand_frequencyLevel (n i)
    have hov := smoothSharpFrequency_overlap (j i) (k i) (n i) hband hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hn : n ∈ frequencyBox k := by
    rw [mem_frequencyBox]
    intro i
    exact (mem_frequencyBand _ _).1 (mem_frequencyBand_frequencyLevel (n i))
  exact Finset.mem_biUnion.mpr ⟨k, hk, hn⟩

/-- A tensor smooth block has zero Fourier coefficients outside its finite
adjacent-box support. -/
theorem mFourierCoeff_torusMixedSmoothBlock_eq_zero {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (j : Fin (d + 1) → ℕ) (f : TLp d p)
    (n : Fin (d + 1) → ℤ) (hn : n ∉ smoothFrequencySupport j) :
    mFourierCoeff (torusMixedSmoothBlock hp j f) n = 0 := by
  rw [mFourierCoeff_torusMixedSmoothBlock]
  have h : (∏ i, circleSmoothSymbol (j i) (n i)) = 0 :=
    not_not.mp (mt (mem_smoothFrequencySupport_of_symbol_ne_zero j n) hn)
  rw [h, zero_mul]

/-- The finite support lies in the expected tensor frequency rectangle. -/
theorem smoothFrequencySupport_bound {d : ℕ} (j : Fin d → ℕ)
    (n : Fin d → ℤ) (hn : n ∈ smoothFrequencySupport j) (i : Fin d) :
    (n i).natAbs ≤ 2 ^ (j i + 1) := by
  obtain ⟨k, hk, hn⟩ := Finset.mem_biUnion.mp hn
  have hi := (Fintype.mem_piFinset.mp hk) i
  have hk' : k i ≤ j i + 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  have hb := ((mem_frequencyBox k n).mp hn i).2
  exact hb.le.trans (Nat.pow_le_pow_right (by norm_num) hk')

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory UnitAddTorus FourierTransform
open scoped ENNReal TorusHaar
noncomputable section

/-- The explicit finite trigonometric polynomial representing a tensor smooth
block. -/
def torusMixedSmoothPolynomial {d : ℕ} {p : ℝ≥0∞}
    (j : Fin (d + 1) → ℕ) (f : TLp d p) : X d → ℂ :=
  torusFinitePolynomial (smoothFrequencySupport j)
    (fun n => (∏ i, circleSmoothSymbol (j i) (n i)) * mFourierCoeff f n)

/-- Every tensor smooth Lp block is a finite trigonometric polynomial with
explicit frequencies and coefficients. -/
theorem torusMixedSmoothBlock_ae_polynomial {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (j : Fin (d + 1) → ℕ) (f : TLp d p) :
    torusMixedSmoothBlock hp j f =ᵐ[volume] torusMixedSmoothPolynomial j f := by
  let P := torusMixedSmoothPolynomial j f
  have hP : Continuous P := continuous_torusFinitePolynomial _ _
  have hPp : MemLp P p volume := hP.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let U : TLp d p := hPp.toLp P
  have hU : U = torusMixedSmoothBlock hp j f := by
    apply Torus.eq_of_mFourierCoeff_eq
    intro n
    rw [Torus.mFourierCoeff_congr_ae hPp.coeFn_toLp, mFourierCoeff_torusMixedSmoothBlock]
    have he : P = synthesizeFourier (smoothFrequencySupport j)
        (fun m => (∏ i, circleSmoothSymbol (j i) (m.val i)) * mFourierCoeff f m.val) := by
      funext x
      change torusFinitePolynomial (smoothFrequencySupport j)
        (fun n => (∏ i, circleSmoothSymbol (j i) (n i)) * mFourierCoeff f n) x = _
      rw [synthesizeFourier_apply, torusFinitePolynomial,
        ← Finset.sum_coe_sort (smoothFrequencySupport j)]
    rw [he, mFourierCoeff_synthesizeFourier]
    by_cases hn : n ∈ smoothFrequencySupport j
    · simp [hn]
    · have hzero := mFourierCoeff_torusMixedSmoothBlock_eq_zero hp j f n hn
      rw [mFourierCoeff_torusMixedSmoothBlock] at hzero
      simp [hn, hzero]
  rw [← hU]
  exact hPp.coeFn_toLp

end
end SparseGridCertificate
