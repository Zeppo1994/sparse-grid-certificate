import SparseGridCertificate.HaarAnalysisTensorPropositionFive
import FunctionSpaces.Torus.LittlewoodPaley

open MeasureTheory FourierTransform
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

private theorem latticeVec_one_norm (n : ℤ) :
    ‖Torus.latticeVec (fun _ : Fin 1 => n)‖ = (n.natAbs : ℝ) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Torus.latticeVec, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]

/-- In one dimension the smooth Littlewood–Paley band at level j meets a
sharp Fourier band at level k only for k = j or k = j + 1. -/
theorem smoothSharpFrequency_overlap (j k : ℕ) (n : ℤ) (hn : n ∈ frequencyBand k)
    (h : 𝓕 (Rd.lpBlockKernel (V := EuclideanSpace ℝ (Fin 1)) j)
      (Torus.latticeVec (fun _ => n)) ≠ 0) : j ≤ k ∧ k ≤ j + 1 := by
  have hsharp := (mem_frequencyBand k n).mp hn
  have hhigh := Rd.norm_lt_of_fourier_lpBlockKernel_ne_zero h
  rw [latticeVec_one_norm] at hhigh
  have hsharpHi : (n.natAbs : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hsharp.2
  constructor
  · cases j with
    | zero => omega
    | succ j =>
      have hlow := Rd.lt_norm_of_fourier_lpBlockKernel_succ_ne_zero h
      rw [latticeVec_one_norm] at hlow
      by_contra hjk
      have hk : k ≤ j := by omega
      have hp : (2 : ℝ) ^ k ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hk
      linarith
  · cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ (2 : ℕ), Nat.mul_div_cancel _ (by decide : 0 < 2)] at hsharp
      have hsharpLo : (2 : ℝ) ^ k ≤ n.natAbs := by exact_mod_cast hsharp.1
      by_contra hkj
      have hk : j + 1 ≤ k := by omega
      have hp : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
      linarith

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory FourierTransform
open scoped ENNReal TorusHaar
noncomputable section

private theorem fourierCoeff_sharpBlockLp {p : ℝ≥0∞} (k : ℕ)
    (f : UnitAddTorus (Fin 1) → ℂ) (n : Fin 1 → ℤ) :
    UnitAddTorus.mFourierCoeff (fourierBlockLp p (fun _ : Fin 1 => k) f) n =
      if n ∈ frequencyBox (fun _ : Fin 1 => k) then UnitAddTorus.mFourierCoeff f n else 0 := by
  rw [Torus.mFourierCoeff_congr_ae (fourierBlockLp_ae p (fun _ : Fin 1 => k) f) n]
  have he : fourierBlock (fun _ : Fin 1 => k) f =
      synthesizeFourier (frequencyBox (fun _ : Fin 1 => k)) (fun m => UnitAddTorus.mFourierCoeff f m.val) := by
    funext x
    rw [synthesizeFourier_apply, fourierBlock, ← Finset.sum_coe_sort (frequencyBox (fun _ : Fin 1 => k))]
  rw [he, mFourierCoeff_synthesizeFourier]
  split_ifs <;> rfl

/-- Every smooth one-dimensional LP block is exactly its convolution
with the two adjacent sharp Fourier blocks. -/
theorem periodicLpBlock_eq_adjacent_sharpBlocks {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j : ℕ) (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin 1)))) :
    Torus.periodicLpBlock hp j f = Torus.periodicLpBlock hp j
      (fourierBlockLp p (fun _ : Fin 1 => j) f + fourierBlockLp p (fun _ : Fin 1 => j+1) f) := by
  apply Torus.eq_of_mFourierCoeff_eq
  intro n
  simp only [Torus.periodicLpBlock, Torus.mFourierCoeff_periodicEconvLp, Torus.mFourierCoeff_add,
    fourierCoeff_sharpBlockLp]
  by_cases hn : 𝓕 (Rd.lpBlockKernel (V := EuclideanSpace ℝ (Fin 1)) j) (Torus.latticeVec n) = 0
  · simp [hn]
  · have hn' : 𝓕 (Rd.lpBlockKernel (V := EuclideanSpace ℝ (Fin 1)) j)
        (Torus.latticeVec (fun _ : Fin 1 => n 0)) ≠ 0 := by
      have he : (fun _ : Fin 1 => n 0) = n := by funext i; fin_cases i; rfl
      rwa [he]
    let k := frequencyLevel (n 0)
    have hk : n 0 ∈ frequencyBand k := mem_frequencyBand_frequencyLevel (n 0)
    have h := smoothSharpFrequency_overlap j k (n 0) hk hn'
    have ha : n ∈ frequencyBox (fun _ : Fin 1 => k) := by
      rw [mem_frequencyBox]
      intro i
      fin_cases i
      simpa [mem_frequencyBand] using hk
    have hb : (k = j ∨ k = j + 1) := by omega
    rcases hb with hkj | hkj
    · rw [hkj] at ha
      have hnot : n ∉ frequencyBox (fun _ : Fin 1 => j+1) := by
        intro hn2
        exact Finset.disjoint_left.mp (frequencyBox_disjoint (by intro h; have := congrFun h 0; omega)) ha hn2
      simp [ha, hnot]
    · rw [hkj] at ha
      have hnot : n ∉ frequencyBox (fun _ : Fin 1 => j) := by
        intro hn1
        exact Finset.disjoint_left.mp (frequencyBox_disjoint (by intro h; have := congrFun h 0; omega)) hn1 ha
      simp [ha, hnot]

end
end SparseGridCertificate
