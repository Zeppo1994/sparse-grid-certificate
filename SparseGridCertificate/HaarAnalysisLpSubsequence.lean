import FunctionSpaces.Rd.MixedSmoothness.MixedSequences
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Filter
open scoped ENNReal Topology
namespace SparseGridCertificate
noncomputable section

/-- A finite family of Lp-convergent sequences admits a common almost
    everywhere convergent subsequence. -/
theorem exists_subseq_ae_tendsto_finite {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (S : Finset ι) (u : ι → ℕ → Lp ℂ p μ) (v : ι → Lp ℂ p μ)
    (h : ∀ i ∈ S, Tendsto (u i) atTop (𝓝 (v i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ S, ∀ᵐ x ∂μ,
      Tendsto (fun n => u i (φ n) x) atTop (𝓝 (v i x)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert a S ha ih =>
    have hS : ∀ i ∈ S, Tendsto (u i) atTop (𝓝 (v i)) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨φ, hφ, hφae⟩ := ih hS
    have ht := (h a (Finset.mem_insert_self a S)).comp hφ.tendsto_atTop
    obtain ⟨ψ, hψ, hψae⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hψae
    · filter_upwards [hφae i hi] with x hx
      exact hx.comp hψ.tendsto_atTop

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

/-- Finite weighted ℓ² norms vary continuously under coordinatewise
convergence of complex sequences. -/
theorem tendsto_finite_weighted_lqNorm {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι] (S : Finset ι) (w : ι → ℝ≥0∞)
    (hw : ∀ i, w i ≠ ∞) (u : ι → ℕ → ℂ) (v : ι → ℂ)
    (h : ∀ i ∈ S, Tendsto (u i) atTop (𝓝 (v i))) :
    Tendsto (fun n => ENNReal.lqNorm 2 (fun i => if i ∈ S then w i * ‖u i n‖ₑ else 0))
      atTop (𝓝 (ENNReal.lqNorm 2 (fun i => if i ∈ S then w i * ‖v i‖ₑ else 0))) := by
  have he (a : ι → ℝ≥0∞) : ENNReal.lqNorm 2 (fun i => if i ∈ S then a i else 0) =
      (∑ i ∈ S, (a i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    rw [tsum_eq_sum (s := S)]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [hi]
    · intro i hi
      simp [hi]
  simp_rw [he]
  refine ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp ?_
  apply tendsto_finsetSum
  intro i hi
  refine ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp ?_
  exact ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto (v i)).comp (h i hi)) (Or.inr (hw i))

end
end SparseGridCertificate
