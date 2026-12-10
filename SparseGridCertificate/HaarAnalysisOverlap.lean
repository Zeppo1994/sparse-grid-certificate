import SparseGridCertificate.HaarAnalysisTensorCompatibility
import SparseGridCertificate.BlockError

open MeasureTheory
open scoped ENNReal unitInterval

namespace SparseGridCertificate
noncomputable section

set_option maxHeartbeats 1000000

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A finite family of tensor Haar projections onto arbitrary finite level sets. -/
def tensorHaarFamily {ι : Type*} (hp : p ≠ ∞) (s : Finset ι)
    (U : ι → Finset (ℕ × ℕ))
    (f : ι → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)) :=
  ∑ γ ∈ s, ∑ u ∈ U γ, tensorHaarBlock hp u.2 u.1 (f γ)

/-- A tensor level selects exactly those projected family members whose
level sets contain it. -/
theorem tensorHaarBlock_tensorHaarFamily {ι : Type*} [DecidableEq ι]
    (hp : p ≠ ∞) (s : Finset ι) (U : ι → Finset (ℕ × ℕ))
    (f : ι → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) (u : ℕ × ℕ) :
    tensorHaarBlock hp u.2 u.1 (tensorHaarFamily hp s U f) =
      ∑ γ ∈ s.filter (fun γ => u ∈ U γ), tensorHaarBlock hp u.2 u.1 (f γ) := by
  classical
  change tensorHaarBlockL hp u.2 u.1 (∑ γ ∈ s, ∑ v ∈ U γ,
    tensorHaarBlock hp v.2 v.1 (f γ)) = _
  simp only [map_sum, tensorHaarBlockL_apply, tensorHaarBlock_comp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro γ hγ
  by_cases hu : u ∈ U γ
  · simp only [hu, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem u hu]
    · simp
    · intro v hv hne
      have hvu : ¬(u.2 = v.2 ∧ u.1 = v.1) := by
        intro h
        apply hne
        exact Prod.ext h.2.symm h.1.symm
      simp [hvu]
  · simp only [hu, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro v hv
    have hvu : ¬(u.2 = v.2 ∧ u.1 = v.1) := by
      intro h
      apply hu
      have : u = v := Prod.ext h.2 h.1
      simpa [this] using hv
    simp [hvu]

/-- Weighted pointwise overlap inequality from Lemma 17, for the actual
tensor Haar projections. -/
theorem tensorHaarFamily_overlap_pointwise {ι : Type*} [DecidableEq ι]
    (hp : p ≠ ∞) (s : Finset ι) (U : ι → Finset (ℕ × ℕ)) (w : ι → ℝ)
    (f : ι → Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I)))
    (hw : ∀ γ ∈ s, 0 < w γ) (B : ℝ) (hB : 0 ≤ B)
    (hoverlap : ∀ u, ∑ γ ∈ s.filter (fun γ => u ∈ U γ), w γ ≤ B)
    (u : ℕ × ℕ) :
    ∀ᵐ x ∂((volume : Measure I).prod (volume : Measure I)),
      ‖tensorHaarBlock hp u.2 u.1 (tensorHaarFamily hp s U f) x‖ ^ 2 ≤
        B * ∑ γ ∈ s.filter (fun γ => u ∈ U γ), ‖tensorHaarBlock hp u.2 u.1 (f γ) x‖ ^ 2 / w γ := by
  classical
  rw [tensorHaarBlock_tensorHaarFamily]
  filter_upwards [Lp.coeFn_finsetSum (s.filter (fun γ => u ∈ U γ))
    (fun γ => tensorHaarBlock hp u.2 u.1 (f γ))] with x hx
  rw [hx, Finset.sum_apply]
  exact (weighted_sum_norm_sq_le (s.filter (fun γ => u ∈ U γ)) w
    (fun γ => tensorHaarBlock hp u.2 u.1 (f γ) x)
    (fun γ hγ => hw γ (Finset.mem_filter.mp hγ).1)).trans
      (mul_le_mul_of_nonneg_right (hoverlap u) (Finset.sum_nonneg fun γ hγ =>
        div_nonneg (sq_nonneg _) (hw γ (Finset.mem_filter.mp hγ).1).le))

end
end SparseGridCertificate
