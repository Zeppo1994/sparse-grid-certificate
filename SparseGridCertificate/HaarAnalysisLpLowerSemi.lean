import SparseGridCertificate.HaarAnalysisLpSubsequence
import FunctionSpaces.Analysis.Lp.MixedNorms

open MeasureTheory Filter
open scoped ENNReal Topology
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 400000

/-- A uniform mixed Lp(ℓ²) bound passes to coordinatewise Lp limits. -/
theorem weightedSquare_le_of_coordinatewise_Lp_tendsto {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (w : ℕ → ℝ≥0∞) (hw : ∀ j, w j ≠ ∞)
    (u : ℕ → ℕ → Lp ℂ p μ) (v : ℕ → Lp ℂ p μ)
    (h : ∀ j, Tendsto (u j) atTop (𝓝 (v j))) (C : ℝ≥0∞)
    (hbound : ∀ n, eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => w j * ‖u j n x‖ₑ)) p μ ≤ C) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => w j * ‖v j x‖ₑ)) p μ ≤ C := by
  let F (N : ℕ) (x : X) := ENNReal.lqNorm 2 (fun j => if j < N then w j * ‖v j x‖ₑ else 0)
  have hF (N : ℕ) : AEMeasurable (F N) μ := by
    apply aemeasurable_lqNorm_comp
    intro j
    by_cases hj : j < N
    · simpa only [hj, ↓reduceIte] using ((Lp.aestronglyMeasurable (v j)).eNorm.const_mul (w j))
    · simpa only [hj, ↓reduceIte] using (aemeasurable_const : AEMeasurable (fun _ : X => (0 : ℝ≥0∞)) μ)
  have hmono : Monotone F := fun N N' hNN' x => ENNReal.lqNorm_mono (fun j =>
    ENNReal.monotone_ite_lt (fun j => w j * ‖v j x‖ₑ) hNN' j)
  have hlim : (fun x => ENNReal.lqNorm 2 (fun j => w j * ‖v j x‖ₑ)) = fun x => ⨆ N, F N x := by
    funext x
    exact ENNReal.lqNorm_eq_iSup_lqNorm_ite (fun j => w j * ‖v j x‖ₑ)
  rw [hlim, eLpNorm_iSup_of_directed hF hmono.directed_le p]
  apply iSup_le
  intro N
  obtain ⟨φ, hφ, hφae⟩ := exists_subseq_ae_tendsto_finite (Finset.range N) u v (fun j _ => h j)
  let G (n : ℕ) (x : X) := ENNReal.lqNorm 2
    (fun j => if j < N then w j * ‖u j (φ n) x‖ₑ else 0)
  have hG (n : ℕ) : AEMeasurable (G n) μ := by
    apply aemeasurable_lqNorm_comp
    intro j
    by_cases hj : j < N
    · simpa only [hj, ↓reduceIte] using ((Lp.aestronglyMeasurable (u j (φ n))).eNorm.const_mul (w j))
    · simpa only [hj, ↓reduceIte] using (aemeasurable_const : AEMeasurable (fun _ : X => (0 : ℝ≥0∞)) μ)
  have hGa : ∀ n, eLpNorm (G n) p μ ≤ C := by
    intro n
    refine (eLpNorm_mono_eNorm (p := p) (hG n).aestronglyMeasurable ?_).trans (hbound (φ n))
    intro x
    simp only [eNorm_eq_self]
    exact ENNReal.lqNorm_mono (fun j => by split_ifs <;> simp)
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (F N x)) := by
    have hall : ∀ᵐ x ∂μ, ∀ j ∈ Finset.range N,
        Tendsto (fun n => u j (φ n) x) atTop (𝓝 (v j x)) := by
      apply ae_all_iff.2
      intro j
      by_cases hj : j ∈ Finset.range N
      · exact (hφae j hj).mono (fun x hx _ => hx)
      · exact Filter.Eventually.of_forall (fun _ h => (hj h).elim)
    filter_upwards [hall] with x hx
    simpa only [Finset.mem_range] using
      tendsto_finite_weighted_lqNorm (Finset.range N) w hw (fun j n => u j (φ n) x) (fun j => v j x) hx
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hb (n : ℕ) : (∫⁻ x, (G n x) ^ p.toReal ∂μ) ≤ C ^ p.toReal := by
    have H := ENNReal.rpow_le_rpow (hGa n) hp.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (hG n).aestronglyMeasurable] at H
    simpa only [eNorm_eq_self, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] using H
  have hpoint' : ∀ᵐ x ∂μ, Tendsto (fun n => (G n x) ^ p.toReal) atTop (𝓝 ((F N x) ^ p.toReal)) := by
    filter_upwards [hpoint] with x hx
    exact (ENNReal.continuous_rpow_const.tendsto _).comp hx
  have hi : (∫⁻ x, (F N x) ^ p.toReal ∂μ) ≤ C ^ p.toReal := by
    calc
      _ = ∫⁻ x, Filter.liminf (fun n => (G n x) ^ p.toReal) atTop ∂μ :=
        lintegral_congr_ae (hpoint'.mono fun _ hx => hx.liminf_eq.symm)
      _ ≤ Filter.liminf (fun n => ∫⁻ x, (G n x) ^ p.toReal ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hG n).pow_const _)
      _ ≤ _ := liminf_le_of_frequently_le' (Filter.Eventually.of_forall hb).frequently
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (hF N).aestronglyMeasurable]
  simp only [eNorm_eq_self, one_div]
  have H := ENNReal.rpow_le_rpow hi (inv_nonneg.mpr hp.le)
  simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] using H

end
end SparseGridCertificate
