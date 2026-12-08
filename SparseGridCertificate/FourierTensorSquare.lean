import SparseGridCertificate.FourierAxisBlocks
import SparseGridCertificate.SamplingFourierAnalysis
import SparseGridCertificate.TorusAxisSquareTensor
import SparseGridCertificate.TrigVector
import TauCeti.MeasureTheory.Function.Lp.Iterated

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

section
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A finite square bound passes from circle operators to a chosen axis. -/
private theorem eLpNorm_torusAxisOperator_square_le {d : ℕ} {n : ℕ} (hp : p ≠ ∞)
    (i : Fin (d + 1)) (B : Fin n →
      Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus))
    (C : ℝ≥0∞) (hB : ∀ g : Lp ℂ p (volume : Measure CircleTorus),
      eLpNorm (fun t => Real.sqrt (∑ j, ‖B j g t‖ ^ 2)) p volume ≤ C * ‖g‖ₑ)
    (f : Lp ℂ p (volume : Measure (X d))) :
    eLpNorm (fun x => Real.sqrt (∑ j, ‖torusAxisOperator hp i (B j) f x‖ ^ 2)) p volume ≤
      C * ‖f‖ₑ := by
  let μ := (volume : Measure CircleTorus)
  let ν := (volume : Measure (UnitAddTorus (Fin d)))
  let E := torusAxisCoordinates i
  let hE := measurePreserving_torusAxisCoordinates i
  let g : Lp ℂ p (μ.prod ν) := Lp.compMeasurePreserving E.symm hE.symm f
  let U (j : Fin n) := circleFirstLift hp (B j) g
  let F (z : CircleTorus × UnitAddTorus (Fin d)) := Real.sqrt (∑ j, ‖U j z‖ ^ 2)
  have hF : AEStronglyMeasurable F (μ.prod ν) := by
    exact (Real.continuous_sqrt.measurable.comp
      (Finset.measurable_fun_sum _ fun j _ => (Lp.stronglyMeasurable (U j)).measurable.norm.pow_const 2)).aestronglyMeasurable
  have hcoe : ∀ᵐ x ∂(volume : Measure (X d)), ∀ j : Fin n,
      torusAxisOperator hp i (B j) f x = U j (E x) :=
    ae_all_iff.2 (fun j => Lp.coeFn_compMeasurePreserving (U j) hE)
  have hFcoe : (fun x => Real.sqrt (∑ j, ‖torusAxisOperator hp i (B j) f x‖ ^ 2)) =ᵐ[volume] F ∘ E := by
    filter_upwards [hcoe] with x hx
    simp [F, hx]
  rw [eLpNorm_congr_ae hFcoe, eLpNorm_comp_measurePreserving hF hE,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left (p := p) hF]
  have hbound : ∀ᵐ r ∂ν, eLpNorm (fun t => F (t, r)) p μ ≤ C * eLpNorm (fun t => g (t, r)) p μ := by
    have hg := circleFirstLift_sections hp (ContinuousLinearMap.id ℂ _) g
    have hU := ae_all_iff.2 (fun j : Fin n => circleFirstLift_sections hp (B j) g)
    filter_upwards [hg, hU] with r hgr hur
    have hEq : (fun t => F (t, r)) =ᵐ[μ]
        fun t => Real.sqrt (∑ j, ‖B j (circleFirstSection hp g r) t‖ ^ 2) := by
      filter_upwards [ae_all_iff.2 (fun j : Fin n => (hur j).2)] with t ht
      simp [F, U, ht]
    rw [eLpNorm_congr_ae hEq, ← eLpNorm_congr_ae hgr.1, ← Lp.eNorm_def]
    exact hB _
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  calc
    _ ≤ eLpNorm (fun r => C * eLpNorm (fun t => g (t, r)) p μ) p ν := by
      apply eLpNorm_mono_eNorm_ae
      · exact hF.eLpNorm_prod_left
      · simpa only [eNorm_eq_self] using hbound
    _ = C * ‖f‖ₑ := by
      rw [eLpNorm_const_mul_ennreal_of_pos hp0,
        ← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left (p := p) (Lp.aestronglyMeasurable g),
        ← Lp.eNorm_def, ← ofReal_norm, Lp.norm_compMeasurePreserving, ofReal_norm]

/-- The infinite circle square bound implies its finite rectangular analogue
on any finite-dimensional torus. -/
theorem sharpFourierSquare_finite_all_dimensions_of_circle {d : ℕ} (hp : p ≠ ∞)
    (m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ)) (C : ℝ≥0∞)
    (hC : ∀ g : Lp ℂ p (volume : Measure CircleTorus),
      eLpNorm (fun t => ENNReal.lqNorm 2 (fun j =>
        ‖fourierBlockLp p (fun _ : Fin 1 => j) g t‖ₑ)) p volume ≤ C * ‖g‖ₑ)
    (N : ℕ) (f : Lp ℂ p (volume : Measure (X d))) :
    eLpNorm (fun x => Real.sqrt (∑ k : Fin (d + 1) → Fin (N + 1),
      ‖fourierBlockCLM p (fun i => (k i).val) f x‖ ^ 2)) p volume ≤
      (3 * C * (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ))) ^ (d + 1) * ‖f‖ₑ := by
  have hfinite (g : Lp ℂ p (volume : Measure CircleTorus)) :
      eLpNorm (fun t => Real.sqrt (∑ j : Fin (N + 1),
        ‖fourierBlockCLM p (fun _ : Fin 1 => j.val) g t‖ ^ 2)) p volume ≤ C * ‖g‖ₑ := by
    simp_rw [fourierBlockCLM_apply]
    apply le_trans _ (hC g)
    have hm : AEStronglyMeasurable (fun t => Real.sqrt (∑ j : Fin (N + 1),
        ‖fourierBlockLp p (fun _ : Fin 1 => j.val) g t‖ ^ 2)) volume :=
      (Real.continuous_sqrt.measurable.comp
        (Finset.measurable_fun_sum _ fun j _ =>
          (Lp.stronglyMeasurable (fourierBlockLp p (fun _ : Fin 1 => j.val) g)).measurable.norm.pow_const 2)).aestronglyMeasurable
    apply eLpNorm_mono_eNorm hm
    intro t
    rw [ENNReal.lqNorm_eq_tsum (q := 2) (by norm_num) (by simp)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, eNorm_eq_self, one_div]
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.sum_fin_eq_sum_range]
    simp only [one_div]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    simp only [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    calc
      _ = ∑ j ∈ Finset.range (N + 1), ‖fourierBlockLp p (fun _ : Fin 1 => j) g t‖ₑ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [dite_eq_left (Finset.mem_range.mp hj)]
      _ ≤ _ := sum_le_tsum _
  have haxis (i : Fin (d + 1)) (n : ℕ) (u : Fin n → Lp ℂ p (volume : Measure (X d))) :=
    eLpNorm_vectorSquare_le n m hm hpm (fun j : Fin (N + 1) => torusAxisFourierBlock hp i j.val) C
      (eLpNorm_torusAxisOperator_square_le hp i
        (fun j : Fin (N + 1) => fourierBlockCLM p (fun _ : Fin 1 => j.val)) C hfinite) u
  have H := eLpNorm_torusTensorAxisSquare_le (torusAxisFourierBlock hp)
    (3 * C * (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ))) N haxis f
  change eLpNorm (fun x => Real.sqrt (∑ k : Fin (d + 1) → Fin (N + 1),
    ‖torusTensorFourierBlock hp (List.finRange (d + 1)) (fun i => (k i).val) f x‖ ^ 2)) p volume ≤ _ at H
  simpa only [torusTensorFourierBlock_eq_fourierBlockCLM] using H


/-- The full countable sharp Fourier square bound follows from the
one-dimensional bound, by tensorization and monotone convergence. -/
theorem sharpFourierSquare_upper_all_dimensions_of_circle {d : ℕ} (hp : p ≠ ∞)
    (m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ)) (C : ℝ≥0∞)
    (hC : ∀ g : Lp ℂ p (volume : Measure CircleTorus),
      eLpNorm (fun t => ENNReal.lqNorm 2 (fun j =>
        ‖fourierBlockLp p (fun _ : Fin 1 => j) g t‖ₑ)) p volume ≤ C * ‖g‖ₑ)
    (f : Lp ℂ p (volume : Measure (X d))) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ =>
      ‖fourierBlockLp p k f x‖ₑ)) p volume ≤
      (3 * C * (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ))) ^ (d + 1) * ‖f‖ₑ := by
  simp only [ENNReal.lqNorm_eq_tsum (q := 2) (by norm_num) (by simp), ENNReal.toReal_ofNat,
    ENNReal.rpow_two, one_div]
  refine eLpNorm_torusSquare_tsum_le_of_rectangles (fun k => fourierBlockLp p k f)
    (fun _ => Lp.aestronglyMeasurable _) (fun N => ?_)
  simpa only [fourierBlockCLM_apply, one_div] using
    sharpFourierSquare_finite_all_dimensions_of_circle hp m hm hpm C hC N f

/-- Finite upper bounds tensorize in every positive dimension. -/
theorem exists_sharpFourierSquare_upper_all_dimensions_of_circle {d : ℕ} (hp : p ≠ ∞)
    (hC : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ g : Lp ℂ p (volume : Measure CircleTorus),
      eLpNorm (fun t => ENNReal.lqNorm 2 (fun j =>
        ‖fourierBlockLp p (fun _ : Fin 1 => j) g t‖ₑ)) p volume ≤ C * ‖g‖ₑ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : Lp ℂ p (volume : Measure (X d)),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin (d + 1) → ℕ =>
        ‖fourierBlockLp p k f x‖ₑ)) p volume ≤ C * ‖f‖ₑ := by
  obtain ⟨C, hCtop, hC⟩ := hC
  obtain ⟨m, hm, hpm⟩ := trig_exists_even_exponent (p := p) hp
  refine ⟨_, ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hCtop) ?_),
    sharpFourierSquare_upper_all_dimensions_of_circle hp m hm hpm C hC⟩
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

end

/-- At zero smoothness the manuscript's norm is the sharp Fourier square seminorm. -/
theorem mixedSobolevNorm_zero_eq_sharpFourierSquare {d : ℕ} {p : ℝ} (hp : 0 < p)
    (f : UnitAddTorus (Fin d) → ℂ) :
    mixedSobolevNorm p 0 f =
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun k : Fin d → ℕ =>
        ‖fourierBlockLp (ENNReal.ofReal p) k f x‖ₑ)) (ENNReal.ofReal p) volume := by
  rw [← trigSquareNorm_fourierBlock, trigSquareNorm_eq_vectorLp p 0 hp _
    (fun k => (continuous_fourierBlock k f).measurable)]
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.2 (fun k : Fin d → ℕ => fourierBlockLp_ae (ENNReal.ofReal p) k f)] with x hx
  have hw (k : Fin d → ℕ) : Rd.mixedWeight 0 k = 1 := by
    simp [trig_mixedWeight_eq_ofReal]
  simp only [hx, hw, one_mul]

end SparseGridCertificate
