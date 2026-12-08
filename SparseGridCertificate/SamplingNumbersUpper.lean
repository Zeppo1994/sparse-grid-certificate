import SparseGridCertificate.SamplingNumbers

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

/-- A reconstruction based on a finite set fits the sampling-number
formulation with extra zero-weight samples if the budget is larger. -/
theorem linearSamplingNumber_le_of_finset {d M : ℕ} (p r : ℝ)
    (nodes : Finset (UnitAddTorus (Fin d))) (hcard : nodes.card ≤ M)
    (basis : nodes → Lp ℂ (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin d))))
    (B : ℝ≥0∞) (hbound : ∀ f : C(UnitAddTorus (Fin d), ℂ), mixedSobolevNorm p r f ≤ 1 →
      eLpNorm (⇑f - ∑ i : nodes, f i.val • (basis i : UnitAddTorus (Fin d) → ℂ)) (ENNReal.ofReal p) volume ≤ B) :
    linearSamplingNumber d M p r ≤ B := by
  let X := UnitAddTorus (Fin d)
  let U := Lp ℂ (ENNReal.ofReal p) (volume : Measure X)
  let j : nodes ↪ Fin M := nodes.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)
  let sites : Fin M → X := Function.extend j Subtype.val (fun _ => 0)
  let functions : Fin M → U := Function.extend j basis (fun _ => 0)
  let im := Finset.univ.image j
  have h (f : C(X, ℂ)) : linearRecoveryFromBasis p sites functions f =ᵐ[volume]
      (∑ i : nodes, f i.val • (basis i : X → ℂ)) := by
    change (∑ i : Fin M, f (sites i) • (functions i : X → ℂ)) =ᵐ[volume]
      ∑ i : nodes, f i.val • (basis i : X → ℂ)
    let g (i : Fin M) := f (sites i) • (functions i : X → ℂ)
    have he : (∑ i ∈ im, g i) = ∑ i : nodes, f i.val • (basis i : X → ℂ) := by
      unfold im
      rw [Finset.sum_image (fun _ _ _ _ h => j.injective h)]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [g, sites, functions]
      rw [j.injective.extend_apply, j.injective.extend_apply]
    rw [← he]
    have him : (Finset.univ.filter (fun i : Fin M => i ∈ im)) = im := by
      ext i
      simp
    rw [← him, Finset.sum_filter]
    apply eventuallyEq_sum
    intro i _
    by_cases hi : i ∈ im
    · rw [if_pos hi]
    · rw [if_neg hi]
      have hn : ¬∃ k : nodes, j k = i := fun ⟨k, hk⟩ => hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
      have hz : functions i = 0 := Function.extend_apply' basis _ _ hn
      change f (sites i) • (functions i : X → ℂ) =ᵐ[volume] 0
      rw [hz]
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := ENNReal.ofReal p) (μ := (volume : Measure X))] with x hx
      simp only [Pi.smul_apply, hx, Pi.zero_apply, smul_zero]
  unfold linearSamplingNumber
  calc
    _ ≤ ⨆ f : {f : C(X, ℂ) // mixedSobolevNorm p r f ≤ 1},
        eLpNorm (⇑f.val - linearRecoveryFromBasis p sites functions f.val) (ENNReal.ofReal p) volume :=
      (iInf_le _ sites).trans (iInf_le _ functions)
    _ ≤ _ := by
      apply iSup_le
      intro f
      rw [eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub (h f.val))]
      exact hbound f.val f.property

/-- Turn any levelwise uniform error estimate with a dyadic count bound
into the corresponding sampling-number upper rate. -/
theorem exists_linearSamplingNumber_upper_of_level_bounds {d C : ℕ} (hC : 0 < C) {p r : ℝ} (hr : 0 ≤ r)
    {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hlevel : ∀ (N M : ℕ), C * (N + 1) ^ d * 2 ^ N ≤ M →
      linearSamplingNumber (d + 1) M p r ≤ B * recoveryDecay r N) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ M : ℕ, max C 2 ≤ M →
      linearSamplingNumber (d + 1) M p r ≤ D * samplingRate d r M := by
  let K := 2 * (C : ℝ) * (3 / Real.log 2) ^ d
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨B * ENNReal.ofReal (K ^ r), ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top, ?_⟩
  intro M hM
  have hM₀ : 0 < M := (by norm_num : (0 : ℕ) < 2).trans_le ((le_max_right C 2).trans hM)
  obtain ⟨N, hN, hrN⟩ := exists_sampling_level_under_budget C d M hC ((le_max_left _ _).trans hM)
    ((le_max_right _ _).trans hM)
  refine (hlevel N M hN).trans ((mul_le_mul_right (recoveryDecay_le_samplingRate hr hM₀ hrN) B).trans_eq ?_)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM₀)
  have heq : (2 * C * (3 * Real.log M / Real.log 2) ^ d) / (M : ℝ) = K * ((Real.log M) ^ d / M) := by
    rw [show 3 * Real.log M / Real.log 2 = (3 / Real.log 2) * Real.log M by ring, mul_pow]
    unfold K
    ring
  rw [heq, Real.mul_rpow hK (by positivity), ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  rfl

end SparseGridCertificate
