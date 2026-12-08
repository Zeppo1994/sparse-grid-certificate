import SparseGridCertificate.HaarAverages
import Mathlib.Tactic

open Filter MeasureTheory
open scoped ENNReal Topology unitInterval

namespace SparseGridCertificate

noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The projections onto dyadic step functions are nested. -/
theorem dyadicAverage_apply_dyadicAverage (j k : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    dyadicAverage j (dyadicAverage k f) = dyadicAverage (min j k) f := by
  unfold dyadicAverage
  rw [TauCeti.unitInterval.dyadicProj_dyadicProj]
  congr 2
  rcases le_total j k with hjk | hkj
  · rw [min_eq_left hjk, min_eq_left (pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2) hjk)]
  · rw [min_eq_right hkj, min_eq_right (pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2) hkj)]

/-- The Haar blocks sum to the dyadic average as applied to any function. -/
theorem sum_haarBlock_apply (j : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    ∑ k ∈ Finset.range (j + 1), haarBlock k f = dyadicAverage j f := by
  simpa using
    congrArg (fun T : Lp 𝕜 p (volume : Measure I) →L[𝕜] Lp 𝕜 p (volume : Measure I) => T f)
      (sum_haarBlock_eq_dyadicAverage (𝕜 := 𝕜) (p := p) j)

/-- Each dyadic average is contractive on Lp. -/
theorem norm_dyadicAverage_apply_le (j : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    ‖dyadicAverage j f‖ ≤ ‖f‖ := by
  calc
    ‖dyadicAverage j f‖ ≤ ‖dyadicAverage (𝕜 := 𝕜) (p := p) j‖ * ‖f‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (norm_dyadicAverage_le j) (norm_nonneg _)
    _ = ‖f‖ := one_mul _

/-- Averaging retains the Haar block precisely once its level is reached. -/
theorem dyadicAverage_apply_haarBlock (j k : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    dyadicAverage j (haarBlock k f) = if k ≤ j then haarBlock k f else 0 := by
  cases k with
  | zero =>
    simp [haarBlock, dyadicAverage_apply_dyadicAverage]
  | succ k =>
    by_cases h : k + 1 ≤ j
    · have h' : k ≤ j := by omega
      simp [haarBlock, h, h', map_sub, dyadicAverage_apply_dyadicAverage,
        ]
    · have h' : j ≤ k := by omega
      have h'' : j ≤ k + 1 := by omega
      simp [haarBlock, h, map_sub, dyadicAverage_apply_dyadicAverage,
        min_eq_left h', min_eq_left h'']

/-- The levels of the one-coordinate Haar decomposition are mutually disjoint projections. -/
theorem haarBlock_apply_haarBlock (j k : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    haarBlock j (haarBlock k f) = if j = k then haarBlock k f else 0 := by
  cases j with
  | zero =>
    change dyadicAverage 0 (haarBlock k f) = if 0 = k then haarBlock k f else 0
    rw [dyadicAverage_apply_haarBlock]
    simp [eq_comm]
  | succ j =>
    change dyadicAverage (j + 1) (haarBlock k f) -
      dyadicAverage j (haarBlock k f) = if j + 1 = k then haarBlock k f else 0
    rw [dyadicAverage_apply_haarBlock, dyadicAverage_apply_haarBlock]
    by_cases h : j + 1 = k
    · subst k
      simp
    · by_cases hk : k ≤ j
      · have hk' : k ≤ j + 1 := by omega
        simp [h, hk, hk']
      · have hk' : ¬ k ≤ j + 1 := by omega
        simp [h, hk, hk']

/-- Dyadic conditional averages converge strongly to the function for finite p. -/
theorem tendsto_dyadicAverage (hp : p ≠ ∞) (f : Lp 𝕜 p (volume : Measure I)) :
    Tendsto (fun j => dyadicAverage j f) atTop (𝓝 f) := by
  have hpow : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    apply Filter.Eventually.of_forall
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      change j ≤ (2 : ℕ) ^ j at ih
      change j + 1 ≤ (2 : ℕ) ^ (j + 1)
      rw [pow_succ]
      have hp : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
      omega
  exact (TauCeti.unitInterval.tendsto_dyadicProj hp f).comp hpow

/-- The partial sums of the Haar blocks converge strongly in Lp. -/
theorem tendsto_sum_haarBlock (hp : p ≠ ∞) (f : Lp 𝕜 p (volume : Measure I)) :
    Tendsto (fun j => ∑ k ∈ Finset.range (j + 1), haarBlock k f) atTop (𝓝 f) := by
  simpa only [sum_haarBlock_apply] using tendsto_dyadicAverage hp f

/-- A Haar block selects its own term from any finite sum of blocks. -/
theorem haarBlock_apply_finset_sum (s : Finset ℕ) (j : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    haarBlock j (∑ k ∈ s, haarBlock k f) =
      if j ∈ s then haarBlock j f else 0 := by
  classical
  simp [map_sum, haarBlock_apply_haarBlock]

/-- Dyadic averages agree almost everywhere when their inputs represent
the same function at two different Lp exponents. -/
theorem dyadicAverage_ae_eq_of_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] (j : ℕ)
    {f : Lp 𝕜 p (volume : Measure I)} {g : Lp 𝕜 q (volume : Measure I)}
    (hfg : f =ᵐ[volume] g) : dyadicAverage j f =ᵐ[volume] dyadicAverage j g := by
  have h1 := TauCeti.unitInterval.dyadicProj_ae_eq_of_ae_eq (𝕜 := 𝕜) (p := p)
    (N := 2 ^ j) (by positivity) hfg
  have h2 := TauCeti.unitInterval.dyadicProj_ae_eq (𝕜 := 𝕜) (p := q)
    (N := 2 ^ j) (by positivity) g
  exact h1.trans h2.symm

/-- The Haar blocks agree across Lp exponents on common representatives. -/
theorem haarBlock_ae_eq_of_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] (j : ℕ)
    {f : Lp 𝕜 p (volume : Measure I)} {g : Lp 𝕜 q (volume : Measure I)}
    (hfg : f =ᵐ[volume] g) : haarBlock j f =ᵐ[volume] haarBlock j g := by
  cases j with
  | zero => exact dyadicAverage_ae_eq_of_ae_eq 0 hfg
  | succ j =>
    filter_upwards [dyadicAverage_ae_eq_of_ae_eq (j + 1) hfg,
      dyadicAverage_ae_eq_of_ae_eq j hfg,
      Lp.coeFn_sub (dyadicAverage (j + 1) f) (dyadicAverage j f),
      Lp.coeFn_sub (dyadicAverage (j + 1) g) (dyadicAverage j g)] with x h1 h2 h3 h4
    change (dyadicAverage (j + 1) f - dyadicAverage j f) x =
      (dyadicAverage (j + 1) g - dyadicAverage j g) x
    rw [h3, h4]
    simp [h1, h2]

/-- A dyadic average keeps exactly the Haar levels it has resolved. -/
theorem haarBlock_apply_dyadicAverage (j N : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    haarBlock j (dyadicAverage N f) = if j ≤ N then haarBlock j f else 0 := by
  rw [← sum_haarBlock_apply N f, haarBlock_apply_finset_sum]
  simp

end
end SparseGridCertificate
