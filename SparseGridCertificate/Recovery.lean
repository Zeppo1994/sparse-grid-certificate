import SparseGridCertificate.Theorem1Full
import SparseGridCertificate.TheoremSection5

open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

/-- The two reconstruction rules and their common finite dyadic samples. -/
structure SparseGridRules (d : ℕ) where
  sites : ℕ → Finset (X d)
  haar : (N : ℕ) → (sites N → ℂ) →ₗ[ℂ] (X d → ℂ)
  blended : (N : ℕ) → (sites N → ℂ) →ₗ[ℂ] (X d → ℂ)

noncomputable def SparseGridRules.haarApply {d : ℕ} (R : SparseGridRules d) (N : ℕ)
    (f : X d → ℂ) : X d → ℂ :=
  R.haar N (fun x => f x.val)

noncomputable def SparseGridRules.blendedApply {d : ℕ} (R : SparseGridRules d) (N : ℕ)
    (f : X d → ℂ) : X d → ℂ :=
  R.blended N (fun x => f x.val)

/-- The planar Hammersley rule from Theorem 1. -/
noncomputable def hammersleySparseGridRules : SparseGridRules 1 where
  sites := correctedNodes2
  haar := correctedReconstruction2
  blended := blendedReconstruction2

/-- The rule using one global Faure net at each exactness level. -/
noncomputable def faureSparseGridRules {d a : ℕ} (ha : a ≠ 0) (hd : d + 1 ≤ 2 ^ a) :
    SparseGridRules d where
  sites := faureSharedGridSites ha hd
  haar := faureSharedHaarReconstruction ha hd
  blended := faureSharedBlendedReconstruction ha hd

/-- The manuscript's rules on the torus of dimension `d + 1`. Dimension two
uses Hammersley points and the higher dimensions use shared Faure points. -/
noncomputable def manuscriptSparseGridRules (d : ℕ) : SparseGridRules d :=
  if h : d = 1 then
    h.symm ▸ hammersleySparseGridRules
  else
    faureSparseGridRules (Nat.succ_ne_zero d) (Nat.lt_two_pow_self (n := d + 1)).le

/-- Common sample sites, both recovery estimates, and the sharp sampling rate
in a single theorem for every dimension covered by the manuscript. -/
theorem manuscriptSparseGridRecovery {d : ℕ} (hd : 2 ≤ d + 1) {p r : ℝ} (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) :
    let R := manuscriptSparseGridRules d
    (∃ C : ℕ, 0 < C ∧ ∀ N,
      (R.sites N).card ≤ C * (N + 1) ^ d * 2 ^ N ∧
        ∀ x ∈ R.sites N, ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k) ∧
    (r < 1 → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C R.haarApply) ∧
    (∃ C : ℝ≥0∞, C ≠ ∞ ∧ HaarRecoveryBoundAt p r C R.blendedApply) ∧
    TensorOptimalSamplingRate d p r := by
  by_cases h : d = 1
  · subst d
    have hR : manuscriptSparseGridRules 1 = hammersleySparseGridRules := by
      unfold manuscriptSparseGridRules
      rw [dite_eq_left (rfl : (1 : ℕ) = 1)]
    simp only [hR]
    have hhaar : hammersleySparseGridRules.haarApply = correctedSparseGrid2 := by
      funext N f
      exact correctedReconstruction2_samples N f
    have hblend : hammersleySparseGridRules.blendedApply = blendedSparseGrid2 := by
      funext N f
      exact blendedReconstruction2_samples N f
    rw [hhaar, hblend]
    refine ⟨?_, planarHaarRecovery hp hr, planarBlendedRecovery hp hr,
      planarBlendedOptimalSamplingRate hp hr⟩
    let A : ℝ := 1 + 192 * planarCostSeries
    refine ⟨⌈A⌉₊ + 1, Nat.succ_pos _, fun N => ⟨?_, fun _ hx => correctedNodes2_isDyadic hx⟩⟩
    simp only [hammersleySparseGridRules, pow_one]
    have hA : A ≤ ((⌈A⌉₊ + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil A).trans (by push_cast; linarith)
    exact_mod_cast (correctedNodes2_card_le N).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity)) (by positivity))
  · let ha : 0 < d + 1 := Nat.succ_pos d
    let hda : d + 1 ≤ 2 ^ (d + 1) := (Nat.lt_two_pow_self (n := d + 1)).le
    let R := faureSparseGridRules ha.ne' hda
    have hR : manuscriptSparseGridRules d = R := by
      unfold manuscriptSparseGridRules
      rw [dite_eq_right h]
    simp only [hR]
    have hhaar : R.haarApply = faureSharedHaar ha.ne' hda := by
      funext N f
      exact faureSharedHaarReconstruction_samples ha.ne' hda N f
    have hblend : R.blendedApply = faureSharedBlended ha.ne' hda := by
      funext N f
      exact faureSharedBlendedReconstruction_samples ha.ne' hda N f
    rw [hhaar, hblend]
    obtain ⟨C, hC, hgrid⟩ := faureSharedAlgorithms_common_dyadic_grid hd ha hda
    exact ⟨⟨C, hC, fun N => ⟨(hgrid N).1, (hgrid N).2.1⟩⟩,
      faureSharedHaarRecovery hd ha hda hp hr, faureSharedBlendedRecovery hd ha hda hp hr,
      faureSharedOptimalSamplingRate hd hp hr⟩

end SparseGridCertificate
