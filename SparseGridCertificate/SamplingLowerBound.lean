import SparseGridCertificate.FourierShells
import Mathlib.LinearAlgebra.Dimension.Constructions

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- Synthesis of a trigonometric polynomial from a finite set of frequencies. -/
noncomputable def synthesizeFourier {d : ℕ} (frequencies : Finset (Fin d → ℤ)) :
    (frequencies → ℂ) →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  Fintype.linearCombination ℂ (fun k : frequencies => mFourier k.val)

theorem synthesizeFourier_apply {d : ℕ} (frequencies : Finset (Fin d → ℤ))
    (coeff : frequencies → ℂ) (x : UnitAddTorus (Fin d)) :
    synthesizeFourier frequencies coeff x = ∑ k : frequencies, coeff k * mFourier k.val x := by
  simp [synthesizeFourier, Fintype.linearCombination_apply]

section FourierCoefficients

private theorem linearIndependent_mFourier_subset {d : ℕ} (frequencies : Finset (Fin d → ℤ)) :
    LinearIndependent ℂ (fun k : frequencies => mFourier k.val) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hzero
  have hLp := congrArg (ContinuousMap.toLp (E := ℂ) 2
    (volume : Measure (UnitAddTorus (Fin d))) ℂ) hzero
  simp only [map_sum, map_smul, map_zero] at hLp
  have hli : LinearIndependent ℂ (fun k : frequencies => mFourierLp 2 k.val) :=
    (UnitAddTorus.orthonormal_mFourier (d := Fin d)).linearIndependent.comp
      Subtype.val Subtype.val_injective
  exact Fintype.linearIndependent_iff.mp hli coeff hLp

theorem synthesizeFourier_injective {d : ℕ} (frequencies : Finset (Fin d → ℤ)) :
    Function.Injective (synthesizeFourier frequencies) :=
  (linearIndependent_mFourier_subset frequencies).fintypeLinearCombination_injective

private noncomputable def evaluateSamples {X : Type*} (nodes : Finset X) [TopologicalSpace X] :
    C(X, ℂ) →ₗ[ℂ] (nodes → ℂ) where
  toFun f x := f x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimensional part of the linear-sampling lower bound. If a Fourier
space has more frequencies than sampled sites, it contains a nonzero
trigonometric polynomial vanishing at every sampled site. -/
theorem exists_nonzero_synthesizeFourier_vanishing {d : ℕ}
    (frequencies : Finset (Fin d → ℤ)) (nodes : Finset (UnitAddTorus (Fin d)))
    (hcard : nodes.card < frequencies.card) :
    ∃ coeff : frequencies → ℂ, synthesizeFourier frequencies coeff ≠ 0 ∧
      ∀ x ∈ nodes, synthesizeFourier frequencies coeff x = 0 := by
  let eval := (evaluateSamples nodes).comp (synthesizeFourier frequencies)
  have hn : ¬ Function.Injective eval := by
    intro hi
    have hrank := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrank
    exact hcard.not_ge hrank
  obtain ⟨a, b, hab, han⟩ := Function.not_injective_iff.mp hn
  have hzero : eval (a - b) = 0 := by rw [map_sub, hab, sub_self]
  refine ⟨a - b, ?_, ?_⟩
  · intro hs
    have heq : synthesizeFourier frequencies (a - b) = synthesizeFourier frequencies 0 := by
      simpa only [map_zero] using hs
    exact han (sub_eq_zero.mp (synthesizeFourier_injective frequencies heq))
  · intro x hx
    exact congrFun hzero ⟨x, hx⟩

/-- Application to the exact Fourier shell from the manuscript. -/
theorem exists_nonzero_shell_polynomial_vanishing {d N : ℕ}
    (nodes : Finset (UnitAddTorus (Fin d)))
    (hcard : nodes.card < (Finset.Nat.antidiagonalTuple d N).card * 2 ^ N) :
    ∃ coeff : fourierShell d N → ℂ, synthesizeFourier (fourierShell d N) coeff ≠ 0 ∧
      ∀ x ∈ nodes, synthesizeFourier (fourierShell d N) coeff x = 0 :=
  exists_nonzero_synthesizeFourier_vanishing _ _ (by simpa [fourierShell_card] using hcard)

private theorem mFourierCoeff_character {d : ℕ} (k n : Fin d → ℤ) :
    mFourierCoeff (mFourier k) n = if n = k then 1 else 0 := by
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply, coe_mFourierBasis]
  exact (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) n k

/-- Synthesis has exactly the prescribed coefficients, with no frequencies
outside the index set. -/
theorem mFourierCoeff_synthesizeFourier {d : ℕ} (t : Finset (Fin d → ℤ))
    (coeff : t → ℂ) (n : Fin d → ℤ) :
    mFourierCoeff (synthesizeFourier t coeff) n = if h : n ∈ t then coeff ⟨n, h⟩ else 0 := by
  have heq : mFourierCoeff (synthesizeFourier t coeff) n =
      ∑ k : t, coeff k * mFourierCoeff (mFourier k.val) n := by
    simp only [mFourierCoeff, smul_eq_mul, synthesizeFourier_apply, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun _ => by ring)
    · intro k _
      exact ((mFourier (-n)).continuous.mul (continuous_const.mul (mFourier k.val).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [heq]
  simp_rw [mFourierCoeff_character]
  by_cases hn : n ∈ t
  · rw [dite_eq_left hn, Finset.sum_eq_single (⟨n, hn⟩ : t)]
    · simp
    · intro k _ hne
      have hk : n ≠ k.val := fun h => hne (Subtype.ext h.symm)
      simp [hk]
    · simp
  · rw [dite_eq_right hn]
    exact Finset.sum_eq_zero (fun k _ => by
      have hk : n ≠ k.val := fun h => hn (h ▸ k.property)
      simp [hk])

/-- Every dyadic block of a polynomial supported on one total-level shell
vanishes unless the block has that same total level. -/
theorem fourierBlock_shell_eq_zero {d N : ℕ} (coeff : fourierShell d N → ℂ)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≠ N) (x : UnitAddTorus (Fin d)) :
    fourierBlock k (synthesizeFourier (fourierShell d N) coeff) x = 0 := by
  unfold fourierBlock
  apply Finset.sum_eq_zero
  intro n hn
  rw [mFourierCoeff_synthesizeFourier]
  have hns : n ∉ fourierShell d N := by
    intro ht
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp ht
    have hkj : k ≠ j := by
      intro heq
      exact hk (heq ▸ Finset.Nat.mem_antidiagonalTuple.mp hj)
    exact Finset.disjoint_left.mp (frequencyBox_disjoint hkj) hn hnj
  simp [hns]

end FourierCoefficients

/-- On one shell the mixed smoothness weight factors out of the exact norm. -/
theorem mixedSobolevNorm_of_one_shell {d N : ℕ} (p r : ℝ) (hp : 0 < p)
    (f : UnitAddTorus (Fin d) → ℂ)
    (hvanish : ∀ k : Fin d → ℕ, (∑ i, k i) ≠ N → ∀ x, fourierBlock k f x = 0) :
    mixedSobolevNorm p r f =
      ENNReal.ofReal ((2 : ℝ) ^ (r * (N : ℝ))) * mixedSobolevNorm p 0 f := by
  let weight : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (N : ℝ)))
  let square (k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :=
    ENNReal.ofReal (‖fourierBlock k f x‖ ^ 2)
  have hblock (x : UnitAddTorus (Fin d)) (k : Fin d → ℕ) :
      ENNReal.ofReal ((2 : ℝ) ^ (2 * r * (∑ i, k i : ℕ)) * ‖fourierBlock k f x‖ ^ 2) =
        weight * square k x := by
    by_cases hk : (∑ i, k i) = N
    · rw [hk, ENNReal.ofReal_mul (by positivity)]
    · have hzero : fourierBlock k f x = 0 := hvanish k hk x
      simp [square, hzero]
  let energy (x : UnitAddTorus (Fin d)) : ℝ≥0∞ := ∑' k, square k x
  have hp2 : 0 ≤ p / 2 := by positivity
  have hpinv : 0 ≤ p⁻¹ := by positivity
  have hw : weight ^ (p / 2) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp2 ENNReal.ofReal_ne_top
  have hleft : mixedSobolevNorm p r f =
      (∫⁻ x : UnitAddTorus (Fin d), (weight * energy x) ^ (p / 2)) ^ p⁻¹ := by
    unfold mixedSobolevNorm
    congr 1
    apply lintegral_congr
    intro x
    congr 1
    simp only [hblock, energy, ENNReal.tsum_mul_left]
  have hright : mixedSobolevNorm p 0 f =
      (∫⁻ x : UnitAddTorus (Fin d), energy x ^ (p / 2)) ^ p⁻¹ := by
    simp only [mixedSobolevNorm, energy, square, mul_zero, zero_mul, Real.rpow_zero, one_mul]
  rw [hleft, hright]
  simp_rw [ENNReal.mul_rpow_of_nonneg weight _ hp2]
  rw [lintegral_const_mul' _ _ hw, ENNReal.mul_rpow_of_nonneg _ _ hpinv, ← ENNReal.rpow_mul]
  have he : p / 2 * p⁻¹ = (1 / 2 : ℝ) := by field_simp
  rw [he]
  have hweight : weight ^ (1 / 2 : ℝ) = ENNReal.ofReal ((2 : ℝ) ^ (r * (N : ℝ))) := by
    dsimp [weight]
    rw [ENNReal.ofReal_rpow_of_pos (show (0 : ℝ) < (2 : ℝ) ^ (2 * r * (N : ℝ)) by positivity),
      ← Real.rpow_mul (by norm_num)]
    congr 2
    ring
  rw [hweight]

theorem mixedSobolevNorm_shell {d N : ℕ} (p r : ℝ) (hp : 0 < p)
    (coeff : fourierShell d N → ℂ) :
    mixedSobolevNorm p r (synthesizeFourier (fourierShell d N) coeff) =
      ENNReal.ofReal ((2 : ℝ) ^ (r * (N : ℝ))) *
        mixedSobolevNorm p 0 (synthesizeFourier (fourierShell d N) coeff) :=
  mixedSobolevNorm_of_one_shell p r hp _ (fourierBlock_shell_eq_zero coeff)

end SparseGridCertificate
