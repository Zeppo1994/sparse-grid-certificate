import SparseGridCertificate.HaarAnalysis
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Unconditional
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal unitInterval

namespace SparseGridCertificate
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A positive Haar level is the sum of its breadth-first basis coordinates. -/
theorem haarBlock_succ_eq_basis_sum (hp : p ≠ ∞) (j : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    haarBlock (j + 1) f =
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        (TauCeti.unitInterval.haarBasis 𝕜 p hp).coord n f •
          TauCeti.unitInterval.haarBasis 𝕜 p hp n := by
  have hle : (2 : ℕ) ^ j ≤ 2 ^ (j + 1) := by
    exact pow_le_pow_right' (by norm_num) (by omega)
  rw [Finset.sum_Ico_eq_sub _ hle, ← SchauderBasis.proj_apply,
    ← SchauderBasis.proj_apply, TauCeti.unitInterval.haarBasis_proj]
  rfl

/-- The level-zero Haar block is the constant basis coordinate. -/
theorem haarBlock_zero_eq_basis (hp : p ≠ ∞) (f : Lp 𝕜 p (volume : Measure I)) :
    haarBlock 0 f = (TauCeti.unitInterval.haarBasis 𝕜 p hp).coord 0 f •
      TauCeti.unitInterval.haarBasis 𝕜 p hp 0 := by
  have h := (SchauderBasis.proj_apply (TauCeti.unitInterval.haarBasis 𝕜 p hp) 1 f).symm
  simpa [TauCeti.unitInterval.haarBasis_proj, haarBlock, dyadicAverage] using h.symm

/-- A level-wise sign multiplier is the corresponding Haar-basis multiplier
when the sign is constant on each dyadic level. -/
theorem sum_signed_haarBlocks_eq_basis_sum (hp : p ≠ ∞)
    (ε e : ℕ → ℝ) (h0 : e 0 = ε 0)
    (hlevel : ∀ j n, n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)) → e n = ε (j + 1))
    (J : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    ∑ j ∈ Finset.range (J + 1), (ε j : 𝕜) • haarBlock j f =
      ∑ n ∈ Finset.range (2 ^ J), (e n : 𝕜) •
        ((TauCeti.unitInterval.haarBasis 𝕜 p hp).coord n f •
          TauCeti.unitInterval.haarBasis 𝕜 p hp n) := by
  induction J with
  | zero =>
    simp [haarBlock_zero_eq_basis hp, h0]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, haarBlock_succ_eq_basis_sum hp]
    rw [Finset.smul_sum]
    have heq : (∑ n ∈ Finset.Ico (2 ^ J) (2 ^ (J + 1)), (ε (J + 1) : 𝕜) •
        ((TauCeti.unitInterval.haarBasis 𝕜 p hp).coord n f •
          TauCeti.unitInterval.haarBasis 𝕜 p hp n)) =
        ∑ n ∈ Finset.Ico (2 ^ J) (2 ^ (J + 1)), (e n : 𝕜) •
        ((TauCeti.unitInterval.haarBasis 𝕜 p hp).coord n f •
          TauCeti.unitInterval.haarBasis 𝕜 p hp n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hlevel J n hn]
    rw [heq, Finset.sum_range_add_sum_Ico _ (by
      exact pow_le_pow_right' (by norm_num) (by omega))]

/-- Extend level signs to the Haar system in breadth-first order. -/
def haarBasisLevelSign (ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then ε 0 else ε (Nat.log 2 n + 1)

/-- The extension is constant on every positive Haar level. -/
theorem haarBasisLevelSign_eq (ε : ℕ → ℝ) (j n : ℕ)
    (hn : n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1))) :
    haarBasisLevelSign ε n = ε (j + 1) := by
  have hn' := Finset.mem_Ico.mp hn
  have hn0 : n ≠ 0 := by
    have : 0 < (2 : ℕ) ^ j := by positivity
    omega
  simp [haarBasisLevelSign, hn0, Nat.log_eq_of_pow_le_of_lt_pow hn'.1 hn'.2]

/-- Uniform Lp bound for signs on finitely many Haar levels. -/
theorem norm_sum_signed_haarBlocks_le (hp1 : 1 < p) (hp : p ≠ ∞)
    (ε : ℕ → ℝ) (hε : ∀ j, |ε j| = 1) (J : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    ‖∑ j ∈ Finset.range (J + 1), (ε j : 𝕜) • haarBlock j f‖ ≤
      2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) * ‖f‖ := by
  rw [sum_signed_haarBlocks_eq_basis_sum hp ε (haarBasisLevelSign ε)
    (by simp [haarBasisLevelSign]) (haarBasisLevelSign_eq ε)]
  apply TauCeti.unitInterval.norm_sum_signed_coord_haarBasis_le hp1 hp
  intro n
  simp only [haarBasisLevelSign]
  split_ifs <;> apply hε

/-- A Haar block selects its signed term from a finite transform. -/
theorem haarBlock_apply_signed_sum (ε : ℕ → ℝ) (s : Finset ℕ) (j : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    haarBlock j (∑ k ∈ s, (ε k : 𝕜) • haarBlock k f) =
      if j ∈ s then (ε j : 𝕜) • haarBlock j f else 0 := by
  classical
  simp [map_sum, haarBlock_apply_haarBlock]

/-- Applying the same signs twice recovers the finite dyadic average. -/
theorem sum_signed_haarBlocks_involution (ε : ℕ → ℝ) (hε : ∀ j, |ε j| = 1)
    (J : ℕ) (f : Lp 𝕜 p (volume : Measure I)) :
    (∑ j ∈ Finset.range (J + 1), (ε j : 𝕜) •
      haarBlock j (∑ k ∈ Finset.range (J + 1), (ε k : 𝕜) • haarBlock k f)) =
      dyadicAverage J f := by
  rw [← sum_haarBlock_apply J f]
  apply Finset.sum_congr rfl
  intro j hj
  rw [haarBlock_apply_signed_sum, ite_eq_left hj, smul_smul]
  have he : ε j * ε j = 1 := by
    nlinarith [sq_abs (ε j), hε j]
  have he' : (ε j : 𝕜) * (ε j : 𝕜) = 1 := by
    exact_mod_cast he
  simp [he']

/-- The signed transform also controls the norm of the unsigned partial sum. -/
theorem norm_dyadicAverage_le_signed_haarBlocks (hp1 : 1 < p) (hp : p ≠ ∞)
    (ε : ℕ → ℝ) (hε : ∀ j, |ε j| = 1) (J : ℕ)
    (f : Lp 𝕜 p (volume : Measure I)) :
    ‖dyadicAverage J f‖ ≤
      2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1) *
        ‖∑ j ∈ Finset.range (J + 1), (ε j : 𝕜) • haarBlock j f‖ := by
  simpa only [sum_signed_haarBlocks_involution ε hε] using
    norm_sum_signed_haarBlocks_le hp1 hp ε hε J
      (∑ k ∈ Finset.range (J + 1), (ε k : 𝕜) • haarBlock k f)

end
end SparseGridCertificate
