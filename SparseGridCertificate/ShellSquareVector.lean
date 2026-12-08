import SparseGridCertificate.SamplingKernelBasis
import FunctionSpaces.Analysis.Lp.LintegralForm

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

variable {d : ℕ}

private def shellLevels (d N : ℕ) := Finset.Nat.antidiagonalTuple d N

private theorem frequencyBox_subset_shell {N : ℕ} {k : Fin d → ℕ} (hk : k ∈ shellLevels d N) :
    frequencyBox k ⊆ fourierShell d N :=
  fun _ hn => Finset.mem_biUnion.mpr ⟨k, hk, hn⟩

/-- The selected sharp block of a shell polynomial, as a restricted
evaluation sum on the original vector of frequencies. -/
theorem fourierBlock_synthesizeFourier_shell {N : ℕ} (k : Fin d → ℕ) (hk : k ∈ shellLevels d N)
    (b : fourierShell d N → ℂ) (x : UnitAddTorus (Fin d)) :
    fourierBlock k (synthesizeFourier (fourierShell d N) b) x =
      ∑ n : fourierShell d N with n.val ∈ frequencyBox k, b n * mFourier n.val x := by
  let F := fourierShell d N
  let c (n : Fin d → ℤ) := if hn : n ∈ F then b ⟨n, hn⟩ else 0
  have hc : ∀ n : F, c n.val = b n := fun n => dite_eq_left n.property
  have hsub : frequencyBox k ⊆ F := frequencyBox_subset_shell hk
  unfold fourierBlock
  simp only [mFourierCoeff_synthesizeFourier]
  change (∑ n ∈ frequencyBox k, c n * mFourier n x) = _
  rw [Finset.sum_filter]
  have he (n : F) : (if n.val ∈ frequencyBox k then b n * mFourier n.val x else 0) =
      (fun z => if z ∈ frequencyBox k then c z * mFourier z x else 0) n.val := by simp only [hc]
  simp_rw [he]
  rw [Finset.sum_coe_sort F (fun z => if z ∈ frequencyBox k then c z * mFourier z x else 0),
    ← Finset.sum_filter, Finset.filter_mem_eq_of_subset hsub]

/-- The finite vector of sharp Fourier blocks on a specified shell. -/
noncomputable def shellSquareVector {N : ℕ} (b : fourierShell d N → ℂ)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℂ (shellLevels d N) :=
  WithLp.toLp 2 fun k => fourierBlock k.val (synthesizeFourier (fourierShell d N) b) x

theorem continuous_shellSquareVector {N : ℕ} (b : fourierShell d N → ℂ) :
    Continuous (shellSquareVector b) := by
  unfold shellSquareVector
  apply (PiLp.continuous_toLp 2 (fun _ : shellLevels d N => ℂ)).comp
  apply continuous_pi
  intro k
  unfold fourierBlock
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (mFourier n).continuous)

/-- For each spatial point, the total block energy of an orthonormal
coefficient family is at most the full shell dimension. -/
theorem sum_norm_sq_shellSquareVector_le {N : ℕ} {ι : Type*} [Fintype ι]
    (b : ι → EuclideanSpace ℂ (fourierShell d N)) (hb : Orthonormal ℂ b)
    (x : UnitAddTorus (Fin d)) :
    ∑ i, ‖shellSquareVector (fun n => b i n) x‖ ^ 2 ≤ (fourierShell d N).card := by
  let F := fourierShell d N
  let B (k : shellLevels d N) : Finset F :=
    Finset.univ.filter fun n => n.val ∈ frequencyBox k.val
  classical
  have hcard (k : shellLevels d N) : (B k).card ≤ (frequencyBox k.val).card := by
    refine Finset.card_le_card_of_injOn Subtype.val
      (fun n hn => (Finset.mem_filter.mp hn).2) Subtype.val_injective.injOn
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ k : shellLevels d N, ((frequencyBox k.val).card : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      simp only [shellSquareVector, PiLp.toLp_apply, fourierBlock_synthesizeFourier_shell _ k.property]
      exact (sum_norm_restricted_fourier_eval_sq_le b hb (B k) x).trans (by exact_mod_cast hcard k)
    _ = _ := by
      rw [Finset.sum_coe_sort (shellLevels d N) (fun k => ((frequencyBox k).card : ℝ))]
      unfold fourierShell shellLevels
      rw [Finset.card_biUnion (fun _ _ _ _ h => frequencyBox_disjoint h)]
      push_cast
      rfl

/-- For finite shell polynomials the usual (L^p) norm of the vector is
the unweighted sharp square-function norm. -/
theorem mixedSobolevNorm_zero_shell_eq {N : ℕ} (p : ℝ) (hp : 0 < p)
    (b : fourierShell d N → ℂ) :
    mixedSobolevNorm p 0 (synthesizeFourier (fourierShell d N) b) =
      eLpNorm (shellSquareVector b) (ENNReal.ofReal p) volume := by
  have hh (x : UnitAddTorus (Fin d)) :
      (∑' k : Fin d → ℕ,
        ENNReal.ofReal (‖fourierBlock k (synthesizeFourier (fourierShell d N) b) x‖ ^ 2)) =
        ‖shellSquareVector b x‖ₑ ^ (2 : ℝ) := by
    rw [tsum_eq_sum (s := shellLevels d N)]
    · rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact (Finset.sum_coe_sort (shellLevels d N) _).symm
    · intro k hk
      have hk' : (∑ i, k i) ≠ N := fun h => hk (Finset.Nat.mem_antidiagonalTuple.mpr h)
      rw [fourierBlock_shell_eq_zero b k hk' x]
      simp
  simp only [mixedSobolevNorm, mul_zero, zero_mul, Real.rpow_zero, one_mul, hh]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    (continuous_shellSquareVector b).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring, one_div]

/-- The block vector is linear in the coefficients, including for real
sign combinations of complex polynomials. -/
theorem shellSquareVector_sum_smul {N : ℕ} {ι : Type*} [Fintype ι]
    (b : ι → (fourierShell d N → ℂ)) (w : ι → ℝ) (x : UnitAddTorus (Fin d)) :
    shellSquareVector (∑ i, w i • b i) x = ∑ i, w i • shellSquareVector (b i) x := by
  ext k
  simp only [shellSquareVector, PiLp.toLp_apply, WithLp.ofLp_sum, PiLp.smul_apply,
    fourierBlock_synthesizeFourier_shell _ k.property, Finset.sum_apply, Pi.smul_apply]
  simp_rw [Finset.sum_mul, smul_mul_assoc, Finset.smul_sum]
  exact Finset.sum_comm

/-- The selected shell blocks sum pointwise to the original polynomial. -/
theorem sum_shell_blocks_eq {N : ℕ} (b : fourierShell d N → ℂ) (x : UnitAddTorus (Fin d)) :
    ∑ k : shellLevels d N, shellSquareVector b x k =
      synthesizeFourier (fourierShell d N) b x := by
  let c (n : Fin d → ℤ) := mFourierCoeff (synthesizeFourier (fourierShell d N) b) n
  have hc (n : fourierShell d N) : c n.val = b n := by
    dsimp [c]
    rw [mFourierCoeff_synthesizeFourier, dite_eq_left n.property]
  change (∑ k : shellLevels d N, ∑ n ∈ frequencyBox k.val, c n * mFourier n x) = _
  rw [Finset.sum_coe_sort (shellLevels d N) (fun k => ∑ n ∈ frequencyBox k, c n * mFourier n x)]
  rw [← Finset.sum_biUnion (fun _ _ _ _ h => frequencyBox_disjoint h)]
  change (∑ n ∈ fourierShell d N, c n * mFourier n x) = _
  rw [← Finset.sum_coe_sort (fourierShell d N) (fun n => c n * mFourier n x)]
  simp only [hc, synthesizeFourier_apply]

theorem shellSquareVector_smul {N : ℕ} (b : fourierShell d N → ℂ) (r : ℝ)
    (x : UnitAddTorus (Fin d)) : shellSquareVector (r • b) x = r • shellSquareVector b x := by
  ext k
  simp only [shellSquareVector, PiLp.toLp_apply, PiLp.smul_apply,
    fourierBlock_synthesizeFourier_shell _ k.property, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]

end SparseGridCertificate
