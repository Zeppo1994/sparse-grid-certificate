import SparseGridCertificate.TrigTensorDifferencePolynomial
import SparseGridCertificate.FourierShells
import SparseGridCertificate.SamplingLowerBound
import SparseGridCertificate.HaarAnalysisFourierProjection

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical
namespace SparseGridCertificate

/-- The actual half-open interpolation modes are strictly smaller than 2^j. -/
theorem trigModes_natAbs_lt_pow (j : ℕ) (n : ℤ) (hn : n ∈ trigModes j) :
    n.natAbs < 2 ^ j := by
  by_cases hj : j = 0
  · subst j
    simp [trigModes] at hn
    subst n
    simp
  · have hm : -(2 ^ (j - 1) : ℤ) ≤ n ∧ n < (2 ^ (j - 1) : ℤ) := by
      simpa [trigModes, hj] using hn
    have hb : n.natAbs ≤ 2 ^ (j - 1) := by
      have hh : (n.natAbs : ℤ) ≤ 2 ^ (j - 1) := by omega
      exact_mod_cast hh
    have ht : 2 ^ (j - 1) < (2 : ℕ) ^ j := by
      have he : j - 1 + 1 = j := by omega
      have hp : (0 : ℕ) < 2 ^ (j - 1) := by positivity
      calc
        2 ^ (j - 1) < 2 ^ (j - 1) * 2 := by omega
        _ = 2 ^ j := by rw [← pow_succ, he]
    exact hb.trans_lt ht

/-- Each mode of the jth interpolant belongs to a sharp band of level at most j. -/
theorem frequencyLevel_le_of_mem_trigModes (j : ℕ) (n : ℤ) (hn : n ∈ trigModes j) :
    frequencyLevel n ≤ j := by
  by_contra h
  have hk : j + 1 ≤ frequencyLevel n := by omega
  obtain ⟨k, hkEq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : frequencyLevel n ≠ 0)
  have hband := (mem_frequencyBand (frequencyLevel n) n).mp (mem_frequencyBand_frequencyLevel n)
  rw [hkEq, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)] at hband
  have hjk : j ≤ k := by omega
  have hpow : (2 : ℕ) ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
  have ht := trigModes_natAbs_lt_pow j n hn
  omega

/-- A tensor difference has no Fourier coefficient above its level
rectangle in the sharp dyadic partition. -/
theorem trigTensorDifference_coeff_eq_zero_of_level {d : ℕ}
    (v : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) (n : Fin d → ℤ)
    (hn : ∃ i, v i < frequencyLevel (n i)) :
    mFourierCoeff (trigTensorDifference v f) n = 0 := by
  obtain ⟨S, c, hS, he⟩ := trigTensorDifference_torusFinitePolynomial_exact_modes v f
  have hnS : n ∉ S := by
    intro hmem
    obtain ⟨i, hi⟩ := hn
    rcases hS n hmem i with hm | ⟨hv, hm⟩
    · exact (not_le_of_gt hi) (frequencyLevel_le_of_mem_trigModes (v i) (n i) hm)
    · exact (not_le_of_gt hi) ((frequencyLevel_le_of_mem_trigModes (v i - 1) (n i) hm).trans (Nat.sub_le _ _))
  have heq : torusFinitePolynomial S c = synthesizeFourier S (fun m => c m.val) := by
    funext x
    rw [synthesizeFourier_apply, torusFinitePolynomial, ← Finset.sum_coe_sort S]
  rw [he, heq, mFourierCoeff_synthesizeFourier]
  simp [hnS]

/-- The coefficient of any sparse-grid interpolant vanishes outside the
sharp hyperbolic cross indexed by total dyadic level N. -/
theorem trigSparseGrid_coeff_eq_zero_of_total_level {d : ℕ} (N : ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (n : Fin d → ℤ)
    (hn : N < ∑ i, frequencyLevel (n i)) :
    mFourierCoeff (trigSparseGrid N f) n = 0 := by
  have hcont (v : Fin d → ℕ) : Continuous (trigTensorDifference v f) := by
    obtain ⟨S, c, _, he⟩ := trigTensorDifference_torusFinitePolynomial_exact_modes v f
    rw [he]
    unfold torusFinitePolynomial
    fun_prop
  have heq : trigSparseGrid N f = ∑ v ∈ trigIndexSet d N, trigTensorDifference v f := by
    funext x
    simp only [trigSparseGrid, Finset.sum_apply]
  rw [heq]
  unfold mFourierCoeff
  simp only [Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro v hv
    change mFourierCoeff (trigTensorDifference v f) n = 0
    apply trigTensorDifference_coeff_eq_zero_of_level
    by_contra h
    push Not at h
    have hs : (∑ i, frequencyLevel (n i)) ≤ ∑ i, v i := Finset.sum_le_sum (fun i _ => h i)
    have hv' := (mem_trigIndexSet v).mp hv
    omega
  · intro v hv
    exact ((mFourier (-n)).continuous.mul (hcont v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The hyperbolic Fourier projection retains precisely frequencies of
total dyadic level at most N. -/
theorem mFourierCoeff_torusHyperbolicFourierProjection {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (N : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    (n : Fin (d + 1) → ℤ) :
    mFourierCoeff (torusHyperbolicFourierProjection N f) n =
      if (∑ i, frequencyLevel (n i)) ≤ N then mFourierCoeff f n else 0 := by
  rw [torusHyperbolicFourierProjection_apply, Torus.mFourierCoeff_sum]
  simp only [mFourierCoeff_fourierBlockLp]
  have he (k : Fin (d + 1) → ℕ) : n ∈ frequencyBox k ↔ k = (fun i => frequencyLevel (n i)) := by
    constructor
    · intro hk
      funext i
      exact (frequencyLevel_eq_of_mem_frequencyBand ((Fintype.mem_piFinset.mp hk) i)).symm
    · intro hk
      subst k
      exact Fintype.mem_piFinset.mpr (fun i => mem_frequencyBand_frequencyLevel (n i))
  simp only [he, Finset.sum_ite_eq', mem_tensorSparseLevels_iff_sum_le]

/-- Every sample interpolant is continuous even for an arbitrary input function. -/
theorem continuous_trigSparseGrid_of_any {d : ℕ} (N : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    Continuous (trigSparseGrid N f) := by
  have h (v : Fin d → ℕ) : Continuous (trigTensorDifference v f) := by
    obtain ⟨S, c, _, he⟩ := trigTensorDifference_torusFinitePolynomial_exact_modes v f
    rw [he]
    unfold torusFinitePolynomial
    fun_prop
  unfold trigSparseGrid
  exact continuous_finsetSum _ (fun v _ => h v)

/-- The sharp hyperbolic projection fixes the actual sparse-grid output. -/
theorem torusHyperbolicFourierProjection_trigSparseGrid {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (N : ℕ) (f : UnitAddTorus (Fin (d + 1)) → ℂ) :
    torusHyperbolicFourierProjection N
      (ContinuousMap.toLp (E := ℂ) p (volume : Measure (UnitAddTorus (Fin (d + 1)))) ℂ
        ⟨trigSparseGrid N f, continuous_trigSparseGrid_of_any N f⟩) =
      (ContinuousMap.toLp (E := ℂ) p (volume : Measure (UnitAddTorus (Fin (d + 1)))) ℂ
        ⟨trigSparseGrid N f, continuous_trigSparseGrid_of_any N f⟩) := by
  apply Torus.eq_of_mFourierCoeff_eq
  intro n
  rw [mFourierCoeff_torusHyperbolicFourierProjection]
  split_ifs with h
  · rfl
  · have hz := trigSparseGrid_coeff_eq_zero_of_total_level N f n (by omega)
    have he := ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus (Fin (d + 1))))
      ⟨trigSparseGrid N f, continuous_trigSparseGrid_of_any N f⟩
    rw [Torus.mFourierCoeff_congr_ae he]
    change 0 = mFourierCoeff (trigSparseGrid N f) n
    exact hz.symm

/-- The hyperbolic Fourier partial sum fixes the sparse-grid interpolant
pointwise, including for noncontinuous sample inputs. -/
theorem hyperbolicFourierSum_trigSparseGrid {d : ℕ} (N : ℕ)
    (f : UnitAddTorus (Fin (d + 1)) → ℂ) :
    hyperbolicFourierSum N (trigSparseGrid N f) = trigSparseGrid N f := by
  let g : C(UnitAddTorus (Fin (d + 1)), ℂ) :=
    ⟨trigSparseGrid N f, continuous_trigSparseGrid_of_any N f⟩
  let G := ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin (d + 1)))) ℂ g
  have hG : (G : UnitAddTorus (Fin (d + 1)) → ℂ) =ᵐ[volume] g := ContinuousMap.coeFn_toLp volume g
  have hsum : hyperbolicFourierSum N (G : UnitAddTorus (Fin (d + 1)) → ℂ) =
      hyperbolicFourierSum N g := by
    unfold hyperbolicFourierSum
    apply Finset.sum_congr rfl
    intro k hk
    funext x
    simp only [fourierBlock, Torus.mFourierCoeff_congr_ae hG]
  have hproj := torusHyperbolicFourierProjection_ae N G
  have hfix : torusHyperbolicFourierProjection N G = G :=
    torusHyperbolicFourierProjection_trigSparseGrid N f
  rw [hfix] at hproj
  change (G : UnitAddTorus (Fin (d + 1)) → ℂ) =ᵐ[volume] hyperbolicFourierSum N G at hproj
  rw [hsum] at hproj
  have hae : hyperbolicFourierSum N g =ᵐ[volume] g := hproj.symm.trans hG
  let H : C(UnitAddTorus (Fin (d + 1)), ℂ) :=
    ⟨hyperbolicFourierSum N g, continuous_torusHyperbolicFourierPolynomial N g⟩
  have hEq : H = g := by
    apply ContinuousMap.toLp_injective (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) volume
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp volume H).trans (hae.trans (ContinuousMap.coeFn_toLp volume g).symm)
  exact congrArg (fun h : C(UnitAddTorus (Fin (d + 1)), ℂ) => (h : UnitAddTorus (Fin (d + 1)) → ℂ)) hEq

end SparseGridCertificate
