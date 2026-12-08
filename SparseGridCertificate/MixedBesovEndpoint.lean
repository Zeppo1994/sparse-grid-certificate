import SparseGridCertificate.FourierRectNikolskii
import SparseGridCertificate.HaarAnalysisSmoothPartition

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

noncomputable section

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private abbrev L (d : ℕ) (p : ℝ) :=
  Lp ℂ (ENNReal.ofReal p) (volume : Measure (X d))

/-- The periodic mixed Besov norm defined by the tensor smooth blocks. -/
def mixedBesovNorm {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (r : ℝ) (q : ℝ≥0∞) (f : L d p) : ℝ≥0∞ :=
  ENNReal.lqNorm q fun j : Fin (d + 1) → ℕ =>
    Rd.mixedWeight r j * ‖torusMixedSmoothBlock ENNReal.ofReal_ne_top j f‖ₑ

private theorem sum_circleSmoothSymbol (n : ℤ) :
    (∑ j ∈ Finset.range (frequencyLevel n + 1), circleSmoothSymbol j n) = 1 := by
  let k := frequencyLevel n
  have hn := mem_frequencyBand_frequencyLevel n
  have h := sharpBand_smooth_multiplier_sum k n hn
  change circleSmoothSymbol k n + (if k = 0 then 0 else circleSmoothSymbol (k - 1) n) = 1 at h
  change (∑ j ∈ Finset.range (k + 1), circleSmoothSymbol j n) = 1
  by_cases hk : k = 0
  · simpa [hk] using h
  · rw [Finset.sum_range_succ]
    have hsum : (∑ j ∈ Finset.range k, circleSmoothSymbol j n) = circleSmoothSymbol (k - 1) n := by
      apply Finset.sum_eq_single (k - 1)
      · intro j hj hne
        have hj' := Finset.mem_range.mp hj
        by_contra hz
        have ho := smoothSharpFrequency_overlap j k n hn hz
        omega
      · intro hj
        exact (hj (Finset.mem_range.mpr (by omega))).elim
    rw [hsum, add_comm]
    simpa [hk] using h

private theorem sum_tensorSmoothSymbol {d : ℕ} (n : Fin d → ℤ) :
    (∑' j : Fin d → ℕ, ∏ i, circleSmoothSymbol (j i) (n i)) = 1 := by
  let S : Fin d → Finset ℕ := fun i => Finset.range (frequencyLevel (n i) + 1)
  rw [tsum_eq_sum (s := Fintype.piFinset S), ← Finset.prod_univ_sum S (fun i j => circleSmoothSymbol j (n i))]
  · simp [S, sum_circleSmoothSymbol]
  · intro j hj
    obtain ⟨i, hi⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr hj)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_contra hz
    have hu := smoothSharpFrequency_overlap (j i) (frequencyLevel (n i)) (n i)
      (mem_frequencyBand_frequencyLevel _) hz
    exact hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hu.1))

private def besovPolynomial {d : ℕ} {p : ℝ} (f : L d p) (j : Fin (d + 1) → ℕ) :
    C(X d, ℂ) :=
  ⟨torusMixedSmoothPolynomial j f, continuous_torusFinitePolynomial _ _⟩

private theorem besovPolynomial_mem_rectangular {d : ℕ} {p : ℝ} (f : L d p)
    (j : Fin (d + 1) → ℕ) :
    BoundedContinuousFunction.mkOfCompact (besovPolynomial f j) ∈
      rectangularTrigPoly (fun i => 2 ^ (j i + 1)) := by
  have he : BoundedContinuousFunction.mkOfCompact (besovPolynomial f j) =
      ∑ n ∈ smoothFrequencySupport j,
        ((∏ i, circleSmoothSymbol (j i) (n i)) * mFourierCoeff f n) • Torus.trigMonomial n := by
    ext x
    simp [besovPolynomial, torusMixedSmoothPolynomial, torusFinitePolynomial, Torus.trigMonomial_apply]
  rw [he]
  apply Submodule.sum_mem
  intro n hn
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨n, (mem_rectangularFrequencyBox _ _).mpr ?_, rfl⟩
  intro i
  obtain ⟨k, hk, hkn⟩ := Finset.mem_biUnion.mp hn
  have hi := Fintype.mem_piFinset.mp hk i
  have hki : k i ≤ j i + 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  exact (((mem_frequencyBox k n).mp hkn i).2).trans_le
    (Nat.pow_le_pow_right (by norm_num) hki)

/-- At the mixed Besov endpoint (r=1/p), summability exponent (0<q≤1)
gives a unique continuous representative and a quantitative uniform bound. -/
theorem exists_mixedBesov_continuousEmbedding {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : L d p, mixedBesovNorm p⁻¹ q f < ∞ →
      ∃! g : C(X d, ℂ), (⇑g) =ᵐ[volume] f ∧ ‖g‖ₑ ≤ C * mixedBesovNorm p⁻¹ q f := by
  obtain ⟨K, hK, hnik⟩ := exists_rectangularTrigPoly_enorm_le (d := d + 1) p hp
  let C := K * (2 : ℝ≥0∞) ^ ((d + 1 : ℝ) / p)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top hK (ENNReal.two_rpow_ne_top _)
  refine ⟨C, hC, fun f hf => ?_⟩
  let V (j : Fin (d + 1) → ℕ) := Rd.mixedWeight p⁻¹ j *
    ‖torusMixedSmoothBlock ENNReal.ofReal_ne_top j f‖ₑ
  have hbound (j : Fin (d + 1) → ℕ) : ‖besovPolynomial f j‖ₑ ≤ C * V j := by
    let T := BoundedContinuousFunction.mkOfCompact (besovPolynomial f j)
    have hT := hnik (fun i => j i + 1) T (besovPolynomial_mem_rectangular f j)
    have hnorm : ‖besovPolynomial f j‖ₑ = ‖T‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      rfl
    have hLp : eLpNorm T (ENNReal.ofReal p) volume =
        ‖torusMixedSmoothBlock ENNReal.ofReal_ne_top j f‖ₑ :=
      (eLpNorm_congr_ae (torusMixedSmoothBlock_ae_polynomial ENNReal.ofReal_ne_top j f).symm).trans
        (Lp.eNorm_def _).symm
    rw [hnorm]
    refine hT.trans_eq ?_
    have hpow : ((2 : ℝ≥0∞) ^ ((∑ i, (j i + 1) : ℕ) / p)) =
        (2 : ℝ≥0∞) ^ ((d + 1 : ℝ) / p) * Rd.mixedWeight p⁻¹ j := by
      have hweight : Rd.mixedWeight p⁻¹ j =
          ENNReal.dyadicWeight p⁻¹ (∑ i, j i) := by
        unfold Rd.mixedWeight
        induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ENNReal.dyadicWeight_add_nat]
      rw [hweight, ENNReal.dyadicWeight, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
      congr 1
      simp [Finset.sum_add_distrib, div_eq_mul_inv, add_mul, add_comm]
    rw [hLp, hpow]
    simp only [C, V, mul_assoc]
  have hsumNorm : (∑' j, ‖besovPolynomial f j‖ₑ) ≤ C * mixedBesovNorm p⁻¹ q f := calc
    _ ≤ ∑' j, C * V j := tsum_le_tsum hbound
    _ = C * ENNReal.lqNorm 1 V := by rw [ENNReal.tsum_mul_left, ENNReal.lqNorm_one]
    _ ≤ _ := mul_le_mul_right (ENNReal.lqNorm_le_lqNorm_of_le hq0 hq V) C
  have hsum : Summable (besovPolynomial f) :=
    Summable.of_eNorm (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hf.ne) hsumNorm)
  let g : C(X d, ℂ) := ∑' j, besovPolynomial f j
  let T : C(X d, ℂ) →L[ℂ] L d p := ContinuousMap.toLp _ volume ℂ
  have hT (u : C(X d, ℂ)) : T u =ᵐ[volume] u := ContinuousMap.coeFn_toLp volume u
  have hg : T g = f := by
    apply Torus.eq_of_mFourierCoeff_eq
    intro n
    let coeff := (Torus.coeffCLM (ENNReal.ofReal p) n).comp T
    have hcoeff (u : C(X d, ℂ)) : coeff u = mFourierCoeff u n :=
      Torus.mFourierCoeff_congr_ae (hT u) n
    have hblock (j : Fin (d + 1) → ℕ) :
        coeff (besovPolynomial f j) = (∏ i, circleSmoothSymbol (j i) (n i)) * mFourierCoeff f n :=
      (hcoeff _).trans (mFourierCoeff_torusMixedSmoothPolynomial ENNReal.ofReal_ne_top j f n)
    change coeff g = mFourierCoeff f n
    dsimp only [g]
    rw [ContinuousLinearMap.map_tsum _ hsum]
    simp_rw [hblock]
    rw [tsum_mul_right, sum_tensorSmoothSymbol, one_mul]
  have heq : (⇑g) =ᵐ[volume] f := (hT g).symm.trans (congrArg (fun u : L d p => (⇑u : X d → ℂ)) hg).eventuallyEq
  refine ⟨g, ⟨heq, (eNorm_tsum_le_tsum_eNorm (f := besovPolynomial f)).trans hsumNorm⟩, ?_⟩
  intro u hu
  apply ContinuousMap.toLp_injective (p := ENNReal.ofReal p) (𝕜 := ℂ) volume
  apply Lp.ext
  exact (hT u).trans (hu.1.trans (heq.symm.trans (hT g).symm))

end

end SparseGridCertificate
