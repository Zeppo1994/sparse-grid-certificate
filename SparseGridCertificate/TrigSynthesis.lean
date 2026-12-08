import SparseGridCertificate.TrigRecovery
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import FunctionSpaces.Rd.MixedSmoothness.MixedSequences

open MeasureTheory
open scoped ENNReal DiscreteConvolution Topology TorusHaar
open Filter

namespace SparseGridCertificate

/-- Almost-diagonal `ℓ²` synthesis for a finite sum of vectors. The hypothesis
is the per-input, per-output block estimate, and the conclusion sums over all
output levels. The convolution kernel may be infinite and the statement is
valid without prior summability hypotheses. -/
theorem trig_almostDiagonal_synthesis {G H : Type*} [AddGroup G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : G → H →L[ℂ] H) (u : G → H) (t : Finset G)
    (kernel a : G → ℝ≥0∞)
    (hblock : ∀ k j, j ∈ t → ‖P k (u j)‖ₑ ≤ kernel (k - j) * a j) :
    ∑' k, ‖P k (∑ j ∈ t, u j)‖ₑ ^ 2 ≤
      (∑' k, kernel k) ^ 2 * ∑' j, a j ^ 2 := by
  have hpoint (k : G) : ‖P k (∑ j ∈ t, u j)‖ₑ ≤ (kernel ⋆ᵣ₊ a) k := by
    rw [map_sum, DiscreteConvolution.addRingConvolution_eq_tsum_sub]
    calc
      _ ≤ ∑ j ∈ t, ‖P k (u j)‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ j ∈ t, kernel (k - j) * a j := Finset.sum_le_sum (fun j hj => hblock k j hj)
      _ ≤ _ := sum_le_tsum _
  calc
    _ ≤ ∑' k, (kernel ⋆ᵣ₊ a) k ^ 2 := tsum_le_tsum (fun k => ENNReal.pow_le_pow_left (hpoint k))
    _ ≤ _ := DiscreteConvolution.tsum_addRingConvolution_sq_le' kernel a

/-- Weighted finite synthesis from contractive block maps, a specified overlap
set and a multiplicative weight split. The result is the `ℓ²` almost-diagonal
estimate used after the frequency support of the input pieces is known. -/
theorem trig_weighted_finite_synthesis {G H : Type*} [AddGroup G] [DecidableEq G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : G → H →L[ℂ] H) (u : G → H) (t : Finset G)
    (S : Set G) (w : G → ℝ≥0∞)
    (hsplit : ∀ k j, j ∈ t → k - j ∈ S → w k ≤ w (k - j) * w j)
    (hcontract : ∀ k j, j ∈ t → k - j ∈ S → ‖P k (u j)‖ₑ ≤ ‖u j‖ₑ)
    (hvanish : ∀ k j, j ∈ t → k - j ∉ S → P k (u j) = 0) :
    ∑' k, (w k * ‖P k (∑ j ∈ t, u j)‖ₑ) ^ 2 ≤
      (∑' k, S.indicator w k) ^ 2 *
        ∑' j, ((↑t : Set G).indicator (fun j => w j * ‖u j‖ₑ) j) ^ 2 := by
  have hpoint (k : G) : w k * ‖P k (∑ j ∈ t, u j)‖ₑ ≤
      (S.indicator w ⋆ᵣ₊ (↑t : Set G).indicator (fun j => w j * ‖u j‖ₑ)) k := by
    have hb := DiscreteConvolution.mul_sum_le_addRingConvolution
      (S := S) (A := (↑t : Set G)) (w := w) (N := fun j => ‖P k (u j)‖ₑ)
      (n := fun j => ‖u j‖ₑ) (K := 1) (k := k) (t := t)
      (by intro j hj; exact hj)
      (fun j hj hs => hsplit k j hj hs)
      (by intro j hj hs; simpa using hcontract k j hj hs)
      (by intro j hj hs; simp [hvanish k j hj hs])
    calc
      _ = w k * ‖∑ j ∈ t, P k (u j)‖ₑ := by rw [map_sum]
      _ ≤ w k * ∑ j ∈ t, ‖P k (u j)‖ₑ := by gcongr; exact eNorm_sum_le _ _
      _ ≤ _ := by simpa using hb
  calc
    _ ≤ ∑' k, (S.indicator w ⋆ᵣ₊
        (↑t : Set G).indicator (fun j => w j * ‖u j‖ₑ)) k ^ 2 :=
      tsum_le_tsum (fun k => ENNReal.pow_le_pow_left (hpoint k))
    _ ≤ _ := DiscreteConvolution.tsum_addRingConvolution_sq_le' _ _

/-- A sharp output band can overlap an input dyadic rectangle only one level
above it; the upstream almost-diagonal coefficient bounds that indicator. -/
theorem trig_almostDiagCoeff_one_le (i j : ℕ) (h : i ≤ j + 1) :
    1 ≤ 2 * Rd.almostDiagCoeff 1 i j := by
  by_cases hji : j ≤ i
  · have hi : i = j ∨ i = j + 1 := by omega
    rcases hi with rfl | rfl
    · norm_num [Rd.almostDiagCoeff, ENNReal.dyadicWeight]
    · have htwo : (2 : ℝ≥0∞) * 2⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top
      simp [Rd.almostDiagCoeff, ENNReal.dyadicWeight, ENNReal.rpow_neg_one, htwo]
  · simp [Rd.almostDiagCoeff, hji]

/-- Tensorized one-level overlap bound. -/
theorem trig_almostDiagCoeff_tensor_le {d : ℕ} (k j : Fin d → ℕ)
    (h : ∀ i, k i ≤ j i + 1) :
    1 ≤ (2 : ℝ≥0∞) ^ d * ∏ i, Rd.almostDiagCoeff 1 (k i) (j i) := by
  calc
    1 = ∏ _i : Fin d, (1 : ℝ≥0∞) := by simp
    _ ≤ ∏ i : Fin d, (2 : ℝ≥0∞) * Rd.almostDiagCoeff 1 (k i) (j i) :=
      Finset.prod_le_prod (fun i _ => trig_almostDiagCoeff_one_le (k i) (j i) (h i))
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- Mixed-smoothness `ℓ²` synthesis for finitely many vectors. Each sharp
block map is contractive, and the block of an input piece vanishes more than
one level above that piece in any coordinate. The proof uses the upstream
mixed almost-diagonal lemma, rather than assuming a global synthesis bound. -/
theorem trig_mixed_finite_synthesis {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : (Fin d → ℕ) → H →L[ℂ] H) (u : (Fin d → ℕ) → H)
    (t : Finset (Fin d → ℕ)) (s : ℝ) (hs : 0 ≤ s)
    (hcontract : ∀ k j, j ∈ t → ‖P k (u j)‖ₑ ≤ ‖u j‖ₑ)
    (hvanish : ∀ k j, j ∈ t → (∃ i, j i + 1 < k i) → P k (u j) = 0) :
    ENNReal.lqNorm 2 (fun k => Rd.mixedWeight s k * ‖P k (∑ j ∈ t, u j)‖ₑ) ≤
      (2 * ENNReal.almostDiagonalConst s 1) ^ d *
        ENNReal.lqNorm 2 (fun j => Rd.mixedWeight s j *
          ((↑t : Set (Fin d → ℕ)).indicator (fun j => ‖u j‖ₑ) j)) := by
  classical
  apply Rd.lqNorm_le_of_le_almostDiagonal_pi (q := 2) (C := 2) (L := 1) (by norm_num) hs
  intro k
  rw [map_sum]
  calc
    _ ≤ ∑ j ∈ t, ‖P k (u j)‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ j ∈ t, (2 : ℝ≥0∞) ^ d *
        ((∏ i, Rd.almostDiagCoeff 1 (k i) (j i)) *
          (↑t : Set (Fin d → ℕ)).indicator (fun j => ‖u j‖ₑ) j) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Set.indicator_of_mem hj]
      by_cases h : ∀ i, k i ≤ j i + 1
      · have hb := trig_almostDiagCoeff_tensor_le k j h
        calc
          ‖P k (u j)‖ₑ ≤ ‖u j‖ₑ := hcontract k j hj
          _ ≤ ((2 : ℝ≥0∞) ^ d * ∏ i, Rd.almostDiagCoeff 1 (k i) (j i)) * ‖u j‖ₑ := by
            conv_lhs => rw [← one_mul ‖u j‖ₑ]
            gcongr
          _ = _ := by ring
      · have hv : ∃ i, j i + 1 < k i := by
          push Not at h
          exact h
        simp [hvanish k j hj hv]
    _ = (2 : ℝ≥0∞) ^ d * ∑ j ∈ t,
        (∏ i, Rd.almostDiagCoeff 1 (k i) (j i)) *
          (↑t : Set (Fin d → ℕ)).indicator (fun j => ‖u j‖ₑ) j := by
      rw [Finset.mul_sum]
    _ ≤ _ := by gcongr; exact sum_le_tsum t

/-- The actual sharp Fourier block as a continuous linear map on torus `L²`. -/
noncomputable def torusSharpBlockCLM {d : ℕ} (k : Fin d → ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  ∑ n ∈ frequencyBox k,
    ((innerSL ℂ) (UnitAddTorus.mFourierLp 2 n)).smulRight (UnitAddTorus.mFourierLp 2 n)

/-- The sharp torus block is contractive in `L²`. -/
theorem torusSharpBlockCLM_norm_le {d : ℕ} (k : Fin d → ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ‖torusSharpBlockCLM k f‖ ≤ ‖f‖ := by
  have h := finiteOrthonormalProjection_norm_le (UnitAddTorus.mFourierLp 2)
    (UnitAddTorus.orthonormal_mFourier (d := Fin d)) (frequencyBox k) f
  simpa [torusSharpBlockCLM] using h

/-- Sharp-block synthesis on the torus, for finitely many `L²` pieces with
one-level frequency overlap. -/
theorem torus_mixed_finite_synthesis {d : ℕ}
    (u : (Fin d → ℕ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (t : Finset (Fin d → ℕ)) (s : ℝ) (hs : 0 ≤ s)
    (hvanish : ∀ k j, j ∈ t → (∃ i, j i + 1 < k i) → torusSharpBlockCLM k (u j) = 0) :
    ENNReal.lqNorm 2 (fun k => Rd.mixedWeight s k *
      ‖torusSharpBlockCLM k (∑ j ∈ t, u j)‖ₑ) ≤
      (2 * ENNReal.almostDiagonalConst s 1) ^ d *
        ENNReal.lqNorm 2 (fun j => Rd.mixedWeight s j *
          ((↑t : Set (Fin d → ℕ)).indicator (fun j => ‖u j‖ₑ) j)) := by
  apply trig_mixed_finite_synthesis torusSharpBlockCLM u t s hs _ hvanish
  intro k j hj
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
  exact_mod_cast torusSharpBlockCLM_norm_le k (u j)

/-- A sharp torus block vanishes when all its Fourier coefficients vanish. -/
theorem torusSharpBlockCLM_eq_zero_of_coefficients {d : ℕ} (k : Fin d → ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (h : ∀ n ∈ frequencyBox k, UnitAddTorus.mFourierCoeff f n = 0) :
    torusSharpBlockCLM k f = 0 := by
  have hsum : (∑ n ∈ frequencyBox k,
      inner ℂ (UnitAddTorus.mFourierLp 2 n) f • UnitAddTorus.mFourierLp 2 n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hinner : inner ℂ (UnitAddTorus.mFourierLp 2 n) f = 0 := by
      have hrepr := UnitAddTorus.mFourierBasis_repr f n
      rw [HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis] at hrepr
      exact hrepr.trans (h n hn)
    simp [hinner]
  simpa [torusSharpBlockCLM] using hsum

/-- A sharp output block vanishes above a rectangular Fourier support bound. -/
theorem torusSharpBlockCLM_eq_zero_of_rect_support {d : ℕ}
    (k j : Fin d → ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (hf : ∀ n : Fin d → ℤ, (∃ i, 2 ^ (j i) < (n i).natAbs) →
      UnitAddTorus.mFourierCoeff f n = 0)
    (hgap : ∃ i, j i + 1 < k i) : torusSharpBlockCLM k f = 0 := by
  apply torusSharpBlockCLM_eq_zero_of_coefficients
  intro n hn
  apply hf n
  obtain ⟨i, hi⟩ := hgap
  refine ⟨i, ?_⟩
  have hki : 0 < k i := by omega
  obtain ⟨m, hm⟩ : ∃ m, k i = m + 1 := ⟨k i - 1, by omega⟩
  have hjm : j i + 1 ≤ m := by omega
  have hlow := ((mem_frequencyBox k n).1 hn i).1
  rw [hm] at hlow
  have hlow' : (2 : ℕ) ^ m ≤ (n i).natAbs := by simpa [pow_succ] using hlow
  have hp : (2 : ℕ) ^ (j i + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hjm
  have hpos : 0 < (2 : ℕ) ^ (j i) := pow_pos (by omega) _
  have hstep : (2 : ℕ) ^ (j i) < 2 ^ (j i + 1) := by rw [pow_succ]; omega
  exact lt_of_lt_of_le hstep (hp.trans hlow')

/-- Finite `L²` synthesis for arbitrary torus pieces with the manuscript's
rectangular frequency bounds. This establishes the Hilbert-space synthesis
step directly from Fourier support, without a postulated block-overlap bound. -/
theorem torus_rectangular_finite_synthesis {d : ℕ}
    (u : (Fin d → ℕ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (t : Finset (Fin d → ℕ)) (s : ℝ) (hs : 0 ≤ s)
    (hsupport : ∀ j ∈ t, ∀ n : Fin d → ℤ,
      (∃ i, 2 ^ (j i) < (n i).natAbs) → UnitAddTorus.mFourierCoeff (u j) n = 0) :
    ENNReal.lqNorm 2 (fun k => Rd.mixedWeight s k *
      ‖torusSharpBlockCLM k (∑ j ∈ t, u j)‖ₑ) ≤
      (2 * ENNReal.almostDiagonalConst s 1) ^ d *
        ENNReal.lqNorm 2 (fun j => Rd.mixedWeight s j *
          ((↑t : Set (Fin d → ℕ)).indicator (fun j => ‖u j‖ₑ) j)) := by
  apply torus_mixed_finite_synthesis u t s hs
  intro k j hj hgap
  exact torusSharpBlockCLM_eq_zero_of_rect_support k j (u j) (hsupport j hj) hgap

/-- The synthesis constant is finite in the range needed for Haar correction. -/
theorem trig_synthesis_const_ne_top (d : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    (2 * ENNReal.almostDiagonalConst s 1) ^ d ≠ ∞ := by
  exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.almostDiagonalConst_ne_top hs hs1))

/-- For `p = 2`, Tonelli exchanges the square-function norm and the
`ℓ²` norm of the component `L²` norms, for arbitrary measurable families. -/
theorem trig_l2_square_function_fubini {α ι : Type*} [MeasurableSpace α]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (μ : Measure α) (g : ι → α → ℂ) (w : ι → ℝ≥0∞)
    (hg : ∀ i, AEStronglyMeasurable (g i) μ) :
    (∫⁻ x, ∑' i, (w i * ‖g i x‖ₑ) ^ 2 ∂μ) ^ (1 / 2 : ℝ) =
      ENNReal.lqNorm 2 (fun i => w i * eLpNorm (g i) 2 μ) := by
  rw [ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  rw [lintegral_tsum (fun i => ((hg i).eNorm.const_mul _).pow_const 2)]
  apply tsum_congr
  intro i
  simp only [mul_pow]
  rw [lintegral_const_mul'' _ ((hg i).eNorm.pow_const 2)]
  have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (hg i)
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at hnorm
  rw [← hnorm, ENNReal.rpow_two, mul_pow]

/-- Infinite `L²` synthesis by finite approximants. This requires only that the
specified finite partial sums converge, and imposes rectangular frequency
support on each input piece. -/
theorem torus_rectangular_synthesis_limit {d : ℕ}
    (u : (Fin d → ℕ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (t : ℕ → Finset (Fin d → ℕ)) (F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (s : ℝ) (hs : 0 ≤ s)
    (hlim : Tendsto (fun m => ∑ j ∈ t m, u j) atTop (𝓝 F))
    (hsupport : ∀ j, ∀ n : Fin d → ℤ,
      (∃ i, 2 ^ (j i) < (n i).natAbs) → UnitAddTorus.mFourierCoeff (u j) n = 0) :
    ENNReal.lqNorm 2 (fun k => Rd.mixedWeight s k * ‖torusSharpBlockCLM k F‖ₑ) ≤
      (2 * ENNReal.almostDiagonalConst s 1) ^ d *
        ENNReal.lqNorm 2 (fun j => Rd.mixedWeight s j * ‖u j‖ₑ) := by
  refine ENNReal.lqNorm_le_of_tendsto
    (a := fun m k => Rd.mixedWeight s k * ‖torusSharpBlockCLM k (∑ j ∈ t m, u j)‖ₑ)
    (d := fun _ => (2 * ENNReal.almostDiagonalConst s 1) ^ d *
      ENNReal.lqNorm 2 (fun j => Rd.mixedWeight s j * ‖u j‖ₑ)) ?_ tendsto_const_nhds ?_
  · intro k
    exact ((ENNReal.continuous_const_mul (Rd.mixedWeight_ne_top s k)).tendsto _).comp
      ((continuous_eNorm.tendsto _).comp ((torusSharpBlockCLM k).continuous.tendsto _ |>.comp hlim))
  · apply Filter.Eventually.of_forall
    intro m
    calc
      _ ≤ (2 * ENNReal.almostDiagonalConst s 1) ^ d *
          ENNReal.lqNorm 2 (fun j => Rd.mixedWeight s j *
            ((↑(t m) : Set (Fin d → ℕ)).indicator (fun j => ‖u j‖ₑ) j)) :=
        torus_rectangular_finite_synthesis u (t m) s hs (fun j _ => hsupport j)
      _ ≤ _ := by
        gcongr
        apply ENNReal.lqNorm_mono
        intro j
        by_cases hj : j ∈ t m
        · simp [Set.indicator_of_mem hj]
        · simp [Set.indicator_of_notMem hj]

/-- The project square-function norm at p=2 is the ℓ² norm of its
weighted L² components, using the normalized torus measure. -/
theorem trigSquareNorm_two_eq_lq {d : ℕ} (r : ℝ)
    (u : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℂ)
    (hu : ∀ j, AEStronglyMeasurable (u j) (volume : Measure (UnitAddTorus (Fin d)))) :
    trigSquareNorm 2 r u = ENNReal.lqNorm 2 (fun j =>
      ENNReal.ofReal ((2 : ℝ) ^ (r * (∑ i, j i : ℕ))) * eLpNorm (u j) 2 volume) := by
  have h := trig_l2_square_function_fubini volume u
    (fun j => ENNReal.ofReal ((2 : ℝ) ^ (r * (∑ i, j i : ℕ)))) hu
  unfold trigSquareNorm
  rw [trig_unit_torus_volume_eq_product_haar]
  convert h using 1
  congr 2
  funext x
  norm_num only [show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.rpow_one]
  apply tsum_congr
  intro j
  have hp : 0 ≤ (2 : ℝ) ^ (r * (∑ i, j i : ℕ)) := Real.rpow_nonneg (by norm_num) _
  rw [ENNReal.ofReal_pow (mul_nonneg hp (norm_nonneg _)), ENNReal.ofReal_mul hp]
  simp [ofReal_norm]
  norm_num

/-- The upstream mixed dyadic weight agrees exactly with the weight in the
manuscript's sharp Fourier-block norm. -/
theorem trig_mixedWeight_eq_ofReal {d : ℕ} (r : ℝ) (j : Fin d → ℕ) :
    Rd.mixedWeight r j = ENNReal.ofReal ((2 : ℝ) ^ (r * (∑ i, j i : ℕ))) := by
  unfold Rd.mixedWeight
  simp only [ENNReal.dyadicWeight_eq_pow, Finset.prod_pow_eq_pow_sum]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2

/-- The L² sharp-block operator has the same almost-everywhere representative
as the finite Fourier block used in the project Sobolev norm. -/
theorem torusSharpBlockCLM_ae_eq_fourierBlock {d : ℕ} (k : Fin d → ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    torusSharpBlockCLM k f =ᵐ[volume] fourierBlock k f := by
  have hinner (n : Fin d → ℤ) : inner ℂ (UnitAddTorus.mFourierLp 2 n) f =
      UnitAddTorus.mFourierCoeff f n := by
    have h := UnitAddTorus.mFourierBasis_repr f n
    rw [HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis] at h
    exact h
  have hsum : torusSharpBlockCLM k f = ∑ n ∈ frequencyBox k,
      UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourierLp 2 n := by
    simp [torusSharpBlockCLM, hinner]
  rw [hsum]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have heq : (∑ n ∈ frequencyBox k,
      ⇑(UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourierLp 2 n)) =ᵐ[volume]
      (∑ n ∈ frequencyBox k, fun x => UnitAddTorus.mFourierCoeff f n * UnitAddTorus.mFourier n x) := by
    apply eventuallyEq_sum
    intro n hn
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 n] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx]
  filter_upwards [heq] with x hx
  simpa only [Finset.sum_apply, fourierBlock] using hx

/-- The project mixed Sobolev norm at p=2 is exactly the weighted `ℓ²`
norm of the actual sharp Fourier blocks on the torus. -/
theorem mixedSobolevNorm_two_eq_sharpBlocks {d : ℕ} (r : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    mixedSobolevNorm 2 r f = ENNReal.lqNorm 2 (fun k =>
      Rd.mixedWeight r k * ‖torusSharpBlockCLM k f‖ₑ) := by
  have hc (k : Fin d → ℕ) : Continuous (fourierBlock k f) := by
    unfold fourierBlock
    fun_prop
  rw [← trigSquareNorm_fourierBlock 2 r f,
    trigSquareNorm_two_eq_lq r (fun k => fourierBlock k f) (fun k => (hc k).aestronglyMeasurable)]
  congr 1
  funext k
  rw [trig_mixedWeight_eq_ofReal, Lp.eNorm_def,
    eLpNorm_congr_ae (torusSharpBlockCLM_ae_eq_fourierBlock k f)]

/-- The p=2 mixed Sobolev synthesis theorem for a convergent expansion into
rectangularly band-limited pieces. The constant is finite for `0 < s < 1`. -/
theorem mixedSobolevNorm_two_rectangular_synthesis {d : ℕ}
    (u : (Fin d → ℕ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (t : ℕ → Finset (Fin d → ℕ)) (F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (s : ℝ) (hs : 0 ≤ s)
    (hlim : Tendsto (fun m => ∑ j ∈ t m, u j) atTop (𝓝 F))
    (hsupport : ∀ j, ∀ n : Fin d → ℤ,
      (∃ i, 2 ^ (j i) < (n i).natAbs) → UnitAddTorus.mFourierCoeff (u j) n = 0) :
    mixedSobolevNorm 2 s F ≤ (2 * ENNReal.almostDiagonalConst s 1) ^ d *
      ENNReal.lqNorm 2 (fun j => Rd.mixedWeight s j * ‖u j‖ₑ) := by
  rw [mixedSobolevNorm_two_eq_sharpBlocks]
  exact torus_rectangular_synthesis_limit u t F s hs hlim hsupport

end SparseGridCertificate
