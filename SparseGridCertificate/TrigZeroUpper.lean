import SparseGridCertificate.HaarAnalysisZeroFrequencyOverlap
import SparseGridCertificate.TrigSharpSynthesisBands
import FunctionSpaces.Torus.SquareFunction

open MeasureTheory FourierTransform UnitAddTorus
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev Circle := UnitAddTorus (Fin 1)

/-- The two smooth dyadic filters meeting one sharp band sum to one on it. -/
theorem sharpBand_smooth_multiplier_sum (k : ℕ) (n : ℤ) (hn : n ∈ frequencyBand k) :
    𝓕 (Rd.lpBlockKernel (V := Line) k) (Torus.latticeVec (fun _ => n)) +
      (if k = 0 then 0 else 𝓕 (Rd.lpBlockKernel (V := Line) (k - 1))
        (Torus.latticeVec (fun _ => n))) = 1 := by
  let ξ := Torus.latticeVec (fun _ : Fin 1 => n)
  have hnrm : ‖ξ‖ = (n.natAbs : ℝ) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [ξ, Torus.latticeVec, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
  have hhi : ‖ξ‖ ≤ (2 : ℝ) ^ k := by
    rw [hnrm]
    have h := (mem_frequencyBand k n).mp hn |>.2
    exact_mod_cast h.le
  have hone : 𝓕 (Rd.dilatedLpKernel (V := Line) k) ξ = 1 := by
    rw [Rd.fourier_dilatedLpKernel, Rd.cutoff_eq_one _ _ (by
      rw [Rd.norm_two_pow_inv_smul, div_le_one (by positivity)]; exact hhi)]
  have hsum := Rd.sum_range_fourier_lpBlockKernel (V := Line) k ξ
  rw [hone] at hsum
  have hzero (j : ℕ) (hj : j < k + 1) (hjk : j ≠ k) (hprev : k = 0 ∨ j ≠ k - 1) :
      𝓕 (Rd.lpBlockKernel (V := Line) j) ξ = 0 := by
    by_contra h
    have ho := smoothSharpFrequency_overlap j k n hn h
    omega
  cases k with
  | zero =>
    simpa using hsum
  | succ k =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum
    have hz : (∑ j ∈ Finset.range k, 𝓕 (Rd.lpBlockKernel (V := Line) j) ξ) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      exact hzero j (by omega) (by omega) (Or.inr (by omega))
    simp only [hz, zero_add] at hsum
    simpa [ξ, add_comm] using hsum

/-- The j-th smooth block as its exact finite Fourier polynomial. -/
noncomputable def smoothBlockPolynomial {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (j : ℕ) (f : Lp ℂ p (volume : Measure Circle)) : Circle → ℂ :=
  torusFinitePolynomial (Torus.boxLt (Fin 1) (2 ^ (j + 1)))
    (fun n => 𝓕 (Rd.lpBlockKernel (V := Line) j) (Torus.latticeVec n) * mFourierCoeff f n)

theorem periodicLpBlock_ae_smoothBlockPolynomial {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j : ℕ) (f : Lp ℂ p (volume : Measure Circle)) :
    Torus.periodicLpBlock hp j f =ᵐ[volume] smoothBlockPolynomial j f := by
  let S := Torus.boxLt (Fin 1) (2 ^ (j + 1))
  let c (n : Fin 1 → ℤ) := 𝓕 (Rd.lpBlockKernel (V := Line) j) (Torus.latticeVec n) * mFourierCoeff f n
  have he : Torus.periodicLpBlock hp j f = ∑ n ∈ S, c n • mFourierLp p n := by
    rw [Torus.eq_sum_mFourierCoeff_of_mem_trigPolyLp (Torus.periodicLpBlock_mem_trigPolyLp hp j f)]
    apply Finset.sum_congr rfl
    intro n hn
    congr 1
    exact Torus.mFourierCoeff_periodicEconvLp hp _ f n
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum S (fun n => c n • mFourierLp p n),
    ae_all_iff.2 (fun n => Lp.coeFn_smul (c n) (mFourierLp p n)),
    ae_all_iff.2 (coeFn_mFourierLp p)] with x hs hsm hc
  change (∑ n ∈ S, c n • mFourierLp p n) x = torusFinitePolynomial S c x
  rw [hs]
  simp only [Finset.sum_apply, torusFinitePolynomial]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hsm n]
  simp only [Pi.smul_apply, smul_eq_mul, hc n]

/-- A sharp band fits in the finite support box of each adjacent smooth block. -/
theorem sharpBand_subset_smoothBox (k j : ℕ) (hkj : k ≤ j + 1) :
    frequencyBox (fun _ : Fin 1 => k) ⊆ Torus.boxLt (Fin 1) (2 ^ (j + 1)) := by
  intro n hn
  have hband : n 0 ∈ frequencyBand k := (mem_frequencyBand _ _).mpr ((mem_frequencyBox _ _).mp hn 0)
  have hlt : (n 0).natAbs < 2 ^ k := (mem_frequencyBand k (n 0)).mp hband |>.2
  apply Torus.mem_boxLt.mpr
  have hdeg : Torus.trigDeg n = (n 0).natAbs := by
    simp [Torus.trigDeg, Finset.univ_unique]
  rw [hdeg]
  exact hlt.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hkj)

theorem axisBandFrequencies_smoothBox (k j : ℕ) (hkj : k ≤ j + 1) :
    axisBandFrequencies (0 : Fin 1) k (Torus.boxLt (Fin 1) (2 ^ (j + 1))) =
      frequencyBox (fun _ : Fin 1 => k) := by
  ext n
  simp only [axisBandFrequencies, Finset.mem_filter]
  constructor
  · intro hn
    rw [mem_frequencyBox]
    intro i
    fin_cases i
    exact (mem_frequencyBand _ _).mp hn.2
  · intro hn
    exact ⟨sharpBand_subset_smoothBox k j hkj hn, (mem_frequencyBand _ _).mpr ((mem_frequencyBox _ _).mp hn 0)⟩

/-- A sharp block is the sum of the sharp selections of its adjacent smooth blocks. -/
theorem fourierBlock_eq_smoothBand_sum {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : ℕ) (f : Lp ℂ p (volume : Measure Circle)) :
    fourierBlock (fun _ : Fin 1 => k) f =
      torusFinitePolynomial (axisBandFrequencies (0 : Fin 1) k
        (Torus.boxLt (Fin 1) (2 ^ (k + 1))))
        (fun n => 𝓕 (Rd.lpBlockKernel (V := Line) k) (Torus.latticeVec n) * mFourierCoeff f n) +
      (if k = 0 then 0 else torusFinitePolynomial (axisBandFrequencies (0 : Fin 1) k
        (Torus.boxLt (Fin 1) (2 ^ ((k - 1) + 1))))
        (fun n => 𝓕 (Rd.lpBlockKernel (V := Line) (k - 1)) (Torus.latticeVec n) * mFourierCoeff f n)) := by
  rw [axisBandFrequencies_smoothBox k k (by omega)]
  by_cases hk : k = 0
  · subst k
    simp only [if_true, add_zero, fourierBlock, torusFinitePolynomial]
    funext x
    apply Finset.sum_congr rfl
    intro n hn
    have hb : n 0 ∈ frequencyBand 0 := (mem_frequencyBand _ _).mpr ((mem_frequencyBox _ _).mp hn 0)
    have hsum := sharpBand_smooth_multiplier_sum 0 (n 0) hb
    simp only [if_true, add_zero] at hsum
    have he : (fun _ : Fin 1 => n 0) = n := by funext i; fin_cases i; rfl
    rw [he] at hsum
    change mFourierCoeff f n * mFourier n x =
      (𝓕 (Rd.lpBlockKernel (V := Line) 0) (Torus.latticeVec n) * mFourierCoeff f n) * mFourier n x
    rw [hsum, one_mul]
  · rw [if_neg hk, axisBandFrequencies_smoothBox k (k - 1) (by omega)]
    funext x
    simp only [Pi.add_apply, fourierBlock, torusFinitePolynomial, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hb : n 0 ∈ frequencyBand k := (mem_frequencyBand _ _).mpr ((mem_frequencyBox _ _).mp hn 0)
    have hsum := sharpBand_smooth_multiplier_sum k (n 0) hb
    rw [if_neg hk] at hsum
    have he : (fun _ : Fin 1 => n 0) = n := by funext i; fin_cases i; rfl
    rw [he] at hsum
    change mFourierCoeff f n * mFourier n x =
      (𝓕 (Rd.lpBlockKernel (V := Line) k) (Torus.latticeVec n) * mFourierCoeff f n) * mFourier n x +
      (𝓕 (Rd.lpBlockKernel (V := Line) (k - 1)) (Torus.latticeVec n) * mFourierCoeff f n) * mFourier n x
    rw [← add_mul, ← add_mul, hsum, one_mul]

/-- The explicit finite smooth polynomials have the same square norm as
Mario Ullrich's Littlewood–Paley blocks. -/
theorem smoothBlockPolynomial_square_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp ℂ p (volume : Measure Circle)) :
    eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖smoothBlockPolynomial j f x‖ₑ)) p volume =
      Torus.periodicTriebelLizorkinNorm 0 2 f := by
  rw [Torus.periodicTriebelLizorkinNorm_zero_left]
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.2 (fun j => periodicLpBlock_ae_smoothBlockPolynomial hp j f),
    ae_all_iff.2 (fun j => Torus.periodicLpBlock_ae_eq_periodicBlockFun hp j f)] with x h₁ h₂
  congr 1
  funext j
  rw [← h₁ j, h₂ j]

/-- The square norm of a zero-headed right shift is unchanged. -/
theorem lqNorm_zero_head_pred (a : ℕ → ℝ≥0∞) :
    ENNReal.lqNorm 2 (fun k => if k = 0 then 0 else a (k - 1)) = ENNReal.lqNorm 2 a := by
  have he : (fun k => if k = 0 then 0 else a (k - 1)) = Function.extend Nat.succ a 0 := by
    funext k
    cases k with
    | zero => simp [Function.extend_apply']
    | succ k => simp [Function.Injective.extend_apply Nat.succ_injective]
  rw [he, ENNReal.lqNorm_extend_zero Nat.succ_injective]

/-- The sharp Fourier square function on the circle is bounded by the
Lp norm, uniformly over all inputs. -/
theorem sharpCircle_square_le_Lp (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : Lp ℂ (ENNReal.ofReal p) (volume : Measure Circle),
      eLpNorm (fun x => ENNReal.lqNorm 2
        (fun k => ‖fourierBlock (fun _ : Fin 1 => k) f x‖ₑ)) (ENNReal.ofReal p) volume ≤ C * ‖f‖ₑ := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  have hp1 : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).2 hp
  obtain ⟨m, hm, hpm⟩ := trig_exists_even_exponent (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  let D := 2 * axisIntervalVectorConstant p m
  let Q := Torus.periodicSquareFunctionConst (Fin 1) (ENNReal.ofReal p)
  have hD : D ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (axisIntervalVectorConstant_ne_top p m)
  have hQ : Q ≠ ∞ := Torus.periodicSquareFunctionConst_ne_top hp1 ENNReal.ofReal_ne_top
  refine ⟨2 * D * Q, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hD) hQ, ?_⟩
  intro f
  let S (j : ℕ) := Torus.boxLt (Fin 1) (2 ^ (j + 1))
  let c (j : ℕ) (n : Fin 1 → ℤ) :=
    𝓕 (Rd.lpBlockKernel (V := Line) j) (Torus.latticeVec n) * mFourierCoeff f n
  let F (j : ℕ) := torusFinitePolynomial (S j) (c j)
  let U (j : ℕ) := torusFinitePolynomial (axisBandFrequencies (0 : Fin 1) j (S j)) (c j)
  let V (j : ℕ) := torusFinitePolynomial (axisBandFrequencies (0 : Fin 1) (j + 1) (S j)) (c j)
  let W (k : ℕ) : Circle → ℂ := if k = 0 then 0 else V (k - 1)
  let H (k : ℕ) := fourierBlock (fun _ : Fin 1 => k) f
  let Sq (g : ℕ → Circle → ℂ) (x : Circle) := ENNReal.lqNorm 2 (fun j => ‖g j x‖ₑ)
  have hU := torusAxisBand_vector_le (d := 0) p hp m hm hpm (0 : Fin 1) (fun j => j) S c
  have hV := torusAxisBand_vector_le (d := 0) p hp m hm hpm (0 : Fin 1) (fun j => j + 1) S c
  have hsum (k : ℕ) : H k = U k + W k := by
    by_cases hk : k = 0
    · simpa [H, U, W, V, S, c, hk] using fourierBlock_eq_smoothBand_sum k f
    · have hpred : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)
      simpa [H, U, W, V, S, c, hk, hpred] using fourierBlock_eq_smoothBand_sum k f
  have hH : Measurable (Sq H) := measurable_lqNorm_comp
    (fun k => (continuous_fourierBlock _ _).measurable.eNorm) 2
  have hpoint (x : Circle) : Sq H x ≤ Sq U x + Sq W x := by
    refine (ENNReal.lqNorm_mono fun k => ?_).trans (ENNReal.lqNorm_add_le (by norm_num) _ _)
    change ‖H k x‖ₑ ≤ ‖U k x‖ₑ + ‖W k x‖ₑ
    rw [hsum]
    exact eNorm_add_le _ _
  have hW : Sq W = Sq V := by
    funext x
    change ENNReal.lqNorm 2 (fun k => ‖(if k = 0 then 0 else V (k - 1)) x‖ₑ) = _
    have he : (fun k => ‖(if k = 0 then 0 else V (k - 1)) x‖ₑ) =
        (fun k => if k = 0 then 0 else ‖V (k - 1) x‖ₑ) := by
      funext k
      by_cases hk : k = 0 <;> simp [hk]
    rw [he]
    exact lqNorm_zero_head_pred (fun k => ‖V k x‖ₑ)
  have hF : eLpNorm (Sq F) (ENNReal.ofReal p) volume ≤ Q * ‖f‖ₑ := by
    change eLpNorm (fun x => ENNReal.lqNorm 2 (fun j => ‖smoothBlockPolynomial j f x‖ₑ)) _ _ ≤ _
    rw [smoothBlockPolynomial_square_eq ENNReal.ofReal_ne_top]
    exact Torus.periodicTriebelLizorkinNorm_zero_two_le hp1 ENNReal.ofReal_ne_top f
  calc
    _ ≤ eLpNorm (Sq U + Sq W) (ENNReal.ofReal p) volume :=
      eLpNorm_mono_eNorm hH.aestronglyMeasurable (fun x => by simpa only [eNorm_eq_self, Pi.add_apply] using hpoint x)
    _ ≤ eLpNorm (Sq U) (ENNReal.ofReal p) volume + eLpNorm (Sq W) (ENNReal.ofReal p) volume :=
      eLpNorm_add_le Fact.out
    _ = eLpNorm (Sq U) (ENNReal.ofReal p) volume + eLpNorm (Sq V) (ENNReal.ofReal p) volume := by rw [hW]
    _ ≤ D * eLpNorm (Sq F) (ENNReal.ofReal p) volume + D * eLpNorm (Sq F) (ENNReal.ofReal p) volume :=
      add_le_add hU hV
    _ ≤ D * (Q * ‖f‖ₑ) + D * (Q * ‖f‖ₑ) := add_le_add (mul_le_mul_right hF D) (mul_le_mul_right hF D)
    _ = _ := by ring

/-- The sharp Fourier square upper bound in the extended-real exponent
interface used by the tensor transfer. -/
theorem exists_sharpFourierSquare_upper {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : Lp ℂ p (volume : Measure Circle)),
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun j =>
        ‖fourierBlockLp p (fun _ : Fin 1 => j) f x‖ₑ)) p volume ≤ C * ‖f‖ₑ := by
  have hpR : 1 < p.toReal := ENNReal.one_lt_toReal hp1 hp
  obtain ⟨C, hC, h⟩ := sharpCircle_square_le_Lp p.toReal hpR
  rw [ENNReal.ofReal_toReal hp] at h
  refine ⟨C, hC, ?_⟩
  intro f
  have he : (fun x => ENNReal.lqNorm 2 (fun j => ‖fourierBlockLp p (fun _ : Fin 1 => j) f x‖ₑ)) =ᵐ[volume]
      (fun x => ENNReal.lqNorm 2 (fun j => ‖fourierBlock (fun _ : Fin 1 => j) f x‖ₑ)) := by
    filter_upwards [ae_all_iff.2 (fun j => fourierBlockLp_ae p (fun _ : Fin 1 => j) f)] with x hx
    simp only [hx]
  rw [eLpNorm_congr_ae he]
  exact h f

end SparseGridCertificate
