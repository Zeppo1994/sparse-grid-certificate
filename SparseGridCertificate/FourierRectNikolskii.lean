import SparseGridCertificate.FourierEmbedding
import SparseGridCertificate.FourierLpConvergence
import FunctionSpaces.Torus.Nikolskii

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar BoundedContinuousFunction Classical

namespace SparseGridCertificate

/-- Integer frequencies inside independent strict coordinate bounds. -/
noncomputable def rectangularFrequencyBox {d : ℕ} (b : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun i => Finset.Ioo (-(b i : ℤ)) (b i : ℤ))

theorem mem_rectangularFrequencyBox {d : ℕ} (b : Fin d → ℕ) (n : Fin d → ℤ) :
    n ∈ rectangularFrequencyBox b ↔ ∀ i, (n i).natAbs < b i := by
  simp only [rectangularFrequencyBox, Fintype.mem_piFinset, Finset.mem_Ioo]
  constructor
  · intro hn i
    have h := hn i
    have hh : |n i| < (b i : ℤ) := (abs_lt).2 ⟨by omega, h.2⟩
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  · intro hn i
    have hh : (|(n i)| : ℤ) < b i := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hn i
    have h := abs_lt.mp hh
    omega

theorem card_rectangularFrequencyBox_le {d : ℕ} (b : Fin d → ℕ) :
    (rectangularFrequencyBox b).card ≤ ∏ i, 2 * b i := by
  rw [rectangularFrequencyBox, Fintype.card_piFinset]
  apply Finset.prod_le_prod
  intro i _
  rw [Int.card_Ioo]
  omega

/-- Bounded continuous trigonometric polynomials in a rectangular box. -/
noncomputable def rectangularTrigPoly {d : ℕ} (b : Fin d → ℕ) :
    Submodule ℂ (UnitAddTorus (Fin d) →ᵇ ℂ) :=
  Submodule.span ℂ (Torus.trigMonomial '' (rectangularFrequencyBox b : Set (Fin d → ℤ)))

theorem rectangularTrigPoly_mul_le {d : ℕ} (b c : Fin d → ℕ) :
    rectangularTrigPoly b * rectangularTrigPoly c ≤ rectangularTrigPoly (b + c) := by
  rw [rectangularTrigPoly, rectangularTrigPoly, Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
  refine ⟨n + m, ?_, Torus.trigMonomial_add n m⟩
  have hn' := (mem_rectangularFrequencyBox b n).mp (by simpa using hn)
  have hm' := (mem_rectangularFrequencyBox c m).mp (by simpa using hm)
  apply (mem_rectangularFrequencyBox _ _).mpr
  intro i
  have h := Int.natAbs_add_le (n i) (m i)
  have ha := hn' i
  have hb := hm' i
  change (n i + m i).natAbs < b i + c i
  omega

theorem rectangularTrigPoly_pow {d : ℕ} {b : Fin d → ℕ}
    {T : UnitAddTorus (Fin d) →ᵇ ℂ} (hT : T ∈ rectangularTrigPoly b) (m : ℕ) :
    T ^ (m + 1) ∈ rectangularTrigPoly (fun i => (m + 1) * b i) := by
  induction m with
  | zero => simpa using hT
  | succ m ih =>
    rw [pow_succ]
    have h := rectangularTrigPoly_mul_le (fun i => (m + 1) * b i) b (Submodule.mul_mem_mul ih hT)
    convert h using 1
    congr 1
    funext i
    simp only [Pi.add_apply]
    ring

/-- Rectangular trigonometric polynomials admit a finite Fourier expansion. -/
theorem rectangularTrigPoly_exists_sum {d : ℕ} {b : Fin d → ℕ}
    {T : UnitAddTorus (Fin d) →ᵇ ℂ} (hT : T ∈ rectangularTrigPoly b) :
    ∃ F : Finset (Fin d → ℤ), F ⊆ rectangularFrequencyBox b ∧ ∃ c : (Fin d → ℤ) → ℂ,
      T = ∑ n ∈ F, c n • Torus.trigMonomial n := by
  obtain ⟨F, hF, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).1 hT
  refine ⟨F, by exact_mod_cast hF, fun n => if hn : n ∈ F then c ⟨n, hn⟩ else 0, ?_⟩
  rw [← hc, ← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp

/-- Parseval and Cauchy–Schwarz bound a rectangular polynomial by the
square root of the number of frequencies. -/
theorem rectangularTrigPoly_norm_sq_le {d : ℕ} {b : Fin d → ℕ}
    {T : UnitAddTorus (Fin d) →ᵇ ℂ} (hT : T ∈ rectangularTrigPoly b) :
    ‖T‖ ^ 2 ≤ ((∏ i, 2 * b i : ℕ) : ℝ) *
      ‖BoundedContinuousFunction.toLp (E := ℂ) 2 volume ℂ T‖ ^ 2 := by
  obtain ⟨F, hF, c, rfl⟩ := rectangularTrigPoly_exists_sum hT
  rw [Torus.periodic_norm_toLp_sum_sq]
  have hcard : (F.card : ℝ) ≤ ((∏ i, 2 * b i : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hF).trans (card_rectangularFrequencyBox_le b)
  have hsup : ‖∑ n ∈ F, c n • Torus.trigMonomial n‖ ≤ ∑ n ∈ F, ‖c n‖ := by
    refine (BoundedContinuousFunction.norm_le (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun x => ?_
    calc
      ‖(∑ n ∈ F, c n • Torus.trigMonomial n) x‖ = ‖∑ n ∈ F, c n * Torus.trigMonomial n x‖ := by simp
      _ ≤ ∑ n ∈ F, ‖c n * Torus.trigMonomial n x‖ := norm_sum_le _ _
      _ = ∑ n ∈ F, ‖c n‖ := Finset.sum_congr rfl fun n _ => by rw [norm_mul, Torus.norm_trigMonomial_apply, mul_one]
  calc
    ‖∑ n ∈ F, c n • Torus.trigMonomial n‖ ^ 2 ≤ (∑ n ∈ F, ‖c n‖) ^ 2 := by gcongr
    _ ≤ F.card * ∑ n ∈ F, ‖c n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by gcongr

theorem rectangularTrigPoly_norm_rpow_le {d : ℕ} {b : Fin d → ℕ} {T : UnitAddTorus (Fin d) →ᵇ ℂ}
    (hT : T ∈ rectangularTrigPoly b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ‖T‖ ^ p.toReal ≤ (∏ i, 2 * (⌈p.toReal / 2⌉₊ * b i) : ℕ) *
      (eLpNorm T p volume).toReal ^ p.toReal := by
  set P := p.toReal
  have hP1 : 1 ≤ P := ENNReal.one_le_toReal_of_one_le hp hp'
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  set m := ⌈P / 2⌉₊
  have hm0 : m ≠ 0 := by
    have : 0 < P / 2 := by positivity
    exact (Nat.ceil_pos.2 this).ne'
  have hmP : P ≤ 2 * m := by
    have := Nat.le_ceil (P / 2); linarith
  set K : ℝ := ((∏ i, 2 * (m * b i) : ℕ) : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  set N := (eLpNorm T p volume).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  set X := (eLpNorm T (2 * m) volume).toReal
  -- `T^m` is a trigonometric polynomial of degree `< m n`
  have hS : T ^ m ∈ rectangularTrigPoly (fun i => m * b i) := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [hm']
    exact rectangularTrigPoly_pow hT m'
  -- interpolation between `L_p` and `L_∞` at the exponent `2m`
  have h2m : p ≤ (2 * m : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hp']
    calc ENNReal.ofReal P ≤ ENNReal.ofReal (2 * m) := ENNReal.ofReal_le_ofReal hmP
      _ = (2 * m : ℝ≥0∞) := by rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have h2mtop : (2 * m : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top m)
  have h2mR : ((2 * m : ℝ≥0∞)).toReal = 2 * m := by simp
  have hint := toReal_eLpNorm_le_rpow_mul (μ := volume) T.continuous.aestronglyMeasurable
    (norm_nonneg T) (Filter.Eventually.of_forall T.norm_coe_le_norm)
    (zero_lt_one.trans_le hp).ne' h2m h2mtop
  rw [h2mR] at hint
  have hX : X ^ (2 * m : ℝ) ≤ ‖T‖ ^ (2 * m - P) * N ^ P := by
    have hθ : 0 ≤ 1 - P / (2 * m) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hmP
    calc X ^ (2 * m : ℝ) ≤ (‖T‖ ^ (1 - P / (2 * m)) * N ^ (P / (2 * m))) ^ (2 * m : ℝ) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hint (by positivity)
      _ = ‖T‖ ^ (2 * m - P) * N ^ P := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
            ← Real.rpow_mul hN]
          congr 2 <;> field_simp
  -- the chain of inequalities
  have hchain : ‖T‖ ^ (2 * m : ℝ) ≤ K * (‖T‖ ^ (2 * m - P) * N ^ P) := by
    have h1 : ‖T‖ ^ (2 * m : ℝ) ≤ ‖T ^ m‖ ^ 2 := by
      rw [show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, mul_comm,
        pow_mul]
      exact pow_le_pow_left₀ (by positivity) (Torus.norm_pow_le_norm_pow T hm0) 2
    have h2 := rectangularTrigPoly_norm_sq_le hS
    rw [Torus.norm_toLp_two_pow T hm0] at h2
    have h3 : (X ^ m) ^ 2 = X ^ (2 * m : ℝ) := by
      rw [← pow_mul, show (2 * m : ℝ) = ((m * 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    calc ‖T‖ ^ (2 * m : ℝ) ≤ ‖T ^ m‖ ^ 2 := h1
      _ ≤ K * (X ^ m) ^ 2 := h2
      _ = K * X ^ (2 * m : ℝ) := by rw [h3]
      _ ≤ K * (‖T‖ ^ (2 * m - P) * N ^ P) := by gcongr
  -- cancel `‖T‖^(2m - P)`
  rcases (norm_nonneg T).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hP0.ne']; positivity
  have hsplit : ‖T‖ ^ (2 * m : ℝ) = ‖T‖ ^ (2 * m - P) * ‖T‖ ^ P := by
    rw [← Real.rpow_add hpos, sub_add_cancel]
  rw [hsplit, mul_left_comm] at hchain
  exact le_of_mul_le_mul_left hchain (Real.rpow_pos_of_pos hpos _)


/-- Rectangular Nikolskii inequality, retaining the product of the
individual side lengths. -/
theorem rectangularTrigPoly_norm_le {d : ℕ} {b : Fin d → ℕ}
    {T : UnitAddTorus (Fin d) →ᵇ ℂ} (hT : T ∈ rectangularTrigPoly b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) :
    ‖T‖ ≤ ((∏ i, 2 * (⌈p.toReal / 2⌉₊ * b i) : ℕ) : ℝ) ^ p.toReal⁻¹ *
      (eLpNorm T p volume).toReal := by
  have hp0 : 0 < p.toReal := zero_lt_one.trans_le (ENNReal.one_le_toReal_of_one_le hp hpt)
  have h := rectangularTrigPoly_norm_rpow_le hT hp hpt
  calc
    ‖T‖ = (‖T‖ ^ p.toReal) ^ p.toReal⁻¹ := (Real.rpow_rpow_inv (norm_nonneg T) hp0.ne').symm
    _ ≤ (((∏ i, 2 * (⌈p.toReal / 2⌉₊ * b i) : ℕ) : ℝ) *
        (eLpNorm T p volume).toReal ^ p.toReal) ^ p.toReal⁻¹ :=
      Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv ENNReal.toReal_nonneg hp0.ne']

/-- Every sharp Fourier block belongs to the natural rectangular
trigonometric-polynomial space. -/
theorem fourierBlock_mem_rectangularTrigPoly {d : ℕ} (k : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    BoundedContinuousFunction.mkOfCompact
      ⟨fourierBlock k f, continuous_fourierBlock k f⟩ ∈
        rectangularTrigPoly (fun i => 2 ^ k i) := by
  have he : BoundedContinuousFunction.mkOfCompact ⟨fourierBlock k f, continuous_fourierBlock k f⟩ =
      ∑ n ∈ frequencyBox k, mFourierCoeff f n • Torus.trigMonomial n := by
    ext x
    simp [fourierBlock, Torus.trigMonomial_apply]
  rw [he]
  apply Submodule.sum_mem
  intro n hn
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨n, ?_, rfl⟩
  apply (mem_rectangularFrequencyBox _ _).mpr
  intro i
  exact ((mem_frequencyBox k n).mp hn i).2

/-- Uniform rectangular Nikolskii bound at dyadic bandwidths. -/
theorem exists_rectangularTrigPoly_enorm_le {d : ℕ} (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (k : Fin d → ℕ)
      (T : UnitAddTorus (Fin d) →ᵇ ℂ), T ∈ rectangularTrigPoly (fun i => 2 ^ k i) →
      ‖T‖ₑ ≤ C * (2 : ℝ≥0∞) ^ ((∑ i, k i : ℕ) / p) *
        eLpNorm T (ENNReal.ofReal p) volume := by
  let P := ENNReal.ofReal p
  let m := ⌈p / 2⌉₊
  let C₀ : ℝ := ((2 * m : ℕ) : ℝ) ^ ((d : ℝ) / p)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨ENNReal.ofReal C₀, ENNReal.ofReal_ne_top, ?_⟩
  intro k T hT
  have hpP : 1 ≤ P := by dsimp [P]; simpa using hp.le
  have hpt : P ≠ ∞ := ENNReal.ofReal_ne_top
  have hn := rectangularTrigPoly_norm_le hT hpP hpt
  have heP : P.toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  have hc : ((∏ i : Fin d, 2 * (m * 2 ^ k i) : ℕ) : ℝ) =
      ((2 * m : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (∑ i, k i) := by
    simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [← mul_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : ((∏ i : Fin d, 2 * (m * 2 ^ k i) : ℕ) : ℝ) ^ p⁻¹ =
      C₀ * (2 : ℝ) ^ ((∑ i, k i : ℕ) / p) := by
    rw [hc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2
  rw [heP, hpow] at hn
  have hfinite : eLpNorm T P volume ≠ ∞ :=
    (T.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  rw [← ofReal_norm]
  have h := ENNReal.ofReal_le_ofReal hn
  rw [ENNReal.ofReal_mul (mul_nonneg hC₀ (by positivity)), ENNReal.ofReal_mul hC₀,
    ENNReal.ofReal_toReal hfinite] at h
  have htwo : ENNReal.ofReal ((2 : ℝ) ^ ((∑ i, k i : ℕ) / p)) =
      (2 : ℝ≥0∞) ^ ((∑ i, k i : ℕ) / p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity), ENNReal.ofReal_ofNat]
  rwa [htwo] at h

/-- Sharp pointwise Nikolskii bound for tensor Fourier blocks with the
optimal exponent `2^(|k|₁/p)`. -/
theorem exists_fourierBlock_pointwise_nikolskii {d : ℕ} (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (k : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) x,
      ‖fourierBlock k f x‖ₑ ≤ C * (2 : ℝ≥0∞) ^ ((∑ i, k i : ℕ) / p) *
        eLpNorm (fourierBlock k f) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hbound⟩ := exists_rectangularTrigPoly_enorm_le (d := d) p hp
  refine ⟨C, hC, fun k f x => ?_⟩
  let T : UnitAddTorus (Fin d) →ᵇ ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨fourierBlock k f, continuous_fourierBlock k f⟩
  exact (eNorm_le_iff_norm_le.mpr (T.norm_coe_le_norm x)).trans
    (hbound k T (fourierBlock_mem_rectangularTrigPoly k f))


end SparseGridCertificate
