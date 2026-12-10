import SparseGridCertificate.FourierShells

open MeasureTheory
open scoped BigOperators ENNReal TorusHaar

namespace SparseGridCertificate

/-- The asymmetric frequency set for a level `j` trigonometric interpolant. -/
def trigModes (j : ℕ) : Finset ℤ :=
  if j = 0 then {0} else Finset.Ico (-(2 ^ (j - 1) : ℤ)) (2 ^ (j - 1) : ℤ)

/-- The level `j` equispaced node on the unit circle. -/
noncomputable def trigNode (j : ℕ) (k : Fin (2 ^ j)) : UnitAddCircle :=
  (((k : ℕ) : ℝ) / (2 ^ j : ℝ) : ℝ)

/-- Every sample node is also a node at the next dyadic level. -/
theorem trigNode_next (j : ℕ) (k : Fin (2 ^ j)) :
    ∃ k' : Fin (2 ^ (j + 1)), trigNode (j + 1) k' = trigNode j k := by
  refine ⟨⟨2 * k.val, ?_⟩, ?_⟩
  · rw [pow_succ]
    have hk := k.isLt
    omega
  · unfold trigNode
    congr 1
    simp only [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    have hp : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp

/-- All sample nodes at a fixed level. -/
noncomputable def trigNodes (j : ℕ) : Set UnitAddCircle := Set.range (trigNode j)

/-- The dyadic node sets are nested. -/
theorem trigNodes_mono : Monotone trigNodes := by
  apply monotone_nat_of_le_succ
  intro j x hx
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨k', hk'⟩ := trigNode_next j k
  exact ⟨k', hk'⟩

/-- The discrete Fourier coefficient of the samples at the level `j` nodes. -/
noncomputable def trigSampleCoeff (j : ℕ) (f : UnitAddCircle → ℂ) (n : ℤ) : ℂ :=
  (2 ^ j : ℂ)⁻¹ * ∑ k : Fin (2 ^ j), f (trigNode j k) *
    starRingEnd ℂ (AddCircle.fourier n (trigNode j k))

/-- Dirichlet interpolation, including the single-node level zero. -/
noncomputable def trigInterpolant (j : ℕ) (f : UnitAddCircle → ℂ) (x : UnitAddCircle) : ℂ :=
  ∑ n ∈ trigModes j, trigSampleCoeff j f n * AddCircle.fourier n x

/-- A hierarchical trigonometric interpolation difference. -/
noncomputable def trigDifference (j : ℕ) (f : UnitAddCircle → ℂ) : UnitAddCircle → ℂ :=
  if j = 0 then trigInterpolant 0 f else fun x => trigInterpolant j f x - trigInterpolant (j - 1) f x

@[simp] theorem trigModes_zero : trigModes 0 = {0} := by simp [trigModes]

@[simp] theorem trigInterpolant_add (j : ℕ) (f g : UnitAddCircle → ℂ) :
    trigInterpolant j (f + g) = trigInterpolant j f + trigInterpolant j g := by
  funext x
  simp only [trigInterpolant, trigSampleCoeff, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    mul_add]

@[simp] theorem trigInterpolant_smul (j : ℕ) (c : ℂ) (f : UnitAddCircle → ℂ) :
    trigInterpolant j (c • f) = c • trigInterpolant j f := by
  funext x
  simp only [trigInterpolant, trigSampleCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Each interpolant uses only frequencies in the level's dyadic box. -/
theorem trigModes_frequency_bound (j : ℕ) (n : ℤ) (h : n ∈ trigModes j) :
    n.natAbs ≤ 2 ^ j := by
  by_cases hj : j = 0
  · subst j
    simp [trigModes] at h
    subst n
    simp
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    have hm : -(2 ^ (j - 1) : ℤ) ≤ n ∧ n < (2 ^ (j - 1) : ℤ) := by
      simpa [trigModes, hj] using h
    have hp : (0 : ℤ) ≤ 2 ^ (j - 1) := by positivity
    have hd : (2 ^ (j - 1) : ℤ) ≤ 2 ^ j := by
      have he : j - 1 + 1 = j := by omega
      calc
        (2 ^ (j - 1) : ℤ) ≤ 2 ^ (j - 1) * 2 := by nlinarith
        _ = 2 ^ j := by rw [← pow_succ, he]
    have hn : (n.natAbs : ℤ) ≤ 2 ^ j := by omega
    exact_mod_cast hn

/-- The level-zero interpolant is evaluation at zero. -/
theorem trigInterpolant_zero (f : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    trigInterpolant 0 f x = f 0 := by
  simp [trigInterpolant, trigSampleCoeff, trigNode, trigModes]

/-- Interpolation in one coordinate, holding the others fixed. -/
noncomputable def trigCoordinate {d : ℕ} (j : ℕ) (i : Fin d)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) : ℂ :=
  trigInterpolant j (fun t => f (Function.update x i t)) (x i)

/-- The one-coordinate hierarchical difference on the torus. -/
noncomputable def trigCoordinateDifference {d : ℕ} (j : ℕ) (i : Fin d)
    (f : UnitAddTorus (Fin d) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  if j = 0 then trigCoordinate 0 i f
  else fun x => trigCoordinate j i f x - trigCoordinate (j - 1) i f x

/-- The tensor product of the univariate hierarchical interpolation differences. -/
noncomputable def trigTensorDifference {d : ℕ} (v : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  (List.ofFn fun i : Fin d => i).foldl
    (fun g i => trigCoordinateDifference (v i) i g) f

/-- The finite multi-indices in the level-N hyperbolic cross. -/
def trigIndexSet (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (N + 1)).filter
    (fun v => (∑ i, v i) ≤ N)

@[simp] theorem mem_trigIndexSet {d N : ℕ} (v : Fin d → ℕ) :
    v ∈ trigIndexSet d N ↔ ∑ i, v i ≤ N := by
  simp only [trigIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro i
    have hi : v i ≤ ∑ j, v j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- The manuscript's trigonometric sparse-grid interpolation operator. -/
noncomputable def trigSparseGrid {d : ℕ} (N : ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ v ∈ trigIndexSet d N, trigTensorDifference v f x

@[simp] theorem trigCoordinate_add {d : ℕ} (j : ℕ) (i : Fin d)
    (f g : UnitAddTorus (Fin d) → ℂ) :
    trigCoordinate j i (f + g) = trigCoordinate j i f + trigCoordinate j i g := by
  funext x
  change trigInterpolant j ((fun t => f (Function.update x i t)) +
    (fun t => g (Function.update x i t))) (x i) = _
  exact congrFun (trigInterpolant_add j (fun t => f (Function.update x i t))
      (fun t => g (Function.update x i t))) (x i)

@[simp] theorem trigCoordinateDifference_add {d : ℕ} (j : ℕ) (i : Fin d)
    (f g : UnitAddTorus (Fin d) → ℂ) :
    trigCoordinateDifference j i (f + g) =
      trigCoordinateDifference j i f + trigCoordinateDifference j i g := by
  by_cases h : j = 0
  · simp [trigCoordinateDifference, h]
  · simp only [trigCoordinateDifference, h, ↓reduceIte, trigCoordinate_add]
    funext x
    simp only [Pi.add_apply]
    ring

@[simp] theorem trigTensorDifference_add {d : ℕ} (v : Fin d → ℕ)
    (f g : UnitAddTorus (Fin d) → ℂ) :
    trigTensorDifference v (f + g) = trigTensorDifference v f + trigTensorDifference v g := by
  unfold trigTensorDifference
  generalize (List.ofFn fun i : Fin d => i) = l
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, trigCoordinateDifference_add]
    exact ih _ _

@[simp] theorem trigSparseGrid_add {d : ℕ} (N : ℕ)
    (f g : UnitAddTorus (Fin d) → ℂ) :
    trigSparseGrid N (f + g) = trigSparseGrid N f + trigSparseGrid N g := by
  funext x
  simp [trigSparseGrid, Finset.sum_add_distrib]

@[simp] theorem trigCoordinate_smul {d : ℕ} (j : ℕ) (i : Fin d) (c : ℂ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    trigCoordinate j i (c • f) = c • trigCoordinate j i f := by
  funext x
  change trigInterpolant j (c • (fun t => f (Function.update x i t))) (x i) = _
  exact congrFun (trigInterpolant_smul j c (fun t => f (Function.update x i t))) (x i)

@[simp] theorem trigCoordinateDifference_smul {d : ℕ} (j : ℕ) (i : Fin d)
    (c : ℂ) (f : UnitAddTorus (Fin d) → ℂ) :
    trigCoordinateDifference j i (c • f) = c • trigCoordinateDifference j i f := by
  by_cases h : j = 0
  · simp [trigCoordinateDifference, h]
  · simp only [trigCoordinateDifference, h, ↓reduceIte, trigCoordinate_smul]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

@[simp] theorem trigTensorDifference_smul {d : ℕ} (v : Fin d → ℕ) (c : ℂ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    trigTensorDifference v (c • f) = c • trigTensorDifference v f := by
  unfold trigTensorDifference
  generalize (List.ofFn fun i : Fin d => i) = l
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, trigCoordinateDifference_smul]
    exact ih _

@[simp] theorem trigSparseGrid_smul {d : ℕ} (N : ℕ) (c : ℂ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    trigSparseGrid N (c • f) = c • trigSparseGrid N f := by
  funext x
  simp [trigSparseGrid, Finset.mul_sum, smul_eq_mul]

/-- Every sample interpolant is a continuous trigonometric polynomial. -/
theorem trigInterpolant_continuous (j : ℕ) (f : UnitAddCircle → ℂ) :
    Continuous (trigInterpolant j f) := by
  unfold trigInterpolant
  fun_prop

/-- Coordinate interpolation preserves continuity on the finite torus. -/
theorem trigCoordinate_continuous {d : ℕ} (j : ℕ) (i : Fin d)
    (f : UnitAddTorus (Fin d) → ℂ) (hf : Continuous f) :
    Continuous (trigCoordinate j i f) := by
  unfold trigCoordinate trigInterpolant trigSampleCoeff
  fun_prop

theorem trigCoordinateDifference_continuous {d : ℕ} (j : ℕ) (i : Fin d)
    (f : UnitAddTorus (Fin d) → ℂ) (hf : Continuous f) :
    Continuous (trigCoordinateDifference j i f) := by
  by_cases h : j = 0
  · simpa [trigCoordinateDifference, h] using trigCoordinate_continuous 0 i f hf
  · simp only [trigCoordinateDifference, h, ↓reduceIte]
    exact (trigCoordinate_continuous j i f hf).sub (trigCoordinate_continuous (j - 1) i f hf)

theorem trigTensorDifference_continuous {d : ℕ} (v : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (hf : Continuous f) :
    Continuous (trigTensorDifference v f) := by
  unfold trigTensorDifference
  generalize (List.ofFn fun i : Fin d => i) = l
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih =>
    simp only [List.foldl_cons]
    exact ih _ (trigCoordinateDifference_continuous (v i) i f hf)

theorem trigSparseGrid_continuous {d : ℕ} (N : ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (hf : Continuous f) :
    Continuous (trigSparseGrid N f) := by
  unfold trigSparseGrid
  exact continuous_finsetSum _ (fun v _ => trigTensorDifference_continuous v f hf)

/-- The hierarchy of interpolation differences telescopes to the level-N
interpolant, without any convergence assumption. -/
theorem trigDifference_telescope (N : ℕ) (f : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    ∑ j ∈ Finset.range (N + 1), trigDifference j f x = trigInterpolant N f x := by
  induction N with
  | zero => simp [trigDifference]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp [trigDifference]

/-- The Fourier coefficients of the interpolant vanish outside its exact
asymmetric frequency set. -/
theorem trigInterpolant_fourierCoeff_eq_zero (j : ℕ) (f : UnitAddCircle → ℂ)
    (n : ℤ) (hn : n ∉ trigModes j) :
    AddCircle.fourierCoeff (trigInterpolant j f) n = 0 := by
  have hre : trigInterpolant j f = ∑ m ∈ trigModes j,
      (trigSampleCoeff j f m • (AddCircle.fourier m : UnitAddCircle → ℂ)) := by
    funext x
    simp [trigInterpolant, smul_eq_mul]
  rw [hre, AddCircle.fourierCoeff_sum]
  · simp only [Finset.sum_apply, AddCircle.fourierCoeff_const_smul,
      AddCircle.fourierCoeff_fourier, Pi.single_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro m hm
    have hmn : m ≠ n := by intro h; subst m; exact hn hm
    simp [Ne.symm hmn]
  · intro m hm
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

/-- On its mode set, the Fourier coefficient is the discrete sample
coefficient used to construct the interpolant. -/
theorem trigInterpolant_fourierCoeff (j : ℕ) (f : UnitAddCircle → ℂ)
    (n : ℤ) (hn : n ∈ trigModes j) :
    AddCircle.fourierCoeff (trigInterpolant j f) n = trigSampleCoeff j f n := by
  have hre : trigInterpolant j f = ∑ m ∈ trigModes j,
      (trigSampleCoeff j f m • (AddCircle.fourier m : UnitAddCircle → ℂ)) := by
    funext x
    simp [trigInterpolant, smul_eq_mul]
  rw [hre, AddCircle.fourierCoeff_sum]
  · simp only [Finset.sum_apply, AddCircle.fourierCoeff_const_smul,
      AddCircle.fourierCoeff_fourier, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m hm hmn
      simp [Ne.symm hmn]
    · exact fun h => (h hn).elim
  · intro m hm
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

/-- The hierarchy difference cannot create a Fourier frequency absent from both
of its interpolants. -/
theorem trigDifference_fourierCoeff_eq_zero (j : ℕ) (f : UnitAddCircle → ℂ)
    (n : ℤ) (hj : n ∉ trigModes j) (hprev : n ∉ trigModes (j - 1)) :
    AddCircle.fourierCoeff (trigDifference j f) n = 0 := by
  by_cases hz : j = 0
  · subst j
    simpa [trigDifference] using trigInterpolant_fourierCoeff_eq_zero 0 f n hj
  · simp only [trigDifference, hz, ↓reduceIte]
    have hfun : (fun x => trigInterpolant j f x - trigInterpolant (j - 1) f x) =
        trigInterpolant j f + (-1 : ℂ) • trigInterpolant (j - 1) f := by
      funext x
      simp [sub_eq_add_neg]
    rw [hfun, AddCircle.fourierCoeff_add]
    · simp only [Pi.add_apply, AddCircle.fourierCoeff_const_smul,
        trigInterpolant_fourierCoeff_eq_zero _ _ _ hj,
        trigInterpolant_fourierCoeff_eq_zero _ _ _ hprev, smul_eq_mul, mul_zero, add_zero]
    · exact Continuous.integrable_of_hasCompactSupport
        (trigInterpolant_continuous j f) (.of_compactSpace _)
    · exact Continuous.integrable_of_hasCompactSupport
        (continuous_const.smul (trigInterpolant_continuous (j - 1) f)) (.of_compactSpace _)

/-- The hierarchy difference is band-limited to the stated dyadic radius. -/
theorem trigDifference_fourierCoeff_eq_zero_of_frequency_gt (j : ℕ)
    (f : UnitAddCircle → ℂ) (n : ℤ) (hn : 2 ^ j < n.natAbs) :
    AddCircle.fourierCoeff (trigDifference j f) n = 0 := by
  apply trigDifference_fourierCoeff_eq_zero
  · intro hm
    exact (not_le_of_gt hn) (trigModes_frequency_bound j n hm)
  · intro hm
    have hb := trigModes_frequency_bound (j - 1) n hm
    have hp : (2 : ℕ) ^ (j - 1) ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le j 1)
    exact (not_le_of_gt hn) (hb.trans hp)

/-- At each index beyond level N, the s-weight is controlled by the r-weight
with the recovery factor used in Proposition 24. -/
theorem trig_tail_weight (r s : ℝ) (N k : ℕ) (hrs : s ≤ r) (hk : N ≤ k) :
    (2 : ℝ) ^ (s * k) ≤ (2 : ℝ) ^ (-(r - s) * N) * (2 : ℝ) ^ (r * k) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hnk : (N : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr hnk)]

/-- Finite square-function tail weight estimate, independent of the analytic
sampling and synthesis bounds. -/
theorem trig_tail_square_sum {ι : Type*} (t : Finset ι) (levels : ι → ℕ)
    (a : ι → ℝ) (r s : ℝ) (N : ℕ) (hrs : s ≤ r)
    (hlevel : ∀ i ∈ t, N ≤ levels i) (ha : ∀ i ∈ t, 0 ≤ a i) :
    ∑ i ∈ t, ((2 : ℝ) ^ (s * levels i) * a i) ^ 2 ≤
      ((2 : ℝ) ^ (-(r - s) * N)) ^ 2 *
        ∑ i ∈ t, ((2 : ℝ) ^ (r * levels i) * a i) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hw := trig_tail_weight r s N (levels i) hrs (hlevel i hi)
  have hm := mul_le_mul_of_nonneg_right hw (ha i hi)
  have hn : 0 ≤ (2 : ℝ) ^ (s * levels i) * a i :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (ha i hi)
  have hs := mul_self_le_mul_self hn hm
  convert hs using 1 <;> ring

/-- Pointwise finite square-function tail estimate. -/
theorem trig_tail_square_function {ι : Type*} (t : Finset ι) (levels : ι → ℕ)
    (a : ι → ℝ) (r s : ℝ) (N : ℕ) (hrs : s ≤ r)
    (hlevel : ∀ i ∈ t, N ≤ levels i) (ha : ∀ i ∈ t, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ t, ((2 : ℝ) ^ (s * levels i) * a i) ^ 2) ≤
      (2 : ℝ) ^ (-(r - s) * N) *
        Real.sqrt (∑ i ∈ t, ((2 : ℝ) ^ (r * levels i) * a i) ^ 2) := by
  have h := Real.sqrt_le_sqrt (trig_tail_square_sum t levels a r s N hrs hlevel ha)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)] at h
  exact h

/-- Infinite square-function tail estimate; the target is kept in `ℝ≥0∞`
so it remains valid before finiteness of the square function is known. -/
theorem trig_tail_square_tsum {ι : Type*} (levels : ι → ℕ) (a : ι → ℝ)
    (r s : ℝ) (N : ℕ) (hrs : s ≤ r) (ha : ∀ i, 0 ≤ a i) :
    (∑' i, if N ≤ levels i then
      ENNReal.ofReal (((2 : ℝ) ^ (s * levels i) * a i) ^ 2) else 0) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (-(r - s) * N)) ^ 2) *
        ∑' i, ENNReal.ofReal (((2 : ℝ) ^ (r * levels i) * a i) ^ 2) := by
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro i
  by_cases hi : N ≤ levels i
  · simp only [hi, ↓reduceIte]
    have hb := trig_tail_square_sum {i} levels a r s N hrs (by simpa) (by simpa using ha i)
    simp only [Finset.sum_singleton] at hb
    have hb' := ENNReal.ofReal_le_ofReal hb
    rw [ENNReal.ofReal_mul (sq_nonneg _)] at hb'
    exact hb'
  · simp [hi]

/-- Transfer a pointwise square-function bound through the exact extended
`Lᵖ(ℓ²)` expression. No measurability assumption is needed because the
constant is finite. -/
theorem trig_square_lp_mono {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B : α → ℝ≥0∞) (q : ℝ≥0∞) (hq : q ≠ ∞) (p : ℝ) (hp : 0 < p)
    (h : ∀ x, A x ≤ q ^ 2 * B x) :
    (∫⁻ x, (A x) ^ (p / 2) ∂μ) ^ p⁻¹ ≤
      q * (∫⁻ x, (B x) ^ (p / 2) ∂μ) ^ p⁻¹ := by
  have hp2 : 0 ≤ p / 2 := by positivity
  have hpi : 0 ≤ p⁻¹ := by positivity
  have hqp : q ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (le_of_lt hp) hq
  have hscale : (q ^ 2) ^ (p / 2) = q ^ p := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    congr 1
    ring
  have hi : (∫⁻ x, (A x) ^ (p / 2) ∂μ) ≤
      q ^ p * ∫⁻ x, (B x) ^ (p / 2) ∂μ := by
    calc
      _ ≤ ∫⁻ x, (q ^ 2 * B x) ^ (p / 2) ∂μ := by
        apply lintegral_mono
        intro x
        exact ENNReal.rpow_le_rpow (h x) hp2
      _ = ∫⁻ x, q ^ p * (B x) ^ (p / 2) ∂μ := by
        congr 1
        funext x
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp2, hscale]
      _ = _ := lintegral_const_mul' _ _ hqp
  have hh := ENNReal.rpow_le_rpow hi hpi
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpi, ← ENNReal.rpow_mul] at hh
  have hp_inv : p * p⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hp)
  simpa [hp_inv] using hh

/-- The weighted `Lᵖ(ℓ²)` norm of a family of multivariate sampling pieces. -/
noncomputable def trigSquareNorm {d : ℕ} (p r : ℝ)
    (u : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℂ) : ℝ≥0∞ :=
  (∫⁻ x, (∑' v, ENNReal.ofReal
    (((2 : ℝ) ^ (r * (∑ i, v i : ℕ)) * ‖u v x‖) ^ 2)) ^ (p / 2)) ^ p⁻¹

/-- The part of the weighted sampling square function above hyperbolic level N. -/
noncomputable def trigTailSquareNorm {d : ℕ} (p s : ℝ) (N : ℕ)
    (u : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℂ) : ℝ≥0∞ :=
  (∫⁻ x, (∑' v, if N ≤ (∑ i, v i) then ENNReal.ofReal
    (((2 : ℝ) ^ (s * (∑ i, v i : ℕ)) * ‖u v x‖) ^ 2) else 0) ^ (p / 2)) ^ p⁻¹

/-- The actual weighted sampling square-function tail loses no logarithmic
factor when passing from smoothness `r` to `s`. -/
theorem trigTailSquareNorm_le {d : ℕ} (p r s : ℝ) (N : ℕ)
    (hp : 0 < p) (hrs : s ≤ r)
    (u : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℂ) :
    trigTailSquareNorm p s N u ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * N)) * trigSquareNorm p r u := by
  unfold trigTailSquareNorm trigSquareNorm
  apply trig_square_lp_mono volume _ _ _ ENNReal.ofReal_ne_top p hp
  intro x
  have h := trig_tail_square_tsum (fun v : Fin d → ℕ => ∑ i, v i)
    (fun v => ‖u v x‖) r s N hrs (fun _ => norm_nonneg _)
  rw [ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _) 2] at h
  exact h

/-- The generic square-function norm specializes exactly to the manuscript's
mixed Sobolev norm when the pieces are the sharp Fourier blocks. -/
theorem trigSquareNorm_fourierBlock {d : ℕ} (p r : ℝ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    trigSquareNorm p r (fun v => fourierBlock v f) = mixedSobolevNorm p r f := by
  unfold trigSquareNorm mixedSobolevNorm
  congr 1
  apply lintegral_congr
  intro x
  congr 1
  apply tsum_congr
  intro v
  congr 1
  rw [mul_pow, pow_two ((2 : ℝ) ^ (r * (∑ i, v i : ℕ))),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

/-- Unconditional decay of the high-level sharp Fourier square function in the
actual mixed Sobolev norm. -/
theorem mixedSobolev_fourier_tail {d : ℕ} (p r s : ℝ) (N : ℕ)
    (hp : 0 < p) (hrs : s ≤ r) (f : UnitAddTorus (Fin d) → ℂ) :
    trigTailSquareNorm p s N (fun v => fourierBlock v f) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * N)) * mixedSobolevNorm p r f := by
  simpa only [trigSquareNorm_fourierBlock] using
    trigTailSquareNorm_le p r s N hp hrs (fun v => fourierBlock v f)

/-- Monotonicity of the manuscript's mixed Sobolev norm in its smoothness
parameter, with constant one. -/
theorem mixedSobolevNorm_mono_smoothness {d : ℕ} (p r s : ℝ)
    (hp : 0 < p) (hrs : s ≤ r) (f : UnitAddTorus (Fin d) → ℂ) :
    mixedSobolevNorm p s f ≤ mixedSobolevNorm p r f := by
  have hz : trigTailSquareNorm p s 0 (fun v => fourierBlock v f) =
      mixedSobolevNorm p s f := by
    rw [← trigSquareNorm_fourierBlock p s f]
    simp [trigTailSquareNorm, trigSquareNorm]
  have h := mixedSobolev_fourier_tail p r s 0 hp hrs f
  simpa [hz] using h

/-- Mixed Sobolev membership persists when smoothness decreases. -/
theorem InMixedSobolev.mono_smoothness {d : ℕ} {p r s : ℝ}
    (hp : 0 < p) (hrs : s ≤ r) {f : UnitAddTorus (Fin d) → ℂ}
    (hf : InMixedSobolev p r f) : InMixedSobolev p s f :=
  ⟨hf.1, lt_of_le_of_lt (mixedSobolevNorm_mono_smoothness p r s hp hrs f) hf.2⟩

/-- Proposition 24 reduced to its two analytic inputs: the BU synthesis bound
for the actual residual, and the BU analysis bound for the actual sampling
pieces. These are explicit hypotheses, not additional axioms. -/
theorem trigRecovery_of_sampling_bounds {d : ℕ} (p r s : ℝ) (N : ℕ)
    (hp : 0 < p) (hrs : s ≤ r) (f : UnitAddTorus (Fin d) → ℂ)
    (C_s C_r : ℝ≥0∞)
    (hsynth : mixedSobolevNorm p s (f - trigSparseGrid N f) ≤
      C_s * trigTailSquareNorm p s N (fun v => trigTensorDifference v f))
    (hanalysis : trigSquareNorm p r (fun v => trigTensorDifference v f) ≤
      C_r * mixedSobolevNorm p r f) :
    mixedSobolevNorm p s (f - trigSparseGrid N f) ≤
      (C_s * C_r) * ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * N)) *
        mixedSobolevNorm p r f := by
  calc
    _ ≤ C_s * trigTailSquareNorm p s N (fun v => trigTensorDifference v f) := hsynth
    _ ≤ C_s * (ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * N)) *
        trigSquareNorm p r (fun v => trigTensorDifference v f)) :=
      by gcongr; exact trigTailSquareNorm_le p r s N hp hrs _
    _ ≤ C_s * (ENNReal.ofReal ((2 : ℝ) ^ (-(r - s) * N)) *
        (C_r * mixedSobolevNorm p r f)) :=
      by gcongr
    _ = _ := by ac_rfl

/-- The interpolant depends only on the samples on its grid. -/
theorem trigInterpolant_congr_samples (j : ℕ) (f g : UnitAddCircle → ℂ)
    (h : ∀ k : Fin (2 ^ j), f (trigNode j k) = g (trigNode j k)) :
    trigInterpolant j f = trigInterpolant j g := by
  funext x
  unfold trigInterpolant trigSampleCoeff
  apply Finset.sum_congr rfl
  intro n hn
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k]

/-- A coordinate difference depends only on the nodes at its own level. -/
theorem trigCoordinateDifference_congr_samples {d : ℕ} (j : ℕ) (i : Fin d)
    (f g : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (h : ∀ t ∈ trigNodes j, f (Function.update x i t) = g (Function.update x i t)) :
    trigCoordinateDifference j i f x = trigCoordinateDifference j i g x := by
  have hinterp (m : ℕ) (hm : m ≤ j) : trigCoordinate m i f x = trigCoordinate m i g x := by
    unfold trigCoordinate
    apply congrFun (trigInterpolant_congr_samples m _ _ ?_) (x i)
    intro k
    exact h _ (trigNodes_mono hm ⟨k, rfl⟩)
  by_cases hj : j = 0
  · simp only [trigCoordinateDifference, hj, ↓reduceIte]
    exact hinterp 0 (by omega)
  · simp only [trigCoordinateDifference, hj, ↓reduceIte]
    rw [hinterp j le_rfl, hinterp (j - 1) (Nat.sub_le _ _)]

/-- Sample locations for a partial tensor operation: coordinates in `l` lie
on their dyadic grids, while all other coordinates stay at the evaluation point. -/
def trigFaceRelation {d : ℕ} (v : Fin d → ℕ) (l : List (Fin d))
    (x y : UnitAddTorus (Fin d)) : Prop :=
  ∀ i, (i ∈ l → y i ∈ trigNodes (v i)) ∧ (i ∉ l → y i = x i)

/-- A finite composition of coordinate differences depends only on the
corresponding tensor-grid samples. -/
theorem trigFold_congr_samples {d : ℕ} (v : Fin d → ℕ) (l : List (Fin d))
    (hl : l.Nodup) (f g : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (h : ∀ y, trigFaceRelation v l x y → f y = g y) :
    l.foldl (fun q i => trigCoordinateDifference (v i) i q) f x =
      l.foldl (fun q i => trigCoordinateDifference (v i) i q) g x := by
  induction l generalizing f g x with
  | nil =>
    have heq : f x = g x := h x (by simp [trigFaceRelation])
    simpa using heq
  | cons i l ih =>
    have hnodup := List.nodup_cons.mp hl
    simp only [List.foldl_cons]
    apply ih hnodup.2
    intro y hy
    apply trigCoordinateDifference_congr_samples
    intro z hz
    apply h (Function.update y i z)
    intro q
    by_cases hqi : q = i
    · subst q
      simp [hz]
    · have hneq : q ≠ i := hqi
      simp only [List.mem_cons, hneq, false_or, Function.update_of_ne hneq]
      exact hy q

/-- The level-vector tensor grid in the unit torus. -/
def trigTensorGrid {d : ℕ} (v : Fin d → ℕ) : Set (UnitAddTorus (Fin d)) :=
  {x | ∀ i, x i ∈ trigNodes (v i)}

/-- A tensor difference is determined by the samples on its tensor grid. -/
theorem trigTensorDifference_congr_samples {d : ℕ} (v : Fin d → ℕ)
    (f g : UnitAddTorus (Fin d) → ℂ)
    (h : ∀ x ∈ trigTensorGrid v, f x = g x) :
    trigTensorDifference v f = trigTensorDifference v g := by
  funext x
  unfold trigTensorDifference
  apply trigFold_congr_samples v (List.ofFn fun i : Fin d => i)
    (List.nodup_ofFn.mpr (Function.injective_id)) f g x
  intro y hy
  apply h y
  intro i
  exact (hy i).1 (by simp)

/-- The sparse-grid interpolant is determined by the union of all level-vector
sample grids in its hyperbolic cross. -/
theorem trigSparseGrid_congr_samples {d : ℕ} (N : ℕ)
    (f g : UnitAddTorus (Fin d) → ℂ)
    (h : ∀ x, (∃ v ∈ trigIndexSet d N, x ∈ trigTensorGrid v) → f x = g x) :
    trigSparseGrid N f = trigSparseGrid N g := by
  funext x
  unfold trigSparseGrid
  apply Finset.sum_congr rfl
  intro v hv
  exact congrFun (trigTensorDifference_congr_samples v f g
    (fun y hy => h y ⟨v, hv, hy⟩)) x

/-- Every hyperbolic-cross index extends coordinatewise to a level vector of
exact total level N when the dimension is positive. -/
theorem trigIndex_extend {d N : ℕ} (hd : 0 < d) (v : Fin d → ℕ)
    (hv : (∑ i, v i) ≤ N) :
    ∃ w : Fin d → ℕ, (∀ i, v i ≤ w i) ∧ (∑ i, w i) = N := by
  let i₀ : Fin d := ⟨0, hd⟩
  let w : Fin d → ℕ := fun i => v i + if i = i₀ then N - ∑ j, v j else 0
  refine ⟨w, ?_, ?_⟩
  · intro i
    simp only [w]
    omega
  · simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    omega

/-- The sparse-grid nodes can be taken from exact total level N. -/
theorem trigSparseGrid_congr_exact_samples {d : ℕ} (hd : 0 < d) (N : ℕ)
    (f g : UnitAddTorus (Fin d) → ℂ)
    (h : ∀ x, (∃ v : Fin d → ℕ, (∑ i, v i) = N ∧ x ∈ trigTensorGrid v) → f x = g x) :
    trigSparseGrid N f = trigSparseGrid N g := by
  apply trigSparseGrid_congr_samples N f g
  intro x hx
  obtain ⟨v, hv, hxv⟩ := hx
  obtain ⟨w, hw, hsum⟩ := trigIndex_extend hd v ((mem_trigIndexSet v).1 hv)
  apply h x
  refine ⟨w, hsum, ?_⟩
  intro i
  exact trigNodes_mono (hw i) (hxv i)

@[simp] theorem trigSparseGrid_zero {d : ℕ} (N : ℕ) :
    trigSparseGrid N (0 : UnitAddTorus (Fin d) → ℂ) = 0 := by
  have h := trigSparseGrid_smul N (0 : ℂ) (0 : UnitAddTorus (Fin d) → ℂ)
  simpa using h

/-- A function vanishing on the exact-level sparse grid has zero
trigonometric sparse-grid interpolant. -/
theorem trigSparseGrid_eq_zero_of_exact_samples {d : ℕ} (hd : 0 < d) (N : ℕ)
    (f : UnitAddTorus (Fin d) → ℂ)
    (h : ∀ x, (∃ v : Fin d → ℕ, (∑ i, v i) = N ∧ x ∈ trigTensorGrid v) → f x = 0) :
    trigSparseGrid N f = 0 := by
  have hh := trigSparseGrid_congr_exact_samples hd N f 0 (by simpa using h)
  simpa using hh

/-- Every finite orthonormal Fourier projection is a contraction in `L²`.
The result is stated in a general complex inner-product space so it applies to
any finite set of torus frequencies. -/
theorem finiteOrthonormalProjection_norm_le {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → H) (hv : Orthonormal ℂ v) (t : Finset ι) (x : H) :
    ‖∑ i ∈ t, inner ℂ (v i) x • v i‖ ≤ ‖x‖ := by
  have hsq : ‖∑ i ∈ t, inner ℂ (v i) x • v i‖ ^ 2 =
      ∑ i ∈ t, ‖inner ℂ (v i) x‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hv.inner_sum]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm, Complex.mul_conj]
    change (↑(Complex.normSq (inner ℂ (v i) x)) : ℂ).re = _
    rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hb := hv.sum_inner_products_le x (s := t)
  rw [← hsq] at hb
  nlinarith [norm_nonneg (∑ i ∈ t, inner ℂ (v i) x • v i), norm_nonneg x]

/-- The default volume used in `mixedSobolevNorm` is the product of the
normalized circle Haar measures used by Mathlib's torus Fourier basis. -/
theorem trig_unit_torus_volume_eq_product_haar (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))) =
      Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle) := by
  rfl

/-- Pythagoras for a finite sum of an orthonormal family. -/
theorem finiteOrthonormal_sum_norm_sq {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → H) (hv : Orthonormal ℂ v) (t : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ t, c i • v i‖ ^ 2 = ∑ i ∈ t, ‖c i‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hv.inner_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm, Complex.mul_conj]
  change (↑(Complex.normSq (c i)) : ℂ).re = _
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Every finite sharp Fourier projection on the multivariate unit torus is
an `L²` contraction, uniformly over its frequency set. -/
theorem torus_sharp_projection_l2 {d : ℕ} (t : Finset (Fin d → ℤ))
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ‖∑ n ∈ t, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourierLp 2 n‖ ≤ ‖f‖ := by
  have h := finiteOrthonormalProjection_norm_le (UnitAddTorus.mFourierLp 2)
    (UnitAddTorus.orthonormal_mFourier (d := Fin d)) t f
  simpa only [← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_apply_apply,
    UnitAddTorus.coe_mFourierBasis] using h

/-- A finite collection of distinct sharp dyadic blocks is jointly an `L²`
contraction. The result uses the actual tensor boxes of the manuscript. -/
theorem torus_sharp_blocks_l2 {d : ℕ} (K : Finset (Fin d → ℕ))
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ‖∑ k ∈ K, ∑ n ∈ frequencyBox k,
      UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourierLp 2 n‖ ≤ ‖f‖ := by
  have hdis : (↑K : Set (Fin d → ℕ)).PairwiseDisjoint frequencyBox := by
    intro k hk l hl hkl
    exact frequencyBox_disjoint hkl
  rw [← Finset.sum_biUnion hdis]
  exact torus_sharp_projection_l2 (K.biUnion frequencyBox) f

/-- Pythagoras for the manuscript's sharp Fourier blocks on the torus. -/
theorem torus_sharp_blocks_pythagoras {d : ℕ} (K : Finset (Fin d → ℕ))
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ‖∑ k ∈ K, ∑ n ∈ frequencyBox k,
      UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourierLp 2 n‖ ^ 2 =
      ∑ k ∈ K, ‖∑ n ∈ frequencyBox k,
        UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourierLp 2 n‖ ^ 2 := by
  have hdis : (↑K : Set (Fin d → ℕ)).PairwiseDisjoint frequencyBox := by
    intro k hk l hl hkl
    exact frequencyBox_disjoint hkl
  rw [← Finset.sum_biUnion hdis]
  rw [finiteOrthonormal_sum_norm_sq _ (UnitAddTorus.orthonormal_mFourier (d := Fin d))]
  rw [Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro k hk
  exact (finiteOrthonormal_sum_norm_sq _
    (UnitAddTorus.orthonormal_mFourier (d := Fin d)) _ _).symm

/-- Unconditional finite `L²` synthesis estimate for any collection of sharp
Fourier blocks at or beyond level N. -/
theorem torus_sharp_blocks_tail_l2 {d : ℕ} (K : Finset (Fin d → ℕ))
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (r : ℝ) (N : ℕ) (hr : 0 ≤ r) (hlevel : ∀ k ∈ K, N ≤ ∑ i, k i) :
    ‖∑ k ∈ K, ∑ n ∈ frequencyBox k,
      UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourierLp 2 n‖ ≤
      (2 : ℝ) ^ (-r * N) * Real.sqrt
        (∑ k ∈ K, ((2 : ℝ) ^ (r * (∑ i, k i : ℕ)) *
          ‖∑ n ∈ frequencyBox k,
            UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourierLp 2 n‖) ^ 2) := by
  have h := trig_tail_square_function K (fun k => ∑ i, k i)
    (fun k => ‖∑ n ∈ frequencyBox k,
      UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourierLp 2 n‖) r 0 N hr hlevel
    (fun _ _ => norm_nonneg _)
  simp only [zero_mul, Real.rpow_zero, one_mul, sub_zero] at h
  rw [← torus_sharp_blocks_pythagoras K f, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at h
  exact h

/-- The final scalar step in the recovery proof, once the analysis and synthesis
estimates have been established. -/
theorem trig_tail_compose {a b C₁ C₂ q : ℝ}
    (ha : a ≤ C₁ * b) (hb : b ≤ q * C₂) (hC₁ : 0 ≤ C₁) :
    a ≤ (C₁ * C₂) * q := by
  calc
    a ≤ C₁ * b := ha
    _ ≤ C₁ * (q * C₂) := mul_le_mul_of_nonneg_left hb hC₁
    _ = (C₁ * C₂) * q := by ring

end SparseGridCertificate
