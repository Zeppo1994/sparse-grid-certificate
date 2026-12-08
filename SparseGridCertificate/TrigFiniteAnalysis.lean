import SparseGridCertificate.TrigPeetreVector
import SparseGridCertificate.TrigTensorAnalysis
import SparseGridCertificate.SamplingFourierAnalysis
import SparseGridCertificate.SamplingSquare

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev PairCircle := UnitAddCircle × UnitAddCircle
private noncomputable def pairCircleHaar : Measure PairCircle :=
  (AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle

/-- The actual Lp(ℓ²) size of a countable family of continuous functions
on the two-circle product. -/
noncomputable def trigPairSequenceNorm (p : ℝ) (u : ℕ → PairCircle → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun w => ENNReal.lqNorm 2 (fun i => ‖u i w‖ₑ)) (ENNReal.ofReal p) pairCircleHaar

theorem measurable_trigPairSequenceSquare (u : ℕ → PairCircle → ℂ) (hu : ∀ i, Continuous (u i)) :
    Measurable (fun w => ENNReal.lqNorm 2 (fun i => ‖u i w‖ₑ)) :=
  measurable_lqNorm_comp (fun i => (hu i).enorm.measurable) 2

/-- Minkowski's inequality in the genuine mixed Lp(ℓ²) norm. -/
theorem trigPairSequenceNorm_add_le (p : ℝ) (hp : 1 ≤ p)
    (u v : ℕ → PairCircle → ℂ) (hu : ∀ i, Continuous (u i)) (hv : ∀ i, Continuous (v i)) :
    trigPairSequenceNorm p (fun i => u i + v i) ≤ trigPairSequenceNorm p u + trigPairSequenceNorm p v := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp
  let U : PairCircle → ℝ≥0∞ := fun w => ENNReal.lqNorm 2 (fun i => ‖u i w‖ₑ)
  let V : PairCircle → ℝ≥0∞ := fun w => ENNReal.lqNorm 2 (fun i => ‖v i w‖ₑ)
  let W : PairCircle → ℝ≥0∞ := fun w => ENNReal.lqNorm 2 (fun i => ‖(u i + v i) w‖ₑ)
  have hW : AEStronglyMeasurable W pairCircleHaar :=
    (measurable_trigPairSequenceSquare (fun i => u i + v i) (fun i => (hu i).add (hv i))).aestronglyMeasurable
  have hw (w : PairCircle) : W w ≤ U w + V w := by
    calc
      _ ≤ ENNReal.lqNorm 2 (fun i => ‖u i w‖ₑ + ‖v i w‖ₑ) :=
        ENNReal.lqNorm_mono (fun i => eNorm_add_le _ _)
      _ ≤ _ := ENNReal.lqNorm_add_le (by norm_num) _ _
  calc
    _ ≤ eLpNorm (U + V) _ _ := by
      apply eLpNorm_mono_eNorm hW
      intro w
      simpa only [eNorm_eq_self, Pi.add_apply] using hw w
    _ ≤ _ := eLpNorm_add_le hp'

set_option maxHeartbeats 1000000 in
/-- Minkowski's inequality for finite sums of function families. -/
theorem trigPairSequenceNorm_finset_sum_le {ι : Type*} (p : ℝ) (hp : 1 ≤ p)
    (s : Finset ι) (u : ι → ℕ → PairCircle → ℂ)
    (hu : ∀ i ∈ s, ∀ n, Continuous (u i n)) :
    trigPairSequenceNorm p (fun n => ∑ i ∈ s, u i n) ≤
      ∑ i ∈ s, trigPairSequenceNorm p (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trigPairSequenceNorm]
  | @insert i s hi ih =>
    have hi' : ∀ n, Continuous (u i n) := hu i (Finset.mem_insert_self _ _)
    have hs' : ∀ k ∈ s, ∀ n, Continuous (u k n) := fun k hk => hu k (Finset.mem_insert_of_mem hk)
    have hscont (n : ℕ) : Continuous (∑ k ∈ s, u k n) :=
      by
        convert continuous_finsetSum s (fun k hk => hs' k hk n) using 1
        funext x
        exact Finset.sum_apply x s (fun k => u k n)
    simp only [Finset.sum_insert hi]
    calc
      _ ≤ trigPairSequenceNorm p (u i) + trigPairSequenceNorm p (fun n => ∑ k ∈ s, u k n) :=
        trigPairSequenceNorm_add_le p hp _ _ hi' hscont
      _ ≤ _ := by
        apply add_le_add_right
        exact ih hs'

/-- The sampling bandwidth factor is the usual dyadic weight. -/
theorem trigBandGrowth_eq_dyadicWeight (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    ENNReal.ofReal (((2 : ℝ) ^ n) ^ a) = ENNReal.dyadicWeight a n := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) ha,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  simp only [ENNReal.dyadicWeight, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]

/-- The shift profile is summable in both coordinates, uniformly over all
finite sets of shifts. -/
theorem trig_shiftProfile_tsum_le (s L : ℝ) (hs : 0 ≤ s) :
    ∑' v : Fin 2 → ℕ, ∏ i, Rd.almostDiagProfile s L (1 - (v i : ℤ)) ≤
      ENNReal.almostDiagonalConst s L ^ 2 := by
  have hprof := Rd.tsum_almostDiagProfile_le s L hs
  have hrow (i : Fin 2) : ∑' n : ℕ, Rd.almostDiagProfile s L (1 - (n : ℤ)) ≤
      ENNReal.almostDiagonalConst s L := by
    exact (tsum_comp_le_tsum_of_injective (fun n m h => by omega) _).trans hprof
  calc
    _ ≤ ∏ i : Fin 2, ∑' n : ℕ, Rd.almostDiagProfile s L (1 - (n : ℤ)) :=
      Rd.tsum_prod_le_prod_tsum _
    _ ≤ ∏ _i : Fin 2, ENNReal.almostDiagonalConst s L := Finset.prod_le_prod (fun i _ => hrow i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- On the non-cancelled overlap region, the output smoothness weight and
the sampling growth are controlled by a summable shifted profile. -/
theorem trig_weight_growth_profile_le (a r : ℝ) (L j k : ℕ) (ha : 0 ≤ a)
    (hjk : j ≤ k + 1) :
    ENNReal.dyadicWeight r j * ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a) ≤
      (2 : ℝ≥0∞) ^ (a + L) * Rd.almostDiagProfile (r - a) L ((j : ℤ) - k) *
        ENNReal.dyadicWeight r k := by
  rw [trigBandGrowth_eq_dyadicWeight a ha]
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  by_cases hkj : k ≤ j
  · have hs : (0 : ℤ) ≤ (j : ℤ) - k := by omega
    have hsub : k - j = 0 := Nat.sub_eq_zero_of_le hkj
    simp only [Rd.almostDiagProfile, hs, if_true, hsub, ENNReal.dyadicWeight]
    rw [← ENNReal.rpow_add _ _ h2 h2t, ← ENNReal.rpow_add _ _ h2 h2t,
      ← ENNReal.rpow_add _ _ h2 h2t]
    apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have hbound : (j : ℝ) - k ≤ 1 := by
      have hh : (j : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hjk
      linarith
    have hnon : 0 ≤ (j : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hkj)
    nlinarith [show (0 : ℝ) ≤ L by positivity]
  · have hs : ¬ (0 : ℤ) ≤ (j : ℤ) - k := by omega
    have hjk' : j ≤ k := by omega
    simp only [Rd.almostDiagProfile, hs, if_false, ENNReal.dyadicWeight]
    rw [← ENNReal.rpow_add _ _ h2 h2t, ← ENNReal.rpow_add _ _ h2 h2t,
      ← ENNReal.rpow_add _ _ h2 h2t]
    apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast [Nat.cast_sub hjk']
    nlinarith [show (0 : ℝ) ≤ L by positivity]

/-- The two-coordinate weight and sampling growth factor are bounded by a
product of two summable almost-diagonal profiles. -/
theorem trig_mixedWeight_growth_profile_le (a r : ℝ) (L : ℕ) (ha : 0 ≤ a)
    (j k : Fin 2 → ℕ) (hjk : ∀ i, j i ≤ k i + 1) :
    Rd.mixedWeight r j *
      (∏ i, ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a)) ≤
      ((2 : ℝ≥0∞) ^ (a + L)) ^ 2 *
        ((∏ i, Rd.almostDiagProfile (r - a) L ((j i : ℤ) - k i)) * Rd.mixedWeight r k) := by
  have h₀ := trig_weight_growth_profile_le a r L (j 0) (k 0) ha (hjk 0)
  have h₁ := trig_weight_growth_profile_le a r L (j 1) (k 1) ha (hjk 1)
  have hh := mul_le_mul' h₀ h₁
  simp only [Rd.mixedWeight, Fin.prod_univ_two]
  convert hh using 1 <;> ring

/-- The nonnegative relative shift `k+1-j` on each coordinate. -/
def trigRelativeShift (j k : Fin 2 → ℕ) : Fin 2 → ℕ := fun i => k i + 1 - j i

/-- The input band indexed by a relative shift and an output level. -/
def trigShiftInput (v j : Fin 2 → ℕ) : Fin 2 → ℕ := fun i => j i + v i - 1

/-- Validity excludes the nonexistent band `-1` at level zero. -/
def trigShiftValid (v j : Fin 2 → ℕ) : Prop := ∀ i, 1 ≤ j i + v i

theorem trigShiftValid_relative (j k : Fin 2 → ℕ) (h : ∀ i, j i ≤ k i + 1) :
    trigShiftValid (trigRelativeShift j k) j := by
  intro i
  dsimp [trigRelativeShift]
  have := h i
  omega

theorem trigShiftInput_relative (j k : Fin 2 → ℕ) (h : ∀ i, j i ≤ k i + 1) :
    trigShiftInput (trigRelativeShift j k) j = k := by
  funext i
  dsimp [trigShiftInput, trigRelativeShift]
  have := h i
  omega

theorem trigRelativeShift_input (v j : Fin 2 → ℕ) (h : trigShiftValid v j) :
    trigRelativeShift j (trigShiftInput v j) = v := by
  funext i
  dsimp [trigRelativeShift, trigShiftInput]
  have := h i
  omega

theorem trigShiftInput_inj (v j j' : Fin 2 → ℕ) (hj : trigShiftValid v j)
    (hj' : trigShiftValid v j') (h : trigShiftInput v j = trigShiftInput v j') : j = j' := by
  funext i
  have h' := congrFun h i
  have ha := hj i
  have hb := hj' i
  dsimp [trigShiftInput] at h'
  omega

theorem trigShiftInput_profile (v j : Fin 2 → ℕ) (h : trigShiftValid v j) (i : Fin 2) :
    (j i : ℤ) - trigShiftInput v j i = 1 - (v i : ℤ) := by
  have hv := h i
  dsimp [trigShiftInput]
  omega

/-- The finite shifts that occur between selected input and output levels. -/
noncomputable def trigFiniteShifts (J K : Finset (Fin 2 → ℕ)) : Finset (Fin 2 → ℕ) :=
  J.biUnion fun j => (K.filter fun k => ∀ i, j i ≤ k i + 1).image (trigRelativeShift j)

theorem trigRelativeShift_mem_finiteShifts (J K : Finset (Fin 2 → ℕ))
    (j k : Fin 2 → ℕ) (hj : j ∈ J) (hk : k ∈ K) (h : ∀ i, j i ≤ k i + 1) :
    trigRelativeShift j k ∈ trigFiniteShifts J K := by
  apply Finset.mem_biUnion.mpr
  refine ⟨j, hj, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, h⟩, rfl⟩⟩

open Classical in
/-- A finite sum with two-level cancellation can be regrouped exactly by
relative shifts, with no duplicated input band. -/
theorem trig_finite_sum_reindex_shifts {E : Type*} [AddCommMonoid E]
    (J K : Finset (Fin 2 → ℕ)) (j : Fin 2 → ℕ) (hj : j ∈ J)
    (F : (Fin 2 → ℕ) → E)
    (hzero : ∀ k ∈ K, (¬ ∀ i, j i ≤ k i + 1) → F k = 0) :
    ∑ k ∈ K, F k = ∑ v ∈ trigFiniteShifts J K,
      if trigShiftValid v j ∧ trigShiftInput v j ∈ K then F (trigShiftInput v j) else 0 := by
  classical
  apply Finset.sum_bij_ne_zero (fun k _ _ => trigRelativeShift j k)
  · intro k hk hk0
    have ho : ∀ i, j i ≤ k i + 1 := by
      by_contra hn
      exact hk0 (hzero k hk hn)
    exact trigRelativeShift_mem_finiteShifts J K j k hj hk ho
  · intro k hk hk0 l hl hl0 he
    have hk' : ∀ i, j i ≤ k i + 1 := by
      by_contra hn
      exact hk0 (hzero k hk hn)
    have hl' : ∀ i, j i ≤ l i + 1 := by
      by_contra hn
      exact hl0 (hzero l hl hn)
    calc
      k = trigShiftInput (trigRelativeShift j k) j := (trigShiftInput_relative j k hk').symm
      _ = trigShiftInput (trigRelativeShift j l) j := by rw [he]
      _ = l := trigShiftInput_relative j l hl'
  · intro v hv hv0
    have hs : trigShiftValid v j ∧ trigShiftInput v j ∈ K := by
      by_contra hn
      exact hv0 (by simp [hn])
    refine ⟨trigShiftInput v j, hs.2, ?_, trigRelativeShift_input v j hs.1⟩
    intro hF
    exact hv0 (by simp [hs, hF])
  · intro k hk hk0
    have ho : ∀ i, j i ≤ k i + 1 := by
      by_contra hn
      exact hk0 (hzero k hk hn)
    simp [trigShiftValid_relative j k ho, trigShiftInput_relative j k ho, hk]

open Classical in
/-- A fixed valid shift selects every input band at most once. -/
theorem trigShift_tsum_indicator_le (v : Fin 2 → ℕ) (A : (Fin 2 → ℕ) → ℝ≥0∞) :
    ∑' j : Fin 2 → ℕ, (if trigShiftValid v j then A (trigShiftInput v j) else 0) ≤ ∑' k, A k := by
  let S : Set (Fin 2 → ℕ) := {j | trigShiftValid v j}
  have he : (fun j : Fin 2 → ℕ => if trigShiftValid v j then A (trigShiftInput v j) else 0) =
      S.indicator (fun j => A (trigShiftInput v j)) := by
    funext j
    by_cases h : trigShiftValid v j <;> simp [S, h]
  rw [he, ← tsum_subtype]
  apply tsum_comp_le_tsum_of_injective (f := fun j : S => trigShiftInput v j.val) _ A
  intro j j' h
  apply Subtype.ext
  exact trigShiftInput_inj v j.val j'.val j.property j'.property h

set_option maxHeartbeats 1000000 in
/-- The project tensor difference is the nested difference on the two
scalar circle coordinates. -/
theorem trigTensorDifference_pair_apply (j : Fin 2 → ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) (x y : UnitAddCircle) :
    trigTensorDifference j f ![x, y] =
      trigDifference (j 1) (fun v => trigDifference (j 0) (fun u => f ![u, v]) x) y := by
  have h₀ (z : UnitAddTorus (Fin 2)) :
      trigCoordinateDifference (j 0) 0 f z = trigDifference (j 0) (fun u => f ![u, z 1]) (z 0) := by
    have he : (fun u => f (Function.update z 0 u)) = fun u => f ![u, z 1] := by
      funext u
      congr 1
      funext i
      fin_cases i <;> simp
    have hc (l : ℕ) : trigCoordinate l 0 f z = trigInterpolant l (fun u => f ![u, z 1]) (z 0) := by
      change trigInterpolant l (fun u => f (Function.update z 0 u)) (z 0) = _
      rw [he]
    by_cases hj : j 0 = 0
    · simp [trigCoordinateDifference, trigDifference, hj, hc]
    · simp [trigCoordinateDifference, trigDifference, hj, hc]
  have h₁ (g : UnitAddTorus (Fin 2) → ℂ) :
      trigCoordinateDifference (j 1) 1 g ![x, y] = trigDifference (j 1) (fun v => g ![x, v]) y := by
    have he : (fun v => g (Function.update ![x, y] 1 v)) = fun v => g ![x, v] := by
      funext v
      congr 1
      funext i
      fin_cases i <;> simp
    have hc (l : ℕ) : trigCoordinate l 1 g ![x, y] = trigInterpolant l (fun v => g ![x, v]) y := by
      change trigInterpolant l (fun v => g (Function.update ![x, y] 1 v)) y = _
      rw [he]
    by_cases hj : j 1 = 0
    · simp [trigCoordinateDifference, trigDifference, hj, hc]
    · simp [trigCoordinateDifference, trigDifference, hj, hc]
  change trigCoordinateDifference (j 1) 1 (trigCoordinateDifference (j 0) 0 f) ![x, y] = _
  rw [h₁]
  congr 2
  funext v
  simpa using h₀ ![x, v]

/-- The project Fourier block in the two scalar circle coordinates. -/
noncomputable def trigPairFourierBlock (f : UnitAddTorus (Fin 2) → ℂ)
    (k : Fin 2 → ℕ) (w : PairCircle) : ℂ := fourierBlock k f ![w.1, w.2]

theorem continuous_trigPairFourierBlock (f : UnitAddTorus (Fin 2) → ℂ) (k : Fin 2 → ℕ) :
    Continuous (trigPairFourierBlock f k) := by
  have h : Continuous (fourierBlock k f) := by unfold fourierBlock; fun_prop
  apply h.comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

/-- The pair-coordinate Fourier block is band-limited in its first axis. -/
theorem trigPairFourierBlock_first_band (f : UnitAddTorus (Fin 2) → ℂ)
    (k : Fin 2 → ℕ) (y : UnitAddCircle) :
    ∃ c : ℤ → ℂ, ∀ x, trigPairFourierBlock f k (x, y) =
      ∑ n ∈ frequencyBand (k 0), c n * AddCircle.fourier n x := by
  refine ⟨fun n => ∑ m ∈ frequencyBand (k 1), UnitAddTorus.mFourierCoeff f ![n, m] * AddCircle.fourier m y, ?_⟩
  intro x
  have hk : ![k 0, k 1] = k := by funext i; fin_cases i <;> rfl
  change (∑ n ∈ frequencyBox k, UnitAddTorus.mFourierCoeff f n * UnitAddTorus.mFourier n ![x, y]) = _
  rw [← hk, trig_frequencyBox_sum_two]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The pair-coordinate Fourier block is band-limited in its second axis. -/
theorem trigPairFourierBlock_second_band (f : UnitAddTorus (Fin 2) → ℂ)
    (k : Fin 2 → ℕ) (x : UnitAddCircle) :
    ∃ c : ℤ → ℂ, ∀ y, trigPairFourierBlock f k (x, y) =
      ∑ n ∈ frequencyBand (k 1), c n * AddCircle.fourier n y := by
  refine ⟨fun m => ∑ n ∈ frequencyBand (k 0), UnitAddTorus.mFourierCoeff f ![n, m] * AddCircle.fourier n x, ?_⟩
  intro y
  have hk : ![k 0, k 1] = k := by funext i; fin_cases i <;> rfl
  change (∑ n ∈ frequencyBox k, UnitAddTorus.mFourierCoeff f n * UnitAddTorus.mFourier n ![x, y]) = _
  rw [← hk, trig_frequencyBox_sum_two, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The actual tensor difference in pair coordinates. -/
noncomputable def trigPairTensorDifference (j : Fin 2 → ℕ) (f : PairCircle → ℂ)
    (w : PairCircle) : ℂ :=
  trigDifference (j 1) (fun y => trigDifference (j 0) (fun x => f (x, y)) w.1) w.2

theorem continuous_trigPairTensorDifference (j : Fin 2 → ℕ) (f : PairCircle → ℂ)
    (hf : Continuous f) : Continuous (trigPairTensorDifference j f) := by
  let g : PairCircle → ℂ := fun w => trigDifference (j 0) (fun x => f (x, w.2)) w.1
  have hg : Continuous g := continuous_trigDifference_section (j 0) f hf
  have hh := continuous_trigDifference_section (j 1) (g ∘ Prod.swap) (hg.comp continuous_swap)
  change Continuous ((fun w : PairCircle => trigDifference (j 1)
    (fun y => (g ∘ Prod.swap) (y, w.2)) w.1) ∘ Prod.swap)
  exact hh.comp continuous_swap

/-- Pair-coordinate hierarchy sampling agrees with the project operator. -/
theorem trigPairTensorDifference_fourierBlock (j k : Fin 2 → ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) (w : PairCircle) :
    trigPairTensorDifference j (trigPairFourierBlock f k) w =
      trigTensorDifference j (fourierBlock k f) ![w.1, w.2] := by
  exact (trigTensorDifference_pair_apply j (fourierBlock k f) w.1 w.2).symm

/-- Exact two-level cancellation for a pair-coordinate Fourier block. -/
theorem trigPairTensorDifference_fourierBlock_eq_zero (j k : Fin 2 → ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) (h : ¬ ∀ i, j i ≤ k i + 1) :
    trigPairTensorDifference j (trigPairFourierBlock f k) = 0 := by
  have hh : k 0 + 2 ≤ j 0 ∨ k 1 + 2 ≤ j 1 := by
    by_contra hn
    push_neg at hn
    apply h
    have h0 : j 0 ≤ k 0 + 1 := by omega
    have h1 : j 1 ≤ k 1 + 1 := by omega
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hj : ![j 0, j 1] = j := by funext i; fin_cases i <;> rfl
  have hk : ![k 0, k 1] = k := by funext i; fin_cases i <;> rfl
  have hz := trigTensorDifference_fourierBlock_two_eq_zero (j 0) (j 1) (k 0) (k 1) hh f
  rw [hj, hk] at hz
  funext w
  rw [trigPairTensorDifference_fourierBlock, hz]
  rfl

/-- A fixed enumeration of the two-dimensional level lattice. -/
noncomputable def trigLevel2Enum : ℕ ≃ (Fin 2 → ℕ) := ((finTwoArrowEquiv ℕ).trans Nat.pairEquiv).symm

/-- The selected input block for a particular relative shift and output level. -/
def trigShiftSelected (J K : Finset (Fin 2 → ℕ)) (v j : Fin 2 → ℕ) : Prop :=
  j ∈ J ∧ trigShiftValid v j ∧ trigShiftInput v j ∈ K

open Classical in
/-- The weighted sequence on a fixed relative shift is bounded by the
original block sequence times that shift's geometric profile. -/
theorem trigShift_weighted_lqNorm_le (a r : ℝ) (L : ℕ) (ha : 0 ≤ a)
    (J K : Finset (Fin 2 → ℕ)) (v : Fin 2 → ℕ) (G : (Fin 2 → ℕ) → ℝ≥0∞) :
    ENNReal.lqNorm 2 (fun n =>
      let j := trigLevel2Enum n
      let k := trigShiftInput v j
      if trigShiftSelected J K v j then
        Rd.mixedWeight r j *
          ((∏ i, ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a)) * G k)
      else 0) ≤
      (((2 : ℝ≥0∞) ^ (a + L)) ^ 2 *
        (∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ)))) *
        ENNReal.lqNorm 2 (fun k => if k ∈ K then Rd.mixedWeight r k * G k else 0) := by
  let C : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (a + L)) ^ 2 *
    (∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ)))
  let A : (Fin 2 → ℕ) → ℝ≥0∞ := fun k => if k ∈ K then Rd.mixedWeight r k * G k else 0
  let U : ℕ → ℝ≥0∞ := fun n =>
    let j := trigLevel2Enum n
    if trigShiftValid v j then A (trigShiftInput v j) else 0
  have hpoint (n : ℕ) :
      (let j := trigLevel2Enum n
       let k := trigShiftInput v j
       if trigShiftSelected J K v j then
         Rd.mixedWeight r j * ((∏ i, ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a)) * G k)
       else 0) ≤ C * U n := by
    let j := trigLevel2Enum n
    let k := trigShiftInput v j
    change (if trigShiftSelected J K v j then
      Rd.mixedWeight r j * ((∏ i, ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a)) * G k)
      else 0) ≤ C * (if trigShiftValid v j then A k else 0)
    by_cases hsel : trigShiftSelected J K v j
    · have hvalid : trigShiftValid v j := hsel.2.1
      have hk : k ∈ K := hsel.2.2
      have hoverlap : ∀ i, j i ≤ k i + 1 := by
        intro i
        have hv := hvalid i
        dsimp [k, trigShiftInput]
        omega
      have hh := trig_mixedWeight_growth_profile_le a r L ha j k hoverlap
      have hprof : (∏ i, Rd.almostDiagProfile (r - a) L ((j i : ℤ) - k i)) =
          ∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [trigShiftInput_profile v j hvalid i]
      rw [hprof] at hh
      rw [if_pos hsel, if_pos hvalid]
      simp only [A, hk, if_true]
      simpa only [C, mul_assoc] using mul_le_mul_left hh (G k)
    · simp [hsel]
  have hsum : ∑' n, U n ^ 2 ≤ ∑' k, A k ^ 2 := by
    have he := trigLevel2Enum.tsum_eq (fun j => if trigShiftValid v j then A (trigShiftInput v j) ^ 2 else 0)
    have he' : (∑' n, U n ^ 2) =
        ∑' j : Fin 2 → ℕ, (if trigShiftValid v j then A (trigShiftInput v j) ^ 2 else 0) := by
      simpa [U, ite_pow] using he
    rw [he']
    exact trigShift_tsum_indicator_le v (fun k => A k ^ 2)
  have hlq : ENNReal.lqNorm 2 U ≤ ENNReal.lqNorm 2 A := by
    simp only [ENNReal.lqNorm_eq_tsum (q := 2) (by norm_num) (by simp), ENNReal.toReal_ofNat,
      one_div, ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow hsum (by norm_num)
  calc
    _ ≤ ENNReal.lqNorm 2 (fun n => C * U n) := ENNReal.lqNorm_mono hpoint
    _ = C * ENNReal.lqNorm 2 U := ENNReal.lqNorm_const_mul C U
    _ ≤ _ := mul_le_mul_right hlq C

open Classical in
/-- The selected project Fourier block, already carrying its output
smoothness weight, for one relative shift. -/
noncomputable def trigShiftFamily (r : ℝ) (J K : Finset (Fin 2 → ℕ))
    (f : UnitAddTorus (Fin 2) → ℂ) (v : Fin 2 → ℕ) (n : ℕ) : PairCircle → ℂ :=
  let j := trigLevel2Enum n
  if trigShiftSelected J K v j then
    ((Rd.mixedWeight r j).toReal : ℂ) • trigPairFourierBlock f (trigShiftInput v j)
  else 0

theorem trig_mixedWeight_scalar_enorm (r : ℝ) (j : Fin 2 → ℕ) :
    ‖((Rd.mixedWeight r j).toReal : ℂ)‖ₑ = Rd.mixedWeight r j := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Rd.mixedWeight_ne_top r j)]

theorem continuous_trigShiftFamily (r : ℝ) (J K : Finset (Fin 2 → ℕ))
    (f : UnitAddTorus (Fin 2) → ℂ) (v : Fin 2 → ℕ) (n : ℕ) :
    Continuous (trigShiftFamily r J K f v n) := by
  classical
  unfold trigShiftFamily
  dsimp only
  split_ifs
  · exact continuous_const.smul (continuous_trigPairFourierBlock f _)
  · exact continuous_const

theorem trigShiftFamily_first_band (r : ℝ) (J K : Finset (Fin 2 → ℕ))
    (f : UnitAddTorus (Fin 2) → ℂ) (v : Fin 2 → ℕ) (n : ℕ) (y : UnitAddCircle) :
    ∃ c : ℤ → ℂ, ∀ x, trigShiftFamily r J K f v n (x, y) =
      ∑ m ∈ frequencyBand (trigShiftInput v (trigLevel2Enum n) 0), c m * AddCircle.fourier m x := by
  classical
  by_cases h : trigShiftSelected J K v (trigLevel2Enum n)
  · obtain ⟨c, hc⟩ := trigPairFourierBlock_first_band f (trigShiftInput v (trigLevel2Enum n)) y
    refine ⟨fun m => ((Rd.mixedWeight r (trigLevel2Enum n)).toReal : ℂ) * c m, ?_⟩
    intro x
    simp only [trigShiftFamily, h, if_true, Pi.smul_apply, smul_eq_mul, hc x, Finset.mul_sum, mul_assoc]
  · refine ⟨0, ?_⟩
    intro x
    simp [trigShiftFamily, h]

theorem trigShiftFamily_second_band (r : ℝ) (J K : Finset (Fin 2 → ℕ))
    (f : UnitAddTorus (Fin 2) → ℂ) (v : Fin 2 → ℕ) (n : ℕ) (x : UnitAddCircle) :
    ∃ c : ℤ → ℂ, ∀ y, trigShiftFamily r J K f v n (x, y) =
      ∑ m ∈ frequencyBand (trigShiftInput v (trigLevel2Enum n) 1), c m * AddCircle.fourier m y := by
  classical
  by_cases h : trigShiftSelected J K v (trigLevel2Enum n)
  · obtain ⟨c, hc⟩ := trigPairFourierBlock_second_band f (trigShiftInput v (trigLevel2Enum n)) x
    refine ⟨fun m => ((Rd.mixedWeight r (trigLevel2Enum n)).toReal : ℂ) * c m, ?_⟩
    intro y
    simp only [trigShiftFamily, h, if_true, Pi.smul_apply, smul_eq_mul, hc y, Finset.mul_sum, mul_assoc]
  · refine ⟨0, ?_⟩
    intro y
    simp [trigShiftFamily, h]

/-- The selected hierarchy pieces associated with one frequency shift. -/
noncomputable def trigShiftTensorFamily (r : ℝ) (J K : Finset (Fin 2 → ℕ))
    (f : UnitAddTorus (Fin 2) → ℂ) (v : Fin 2 → ℕ) (n : ℕ) : PairCircle → ℂ :=
  trigPairTensorDifference (trigLevel2Enum n) (trigShiftFamily r J K f v n)

/-- The weighted sharp-block square norm on the product circle. -/
noncomputable def trigPairFourierBlockNorm (p r : ℝ) (K : Finset (Fin 2 → ℕ))
    (f : UnitAddTorus (Fin 2) → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun w : PairCircle => ENNReal.lqNorm 2 (fun k =>
    if k ∈ K then Rd.mixedWeight r k * ‖trigPairFourierBlock f k w‖ₑ else 0))
      (ENNReal.ofReal p) pairCircleHaar

/-- The norm of one complete shifted band family is bounded by the geometric
shift profile times the original sharp-block norm. -/
theorem trigShiftTensorNorm_le (p a σ r : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (hσ : 1 < σ) (hs : 1 < a * σ)
    (hσp : σ < p) (hσ₂ : σ < 2) (M : ℕ) (hM : a * σ ≤ M)
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) (L : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (J K : Finset (Fin 2 → ℕ))
      (f : UnitAddTorus (Fin 2) → ℂ) (v : Fin 2 → ℕ),
      trigPairSequenceNorm p (trigShiftTensorFamily r J K f v) ≤
        (B * ((2 : ℝ≥0∞) ^ (a + L)) ^ 2) *
          ((∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ))) *
            trigPairFourierBlockNorm p r K f) := by
  obtain ⟨B, hB, hvector⟩ := trigTensorDifference_product_sharpBand_le p a σ hp ha hσ hs hσp hσ₂ M hM m hm hpm
  refine ⟨B, hB, ?_⟩
  intro J K f v
  let j₁ (n : ℕ) := trigLevel2Enum n 0
  let j₂ (n : ℕ) := trigLevel2Enum n 1
  let k₁ (n : ℕ) := trigShiftInput v (trigLevel2Enum n) 0
  let k₂ (n : ℕ) := trigShiftInput v (trigLevel2Enum n) 1
  let F : ℕ → PairCircle → ℂ := trigShiftFamily r J K f v
  let C : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (a + L)) ^ 2 *
    (∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ)))
  let S : PairCircle → ℝ≥0∞ := fun w => ENNReal.lqNorm 2 (fun n =>
    (ENNReal.ofReal (((2 : ℝ) ^ (k₁ n - j₁ n)) ^ a) *
      ENNReal.ofReal (((2 : ℝ) ^ (k₂ n - j₂ n)) ^ a)) * ‖F n w‖ₑ)
  let T : PairCircle → ℝ≥0∞ := fun w => ENNReal.lqNorm 2 (fun k =>
    if k ∈ K then Rd.mixedWeight r k * ‖trigPairFourierBlock f k w‖ₑ else 0)
  have hS : AEStronglyMeasurable S pairCircleHaar := by
    apply Measurable.aestronglyMeasurable
    apply measurable_lqNorm_comp
    intro n
    exact ((continuous_trigShiftFamily r J K f v n).enorm.measurable.const_mul _)
  have hpoint (w : PairCircle) : S w ≤ C * T w := by
    have hh := trigShift_weighted_lqNorm_le a r L ha J K v (fun k => ‖trigPairFourierBlock f k w‖ₑ)
    change S w ≤ C * T w
    apply le_trans _ hh
    apply ENNReal.lqNorm_mono
    intro n
    by_cases hsel : trigShiftSelected J K v (trigLevel2Enum n)
    · simp only [F, trigShiftFamily, hsel, if_true, Pi.smul_apply, eNorm_smul,
        trig_mixedWeight_scalar_enorm, Fin.prod_univ_two, j₁, j₂, k₁, k₂]
      simp only [mul_assoc, mul_left_comm, mul_comm]
      exact le_rfl
    · simp [F, trigShiftFamily, hsel]
  have hnorm : eLpNorm S (ENNReal.ofReal p) pairCircleHaar ≤ C * trigPairFourierBlockNorm p r K f := by
    calc
      _ ≤ eLpNorm (fun w => C * T w) _ _ := by
        apply eLpNorm_mono_eNorm hS
        intro w
        simpa only [eNorm_eq_self] using hpoint w
      _ = _ := eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)
  have hv := hvector j₁ j₂ k₁ k₂ F (continuous_trigShiftFamily r J K f v)
    (trigShiftFamily_first_band r J K f v) (trigShiftFamily_second_band r J K f v)
  have heU : (fun w => ENNReal.lqNorm 2 (fun n => ‖trigShiftTensorFamily r J K f v n w‖ₑ)) =
      trigProductTensorDifferenceSquare j₁ j₂ F := by
    funext w
    simp only [trigPairSequenceNorm, trigShiftTensorFamily, trigPairTensorDifference,
      trigProductTensorDifferenceSquare, ENNReal.lqNorm_eq_tsum (q := 2) (by norm_num) (by simp),
      ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div, j₁, j₂, F]
  have heS : S = (fun w => (∑' n,
      (ENNReal.ofReal (((2 : ℝ) ^ (k₁ n - j₁ n)) ^ a) *
       ENNReal.ofReal (((2 : ℝ) ^ (k₂ n - j₂ n)) ^ a) * ‖F n w‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) := by
    funext w
    simp only [S, ENNReal.lqNorm_eq_tsum (q := 2) (by norm_num) (by simp),
      ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
  change eLpNorm (fun w => ENNReal.lqNorm 2 (fun n => ‖trigShiftTensorFamily r J K f v n w‖ₑ))
      (ENNReal.ofReal p) pairCircleHaar ≤ _
  rw [heU]
  change _ ≤ (B * ((2 : ℝ≥0∞) ^ (a + L)) ^ 2) *
    ((∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ))) * trigPairFourierBlockNorm p r K f)
  calc
    _ ≤ B * eLpNorm S (ENNReal.ofReal p) pairCircleHaar := by rw [heS]; exact hv
    _ ≤ B * (C * trigPairFourierBlockNorm p r K f) := mul_le_mul_right hnorm B
    _ = _ := by dsimp [C]; ac_rfl

/-- Tensor hierarchy differences commute with constant scalar multiplication. -/
theorem trigPairTensorDifference_smul (j : Fin 2 → ℕ) (z : ℂ) (f : PairCircle → ℂ) :
    trigPairTensorDifference j (z • f) = z • trigPairTensorDifference j f := by
  funext w
  unfold trigPairTensorDifference
  have he (y : UnitAddCircle) : (fun x => (z • f) (x, y)) = z • (fun x => f (x, y)) := rfl
  simp_rw [he, trigDifference_smul_functions]
  change trigDifference (j 1) (z • (fun y => trigDifference (j 0) (fun x => f (x, y)) w.1)) w.2 = _
  rw [trigDifference_smul_functions]
  rfl

theorem trigPairTensorDifference_zero (j : Fin 2 → ℕ) :
    trigPairTensorDifference j (0 : PairCircle → ℂ) = 0 := by
  have h := trigPairTensorDifference_smul j 0 (0 : PairCircle → ℂ)
  simpa using h

open Classical in
/-- The selected shift family is the corresponding weighted tensor
hierarchy piece. -/
theorem trigShiftTensorFamily_apply (r : ℝ) (J K : Finset (Fin 2 → ℕ))
    (f : UnitAddTorus (Fin 2) → ℂ) (v : Fin 2 → ℕ) (n : ℕ) :
    trigShiftTensorFamily r J K f v n =
      if trigShiftSelected J K v (trigLevel2Enum n) then
        ((Rd.mixedWeight r (trigLevel2Enum n)).toReal : ℂ) •
          trigPairTensorDifference (trigLevel2Enum n)
            (trigPairFourierBlock f (trigShiftInput v (trigLevel2Enum n)))
      else 0 := by
  unfold trigShiftTensorFamily trigShiftFamily
  dsimp only
  by_cases h : trigShiftSelected J K v (trigLevel2Enum n)
  · rw [if_pos h, if_pos h]
    exact trigPairTensorDifference_smul _ _ _
  · rw [if_neg h, if_neg h, trigPairTensorDifference_zero]

open Classical in
/-- The finitely selected output hierarchy pieces, expressed as the sum of
weighted sharp-block contributions. -/
noncomputable def trigPairFiniteOutput (r : ℝ) (J K : Finset (Fin 2 → ℕ))
    (f : UnitAddTorus (Fin 2) → ℂ) (n : ℕ) : PairCircle → ℂ :=
  let j := trigLevel2Enum n
  if j ∈ J then ∑ k ∈ K, ((Rd.mixedWeight r j).toReal : ℂ) •
    trigPairTensorDifference j (trigPairFourierBlock f k) else 0

/-- The actual weighted finite output is exactly the finite sum of its
relative-shift families. -/
theorem trigPairFiniteOutput_eq_shift_sum (r : ℝ) (J K : Finset (Fin 2 → ℕ))
    (f : UnitAddTorus (Fin 2) → ℂ) :
    trigPairFiniteOutput r J K f = ∑ v ∈ trigFiniteShifts J K, trigShiftTensorFamily r J K f v := by
  classical
  funext n
  let j := trigLevel2Enum n
  rw [Finset.sum_apply]
  change (if j ∈ J then ∑ k ∈ K, ((Rd.mixedWeight r j).toReal : ℂ) •
    trigPairTensorDifference j (trigPairFourierBlock f k) else 0) =
      ∑ v ∈ trigFiniteShifts J K, trigShiftTensorFamily r J K f v n
  by_cases hj : j ∈ J
  · have hzero : ∀ k ∈ K, (¬ ∀ i, j i ≤ k i + 1) →
        ((Rd.mixedWeight r j).toReal : ℂ) • trigPairTensorDifference j (trigPairFourierBlock f k) = 0 := by
      intro k hk hnot
      rw [trigPairTensorDifference_fourierBlock_eq_zero j k f hnot, smul_zero]
    have he := trig_finite_sum_reindex_shifts J K j hj
      (fun k => ((Rd.mixedWeight r j).toReal : ℂ) • trigPairTensorDifference j (trigPairFourierBlock f k)) hzero
    rw [if_pos hj, he]
    apply Finset.sum_congr rfl
    intro v hv
    rw [trigShiftTensorFamily_apply]
    simp [trigShiftSelected, hj, j]
  · rw [if_neg hj]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    rw [trigShiftTensorFamily_apply]
    simp [trigShiftSelected, hj, j]

set_option maxHeartbeats 1000000 in
/-- The weighted finite sampling output is bounded uniformly in both finite
level sets by the weighted sharp Fourier block norm. -/
theorem trigPairFiniteOutput_norm_le (p a σ r : ℝ) (hp : 1 < p) (ha : 0 ≤ a) (har : a < r)
    [Fact (1 ≤ ENNReal.ofReal p)] (hσ : 1 < σ) (hs : 1 < a * σ)
    (hσp : σ < p) (hσ₂ : σ < 2) (M : ℕ) (hM : a * σ ≤ M)
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ))
    (L : ℕ) (hL : r - a < L) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (J K : Finset (Fin 2 → ℕ)) (f : UnitAddTorus (Fin 2) → ℂ),
      trigPairSequenceNorm p (trigPairFiniteOutput r J K f) ≤ B * trigPairFourierBlockNorm p r K f := by
  obtain ⟨B, hB, hshift⟩ := trigShiftTensorNorm_le p a σ r hp ha hσ hs hσp hσ₂ M hM m hm hpm L
  let D : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (a + L)) ^ 2
  let C : ℝ≥0∞ := ENNReal.almostDiagonalConst (r - a) L
  have hD : D ≠ ∞ := ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top)
  have hC : C ≠ ∞ := ENNReal.almostDiagonalConst_ne_top (sub_pos.mpr har) hL
  refine ⟨(B * D) * C ^ 2, ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hD) (ENNReal.pow_ne_top hC), ?_⟩
  intro J K f
  let S := trigFiniteShifts J K
  let N := trigPairFourierBlockNorm p r K f
  have hcont (v : Fin 2 → ℕ) (n : ℕ) : Continuous (trigShiftTensorFamily r J K f v n) :=
    continuous_trigPairTensorDifference _ _ (continuous_trigShiftFamily r J K f v n)
  have hsum : ∑ v ∈ S, (∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ))) ≤ C ^ 2 := by
    exact (sum_le_tsum S).trans (trig_shiftProfile_tsum_le (r - a) L (sub_nonneg.mpr har.le))
  rw [trigPairFiniteOutput_eq_shift_sum]
  have he : (∑ v ∈ S, trigShiftTensorFamily r J K f v) =
      fun n => ∑ v ∈ S, trigShiftTensorFamily r J K f v n := by
    funext n
    exact Finset.sum_apply n S _
  rw [he]
  calc
    _ ≤ ∑ v ∈ S, trigPairSequenceNorm p (trigShiftTensorFamily r J K f v) :=
      trigPairSequenceNorm_finset_sum_le p hp.le S _ (fun v hv n => hcont v n)
    _ ≤ ∑ v ∈ S, (B * D) *
        ((∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ))) * N) :=
      Finset.sum_le_sum (fun v hv => hshift J K f v)
    _ = (B * D) * ((∑ v ∈ S, ∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ))) * N) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (B * D) * (C ^ 2 * N) := mul_le_mul_right (mul_le_mul_left hsum N) _
    _ = _ := by dsimp only [N]; simp only [mul_assoc]

/-- The selected project Fourier blocks have no greater square norm than the
full mixed Sobolev norm. -/
theorem trigPairFourierBlockNorm_le_mixedSobolevNorm (p r : ℝ) (hp : 0 < p)
    (K : Finset (Fin 2 → ℕ)) (f : UnitAddTorus (Fin 2) → ℂ) :
    trigPairFourierBlockNorm p r K f ≤ mixedSobolevNorm p r f := by
  let E := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)
  have hmp : MeasurePreserving E.symm pairCircleHaar (volume : Measure (UnitAddTorus (Fin 2))) :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm
  let G : UnitAddTorus (Fin 2) → ℝ≥0∞ := fun x => ENNReal.lqNorm 2
    (fun k => Rd.mixedWeight r k * ‖fourierBlock k f x‖ₑ)
  have hG : Measurable G := measurable_lqNorm_comp (fun k =>
    (show Continuous (fourierBlock k f) from by unfold fourierBlock; fun_prop).enorm.measurable.const_mul _) 2
  have hS : Measurable (fun w : PairCircle => ENNReal.lqNorm 2 (fun k =>
      if k ∈ K then Rd.mixedWeight r k * ‖trigPairFourierBlock f k w‖ₑ else 0)) := by
    apply measurable_lqNorm_comp
    intro k
    by_cases hk : k ∈ K
    · simpa [hk] using (continuous_trigPairFourierBlock f k).enorm.measurable.const_mul (Rd.mixedWeight r k)
    · simp [hk]
  rw [← trigSquareNorm_fourierBlock p r f,
    trigSquareNorm_eq_vectorLp p r hp _ (fun k =>
      (show Continuous (fourierBlock k f) from by unfold fourierBlock; fun_prop).measurable)]
  change eLpNorm _ (ENNReal.ofReal p) pairCircleHaar ≤ eLpNorm G (ENNReal.ofReal p) volume
  rw [← eLpNorm_comp_measurePreserving hG.aestronglyMeasurable hmp]
  apply eLpNorm_mono_eNorm hS.aestronglyMeasurable
  intro w
  simp only [eNorm_eq_self, Function.comp_apply, G]
  apply ENNReal.lqNorm_mono
  intro k
  by_cases hk : k ∈ K
  · simp [hk, trigPairFourierBlock, E]
  · simp [hk]

/-- The finite output sequence norm is exactly the manuscript's weighted
square norm of the selected actual hierarchy pieces. -/
theorem trigPairFiniteOutput_norm_eq_square (p r : ℝ) (hp : 0 < p)
    (J K : Finset (Fin 2 → ℕ)) (f : UnitAddTorus (Fin 2) → ℂ) :
    trigPairSequenceNorm p (trigPairFiniteOutput r J K f) =
      trigSquareNorm p r (fun j => if j ∈ J then
        trigTensorDifference j (∑ k ∈ K, fourierBlock k f) else 0) := by
  classical
  let E := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)
  have hmp : MeasurePreserving E.symm pairCircleHaar (volume : Measure (UnitAddTorus (Fin 2))) :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm
  let u (j : Fin 2 → ℕ) : UnitAddTorus (Fin 2) → ℂ :=
    if j ∈ J then trigTensorDifference j (∑ k ∈ K, fourierBlock k f) else 0
  have hu (j : Fin 2 → ℕ) : Measurable (u j) := by
    by_cases hj : j ∈ J
    · simp only [u, hj, if_true]
      apply Continuous.measurable
      apply trigTensorDifference_continuous
      convert continuous_finsetSum K (fun k hk => (show Continuous (fourierBlock k f) from by unfold fourierBlock; fun_prop)) using 1
      funext x
      exact Finset.sum_apply x K (fun k => fourierBlock k f)
    · simp only [u, hj, if_false]
      exact measurable_const
  let G : UnitAddTorus (Fin 2) → ℝ≥0∞ := fun x => ENNReal.lqNorm 2 (fun j => Rd.mixedWeight r j * ‖u j x‖ₑ)
  have hG : Measurable G := measurable_lqNorm_comp (fun j => (hu j).eNorm.const_mul _) 2
  have he (w : PairCircle) : ENNReal.lqNorm 2 (fun n => ‖trigPairFiniteOutput r J K f n w‖ₑ) = G (E.symm w) := by
    let Q : (Fin 2 → ℕ) → ℝ≥0∞ := fun j => Rd.mixedWeight r j * ‖u j (E.symm w)‖ₑ
    have hq (n : ℕ) : ‖trigPairFiniteOutput r J K f n w‖ₑ = Q (trigLevel2Enum n) := by
      let j := trigLevel2Enum n
      by_cases hj : j ∈ J
      · have hsum (z : PairCircle) :
            (∑ k ∈ K, trigPairTensorDifference j (trigPairFourierBlock f k)) z =
              trigTensorDifference j (∑ k ∈ K, fourierBlock k f) ![z.1, z.2] := by
          rw [Finset.sum_apply]
          simp_rw [trigPairTensorDifference_fourierBlock]
          rw [trigTensorDifference_finset_sum, Finset.sum_apply]
        change ‖(if j ∈ J then ∑ k ∈ K, ((Rd.mixedWeight r j).toReal : ℂ) •
          trigPairTensorDifference j (trigPairFourierBlock f k) else 0) w‖ₑ =
            Rd.mixedWeight r j * ‖(if j ∈ J then trigTensorDifference j
              (∑ k ∈ K, fourierBlock k f) else 0) (E.symm w)‖ₑ
        rw [if_pos hj, if_pos hj, ← Finset.smul_sum, Pi.smul_apply, eNorm_smul,
          trig_mixedWeight_scalar_enorm, hsum]
        rfl
      · simp [trigPairFiniteOutput, Q, u, hj, j]
    simp_rw [hq]
    simpa only [Q, Function.comp_def] using ENNReal.lqNorm_comp_equiv trigLevel2Enum Q
  rw [trigSquareNorm_eq_vectorLp p r hp u hu]
  change eLpNorm _ (ENNReal.ofReal p) pairCircleHaar = eLpNorm G (ENNReal.ofReal p) volume
  rw [← eLpNorm_comp_measurePreserving hG.aestronglyMeasurable hmp]
  congr 1
  funext w
  exact he w

/-- The finite set of hierarchy levels that can interact with a given
finite collection of sharp Fourier blocks. -/
noncomputable def trigFiniteAnalysisSupport (K : Finset (Fin 2 → ℕ)) : Finset (Fin 2 → ℕ) :=
  K.biUnion fun k => Fintype.piFinset (fun i => Finset.range (k i + 2))

theorem mem_trigFiniteAnalysisSupport (K : Finset (Fin 2 → ℕ)) (j : Fin 2 → ℕ) :
    j ∈ trigFiniteAnalysisSupport K ↔ ∃ k ∈ K, ∀ i, j i ≤ k i + 1 := by
  simp only [trigFiniteAnalysisSupport, Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_range]
  constructor <;> rintro ⟨k, hk, h⟩ <;> refine ⟨k, hk, fun i => ?_⟩ <;> have := h i <;> omega

/-- Outside its finite overlap support, sampling a finite sharp-block sum
vanishes exactly. -/
theorem trigTensorDifference_finset_blocks_eq_zero (K : Finset (Fin 2 → ℕ))
    (f : UnitAddTorus (Fin 2) → ℂ) (j : Fin 2 → ℕ)
    (hj : j ∉ trigFiniteAnalysisSupport K) :
    trigTensorDifference j (∑ k ∈ K, fourierBlock k f) = 0 := by
  rw [trigTensorDifference_finset_sum]
  apply Finset.sum_eq_zero
  intro k hk
  have hnot : ¬ ∀ i, j i ≤ k i + 1 := by
    intro h
    exact hj ((mem_trigFiniteAnalysisSupport K j).mpr ⟨k, hk, h⟩)
  have hh : k 0 + 2 ≤ j 0 ∨ k 1 + 2 ≤ j 1 := by
    by_contra hn
    push_neg at hn
    apply hnot
    have h0 : j 0 ≤ k 0 + 1 := by omega
    have h1 : j 1 ≤ k 1 + 1 := by omega
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hj' : ![j 0, j 1] = j := by funext i; fin_cases i <;> rfl
  have hk' : ![k 0, k 1] = k := by funext i; fin_cases i <;> rfl
  have hz := trigTensorDifference_fourierBlock_two_eq_zero (j 0) (j 1) (k 0) (k 1) hh f
  simpa only [hj', hk'] using hz

/-- All-p finite analysis for the exact trigonometric hierarchy applied to
a finite sum of sharp Fourier blocks. -/
theorem trigTensorDifference_finite_square_analysis (p r : ℝ) (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (K : Finset (Fin 2 → ℕ)) (f : UnitAddTorus (Fin 2) → ℂ),
      trigSquareNorm p r (fun j => trigTensorDifference j (∑ k ∈ K, fourierBlock k f)) ≤
        B * mixedSobolevNorm p r f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  obtain ⟨a, σ, ha, har, hσ, hs, hσp, hσ₂⟩ := samplingSquare_parameters hp hr
  obtain ⟨M, hM⟩ := exists_nat_gt (a * σ)
  obtain ⟨L, hL⟩ := exists_nat_gt (r - a)
  obtain ⟨m, hm, hpm⟩ := trig_exists_even_exponent (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  obtain ⟨B, hB, hfinite⟩ := trigPairFiniteOutput_norm_le p a σ r hp ha.le har hσ hs hσp hσ₂
    M hM.le m hm hpm L hL
  refine ⟨B, hB, ?_⟩
  intro K f
  let J := trigFiniteAnalysisSupport K
  have he : (fun j => trigTensorDifference j (∑ k ∈ K, fourierBlock k f)) =
      (fun j => if j ∈ J then trigTensorDifference j (∑ k ∈ K, fourierBlock k f) else 0) := by
    funext j
    by_cases hj : j ∈ J
    · simp [hj]
    · have hz := trigTensorDifference_finset_blocks_eq_zero K f j hj
      simp [hj, hz]
  have h := hfinite J K f
  rw [trigPairFiniteOutput_norm_eq_square p r hp0] at h
  rw [he]
  exact h.trans (mul_le_mul_right (trigPairFourierBlockNorm_le_mixedSobolevNorm p r hp0 K f) B)

/-- The finite analysis estimate in the exact form needed for approximation:
every finite Fourier-level polynomial is bounded by its own mixed norm. -/
theorem trigTensorDifference_fourierLevelPolynomial_analysis (p r : ℝ) (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (K : Finset (Fin 2 → ℕ)) (f : C(UnitAddTorus (Fin 2), ℂ)),
      trigSquareNorm p r (fun j => trigTensorDifference j (fourierLevelPolynomial K f)) ≤
        B * mixedSobolevNorm p r (fourierLevelPolynomial K f) := by
  obtain ⟨B, hB, h⟩ := trigTensorDifference_finite_square_analysis p r hp hr
  refine ⟨B, hB, ?_⟩
  intro K f
  have he : (fourierLevelPolynomial K f : UnitAddTorus (Fin 2) → ℂ) =
      ∑ k ∈ K, fourierBlock k (fourierLevelPolynomial K f) := by
    change (trigBandPolynomial K (fun _ => UnitAddTorus.mFourierCoeff f) : UnitAddTorus (Fin 2) → ℂ) = _
    exact trigBandPolynomial_eq_sum_fourierBlocks K (fun _ => UnitAddTorus.mFourierCoeff f)
  simpa only [← he] using h K (fourierLevelPolynomial K f)

end SparseGridCertificate
