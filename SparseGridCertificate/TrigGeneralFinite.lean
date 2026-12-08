import SparseGridCertificate.TrigFiniteAnalysis
import SparseGridCertificate.TrigAxisVector

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

variable {d : ℕ}

/-- Relative nonnegative sampling shift in any dimension. -/
def trigGeneralRelativeShift (j k : Fin d → ℕ) : Fin d → ℕ := fun i => k i + 1 - j i

/-- Input level corresponding to a valid relative shift. -/
def trigGeneralShiftInput (v j : Fin d → ℕ) : Fin d → ℕ := fun i => j i + v i - 1

/-- Validity excludes negative levels in every coordinate. -/
def trigGeneralShiftValid (v j : Fin d → ℕ) : Prop := ∀ i, 1 ≤ j i + v i

theorem trigGeneralShiftValid_relative (j k : Fin d → ℕ) (h : ∀ i, j i ≤ k i + 1) :
    trigGeneralShiftValid (trigGeneralRelativeShift j k) j := by
  intro i
  dsimp [trigGeneralRelativeShift]
  have := h i
  omega

theorem trigGeneralShiftInput_relative (j k : Fin d → ℕ) (h : ∀ i, j i ≤ k i + 1) :
    trigGeneralShiftInput (trigGeneralRelativeShift j k) j = k := by
  funext i
  dsimp [trigGeneralShiftInput, trigGeneralRelativeShift]
  have := h i
  omega

theorem trigGeneralRelativeShift_input (v j : Fin d → ℕ) (h : trigGeneralShiftValid v j) :
    trigGeneralRelativeShift j (trigGeneralShiftInput v j) = v := by
  funext i
  dsimp [trigGeneralRelativeShift, trigGeneralShiftInput]
  have := h i
  omega

theorem trigGeneralShiftInput_inj (v j j' : Fin d → ℕ) (hj : trigGeneralShiftValid v j)
    (hj' : trigGeneralShiftValid v j') (h : trigGeneralShiftInput v j = trigGeneralShiftInput v j') : j = j' := by
  funext i
  have h' := congrFun h i
  have ha := hj i
  have hb := hj' i
  dsimp [trigGeneralShiftInput] at h'
  omega

theorem trigGeneralShiftInput_profile (v j : Fin d → ℕ) (h : trigGeneralShiftValid v j) (i : Fin d) :
    (j i : ℤ) - trigGeneralShiftInput v j i = 1 - (v i : ℤ) := by
  have hv := h i
  dsimp [trigGeneralShiftInput]
  omega

/-- The finite shifts occurring between selected input and output levels. -/
noncomputable def trigGeneralFiniteShifts (J K : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  J.biUnion fun j => (K.filter fun k => ∀ i, j i ≤ k i + 1).image (trigGeneralRelativeShift j)

theorem trigGeneralRelativeShift_mem_finiteShifts (J K : Finset (Fin d → ℕ))
    (j k : Fin d → ℕ) (hj : j ∈ J) (hk : k ∈ K) (h : ∀ i, j i ≤ k i + 1) :
    trigGeneralRelativeShift j k ∈ trigGeneralFiniteShifts J K := by
  apply Finset.mem_biUnion.mpr
  refine ⟨j, hj, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, h⟩, rfl⟩⟩

open Classical in
/-- Exact regrouping of any finite sum satisfying two-level cancellation. -/
theorem trigGeneral_finite_sum_reindex_shifts {E : Type*} [AddCommMonoid E]
    (J K : Finset (Fin d → ℕ)) (j : Fin d → ℕ) (hj : j ∈ J)
    (F : (Fin d → ℕ) → E)
    (hzero : ∀ k ∈ K, (¬ ∀ i, j i ≤ k i + 1) → F k = 0) :
    ∑ k ∈ K, F k = ∑ v ∈ trigGeneralFiniteShifts J K,
      if trigGeneralShiftValid v j ∧ trigGeneralShiftInput v j ∈ K then F (trigGeneralShiftInput v j) else 0 := by
  classical
  apply Finset.sum_bij_ne_zero (fun k _ _ => trigGeneralRelativeShift j k)
  · intro k hk hk0
    have ho : ∀ i, j i ≤ k i + 1 := by
      by_contra hn
      exact hk0 (hzero k hk hn)
    exact trigGeneralRelativeShift_mem_finiteShifts J K j k hj hk ho
  · intro k hk hk0 l hl hl0 he
    have hk' : ∀ i, j i ≤ k i + 1 := by
      by_contra hn
      exact hk0 (hzero k hk hn)
    have hl' : ∀ i, j i ≤ l i + 1 := by
      by_contra hn
      exact hl0 (hzero l hl hn)
    calc
      k = trigGeneralShiftInput (trigGeneralRelativeShift j k) j := (trigGeneralShiftInput_relative j k hk').symm
      _ = trigGeneralShiftInput (trigGeneralRelativeShift j l) j := by rw [he]
      _ = l := trigGeneralShiftInput_relative j l hl'
  · intro v hv hv0
    have hs : trigGeneralShiftValid v j ∧ trigGeneralShiftInput v j ∈ K := by
      by_contra hn
      exact hv0 (by simp [hn])
    refine ⟨trigGeneralShiftInput v j, hs.2, ?_, trigGeneralRelativeShift_input v j hs.1⟩
    intro hF
    exact hv0 (by simp [hs, hF])
  · intro k hk hk0
    have ho : ∀ i, j i ≤ k i + 1 := by
      by_contra hn
      exact hk0 (hzero k hk hn)
    simp [trigGeneralShiftValid_relative j k ho, trigGeneralShiftInput_relative j k ho, hk]

open Classical in
/-- A fixed valid shift selects every input multi-index at most once. -/
theorem trigGeneralShift_tsum_indicator_le (v : Fin d → ℕ) (A : (Fin d → ℕ) → ℝ≥0∞) :
    ∑' j : Fin d → ℕ, (if trigGeneralShiftValid v j then A (trigGeneralShiftInput v j) else 0) ≤ ∑' k, A k := by
  let S : Set (Fin d → ℕ) := {j | trigGeneralShiftValid v j}
  have he : (fun j : Fin d → ℕ => if trigGeneralShiftValid v j then A (trigGeneralShiftInput v j) else 0) =
      S.indicator (fun j => A (trigGeneralShiftInput v j)) := by
    funext j
    by_cases h : trigGeneralShiftValid v j <;> simp [S, h]
  rw [he, ← tsum_subtype]
  apply tsum_comp_le_tsum_of_injective (f := fun j : S => trigGeneralShiftInput v j.val) _ A
  intro j j' h
  apply Subtype.ext
  exact trigGeneralShiftInput_inj v j.val j'.val j.property j'.property h

/-- The complete product shift profile is summable in arbitrary dimension. -/
theorem trigGeneral_shiftProfile_tsum_le (d : ℕ) (s L : ℝ) (hs : 0 ≤ s) :
    ∑' v : Fin d → ℕ, ∏ i, Rd.almostDiagProfile s L (1 - (v i : ℤ)) ≤
      ENNReal.almostDiagonalConst s L ^ d := by
  have hprof := Rd.tsum_almostDiagProfile_le s L hs
  have hrow (i : Fin d) : ∑' n : ℕ, Rd.almostDiagProfile s L (1 - (n : ℤ)) ≤
      ENNReal.almostDiagonalConst s L := by
    exact (tsum_comp_le_tsum_of_injective (fun n m h => by omega) _).trans hprof
  calc
    _ ≤ ∏ i : Fin d, ∑' n : ℕ, Rd.almostDiagProfile s L (1 - (n : ℤ)) :=
      Rd.tsum_prod_le_prod_tsum _
    _ ≤ ∏ _i : Fin d, ENNReal.almostDiagonalConst s L := Finset.prod_le_prod (fun i _ => hrow i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Mixed output weights and sampling growth admit a dimension-free product
profile bound. -/
theorem trigGeneral_mixedWeight_growth_profile_le (a r : ℝ) (L : ℕ) (ha : 0 ≤ a)
    (j k : Fin d → ℕ) (hjk : ∀ i, j i ≤ k i + 1) :
    Rd.mixedWeight r j *
      (∏ i, ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a)) ≤
      ((2 : ℝ≥0∞) ^ (a + L)) ^ d *
        ((∏ i, Rd.almostDiagProfile (r - a) L ((j i : ℤ) - k i)) * Rd.mixedWeight r k) := by
  have hh : (∏ i : Fin d, ENNReal.dyadicWeight r (j i) *
      ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a)) ≤
      ∏ i : Fin d, ((2 : ℝ≥0∞) ^ (a + L) * Rd.almostDiagProfile (r - a) L ((j i : ℤ) - k i) *
        ENNReal.dyadicWeight r (k i)) :=
    Finset.prod_le_prod (fun i _ => trig_weight_growth_profile_le a r L (j i) (k i) ha (hjk i))
  simpa only [Finset.prod_mul_distrib, Rd.mixedWeight, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_assoc] using hh

/-- A coordinate hierarchy difference is the one-dimensional difference
of the corresponding section. -/
theorem trigCoordinateDifference_eq_section {d : ℕ} (u : ℕ) (i : Fin d)
    (g : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    trigCoordinateDifference u i g x = trigDifference u (fun z => g (Function.update x i z)) (x i) := by
  by_cases hu : u = 0
  · simp [trigCoordinateDifference, trigDifference, trigCoordinate, hu]
  · simp [trigCoordinateDifference, trigDifference, trigCoordinate, hu]

/-- A trigonometric hierarchy difference in one axis preserves a sharp
Fourier band in every distinct axis. -/
theorem TorusHasAxisBand.trigCoordinateDifference {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {k : ℕ} (u : ℕ) {g : UnitAddTorus (Fin d) → ℂ} (hg : TorusHasAxisBand j k g) :
    TorusHasAxisBand j k (trigCoordinateDifference u i g) := by
  intro x
  let F : UnitAddCircle × UnitAddCircle → ℂ := fun w =>
    g (Function.update (Function.update x i w.1) j w.2)
  have hband (t : UnitAddCircle) : ∃ c : ℤ → ℂ, ∀ z, F (t, z) =
      ∑ n ∈ frequencyBand k, c n * AddCircle.fourier n z := by
    obtain ⟨c, hc⟩ := hg (Function.update x i t)
    refine ⟨c, fun z => ?_⟩
    simpa only [F, circleBandPolynomial] using hc (fun _ => z)
  obtain ⟨c, hc⟩ := trigDifference_first_preserves_second_band u k F hband (x i)
  refine ⟨c, fun z => ?_⟩
  rw [trigCoordinateDifference_eq_section]
  have hi : Function.update x j (z 0) i = x i := Function.update_of_ne hij _ _
  rw [hi]
  have he : (fun t => g (Function.update (Function.update x j (z 0)) i t)) =
      (fun t => F (t, z 0)) := by
    funext t
    dsimp [F]
    rw [Function.update_comm hij]
  rw [he, hc (z 0)]
  rfl

/-- Applying any list of distinct other-axis hierarchy differences preserves
an existing sharp band. -/
theorem TorusHasAxisBand.trigCoordinateDifferenceList {d : ℕ} {j : Fin d} {k : ℕ}
    (is : List (Fin d)) (hnot : j ∉ is) (u : Fin d → ℕ)
    {g : UnitAddTorus (Fin d) → ℂ} (hg : TorusHasAxisBand j k g) :
    TorusHasAxisBand j k (is.foldl (fun h i => SparseGridCertificate.trigCoordinateDifference (u i) i h) g) := by
  induction is generalizing g with
  | nil => exact hg
  | cons i is ih =>
    simp only [List.foldl_cons]
    apply ih (fun h => hnot (List.mem_cons_of_mem _ h))
    apply hg.trigCoordinateDifference
    intro h
    apply hnot
    exact List.mem_cons.mpr (Or.inl h.symm)

/-- Scaling preserves any sharp band. -/
theorem TorusHasAxisBand.const_smul {d : ℕ} {i : Fin d} {k : ℕ}
    {g : UnitAddTorus (Fin d) → ℂ} (hg : TorusHasAxisBand i k g) (z : ℂ) :
    TorusHasAxisBand i k (z • g) := by
  intro x
  obtain ⟨c, hc⟩ := hg x
  refine ⟨fun n => z * c n, fun t => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hc t, circleBandPolynomial, Finset.mul_sum, mul_assoc]

/-- The nonnegative dyadic growth factor for one output/input level pair. -/
noncomputable def trigGeneralGrowth (a : ℝ) (j k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ a)

theorem trigGeneralGrowth_ne_top (a : ℝ) (j k : ℕ) : trigGeneralGrowth a j k ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- The product of per-axis growth factors along a finite axis list. -/
noncomputable def trigAxisListGrowth {d : ℕ} (a : ℝ) (is : List (Fin d))
    (j k : Fin d → ℕ) : ℝ≥0∞ := (is.map fun i => trigGeneralGrowth a (j i) (k i)).prod

theorem trigAxisListGrowth_ne_top {d : ℕ} (a : ℝ) (is : List (Fin d)) (j k : Fin d → ℕ) :
    trigAxisListGrowth a is j k ≠ ∞ := by
  induction is with
  | nil => simp [trigAxisListGrowth]
  | cons i is ih =>
    simpa [trigAxisListGrowth] using ENNReal.mul_ne_top (trigGeneralGrowth_ne_top a (j i) (k i)) ih

/-- Lp(ℓ²) norm for a countable family on a finite-dimensional torus. -/
noncomputable def trigTorusFamilyNorm {d : ℕ} (p : ℝ)
    (f : ℕ → UnitAddTorus (Fin d) → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => ENNReal.lqNorm 2 (fun n => ‖f n x‖ₑ)) (ENNReal.ofReal p) volume

/-- Weighted Lp(ℓ²) norm for a countable family on the torus. -/
noncomputable def trigTorusWeightedFamilyNorm {d : ℕ} (p : ℝ) (w : ℕ → ℝ≥0∞)
    (f : ℕ → UnitAddTorus (Fin d) → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => ENNReal.lqNorm 2 (fun n => w n * ‖f n x‖ₑ)) (ENNReal.ofReal p) volume

/-- A finite nonnegative component weight may be implemented by multiplying
the corresponding complex-valued function. -/
theorem trigTorusFamilyNorm_smul_eq_weighted {d : ℕ} (p : ℝ) (w : ℕ → ℝ≥0∞)
    (hw : ∀ n, w n ≠ ∞) (f : ℕ → UnitAddTorus (Fin d) → ℂ) :
    trigTorusFamilyNorm p (fun n => (w n).toReal • f n) = trigTorusWeightedFamilyNorm p w f := by
  unfold trigTorusFamilyNorm trigTorusWeightedFamilyNorm
  congr 1
  funext x
  congr 1
  funext n
  dsimp only
  rw [Pi.smul_apply, eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hw n)]

/-- The input/output statement supplied by the one-axis vector estimate. -/
def TrigAxisVectorBound {d : ℕ} (p a : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ (i : Fin d) (j k : ℕ → ℕ) (f : ℕ → UnitAddTorus (Fin d) → ℂ),
    (∀ n, Continuous (f n)) → (∀ n, TorusHasAxisBand i (k n) (f n)) →
    trigTorusFamilyNorm p (fun n => trigCoordinateDifference (j n) i (f n)) ≤
      B * trigTorusWeightedFamilyNorm p (fun n => trigGeneralGrowth a (j n) (k n)) f

/-- Apply the exact trigonometric hierarchy differences in a given axis list. -/
noncomputable def trigAxisListDifference {d : ℕ} (is : List (Fin d)) (j : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  is.foldl (fun g i => trigCoordinateDifference (j i) i g) f

/-- Absorb a finite component weight into a weighted family norm. -/
theorem trigTorusWeightedFamilyNorm_smul {d : ℕ} (p : ℝ) (v w : ℕ → ℝ≥0∞)
    (hw : ∀ n, w n ≠ ∞) (f : ℕ → UnitAddTorus (Fin d) → ℂ) :
    trigTorusWeightedFamilyNorm p v (fun n => (w n).toReal • f n) =
      trigTorusWeightedFamilyNorm p (fun n => v n * w n) f := by
  unfold trigTorusWeightedFamilyNorm
  congr 1
  funext x
  congr 1
  funext n
  dsimp only
  rw [Pi.smul_apply, eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hw n), mul_assoc]

/-- The tensor estimate obtained by applying the axis bound once per distinct axis. -/
theorem trigAxisList_vector_bound {d : ℕ} (p a : ℝ) (B : ℝ≥0∞)
    (haxis : TrigAxisVectorBound (d := d) p a B)
    (is : List (Fin d)) (huniq : is.Nodup)
    (j k : ℕ → Fin d → ℕ) (f : ℕ → UnitAddTorus (Fin d) → ℂ)
    (hf : ∀ n, Continuous (f n))
    (hband : ∀ n i, i ∈ is → TorusHasAxisBand i (k n i) (f n)) :
    trigTorusFamilyNorm p (fun n => trigAxisListDifference is (j n) (f n)) ≤
      B ^ is.length * trigTorusWeightedFamilyNorm p
        (fun n => trigAxisListGrowth a is (j n) (k n)) f := by
  induction is generalizing f with
  | nil =>
    simp [trigAxisListDifference, trigAxisListGrowth, trigTorusFamilyNorm,
      trigTorusWeightedFamilyNorm]
  | cons i is ih =>
    have hnodup := List.nodup_cons.mp huniq
    let g : ℕ → UnitAddTorus (Fin d) → ℂ :=
      fun n => trigCoordinateDifference (j n i) i (f n)
    let w : ℕ → ℝ≥0∞ := fun n => trigAxisListGrowth a is (j n) (k n)
    have hw : ∀ n, w n ≠ ∞ := fun n => trigAxisListGrowth_ne_top a is (j n) (k n)
    have hg : ∀ n, Continuous (g n) := fun n =>
      trigCoordinateDifference_continuous (j n i) i (f n) (hf n)
    have hgb : ∀ n l, l ∈ is → TorusHasAxisBand l (k n l) (g n) := by
      intro n l hl
      exact (hband n l (List.mem_cons_of_mem i hl)).trigCoordinateDifference
        (fun (h : i = l) => hnodup.1 (h.symm ▸ hl)) _
    have ht := ih hnodup.2 g hg hgb
    have hs : ∀ n, Continuous ((w n).toReal • f n) := fun n => (hf n).const_smul _
    have hsb : ∀ n, TorusHasAxisBand i (k n i) ((w n).toReal • f n) := by
      intro n
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact (hband n i (List.mem_cons_self ..)).const_smul _
    have hb := haxis i (fun n => j n i) (fun n => k n i)
      (fun n => (w n).toReal • f n) hs hsb
    have heq : (fun n => trigCoordinateDifference (j n i) i ((w n).toReal • f n)) =
        (fun n => (w n).toReal • g n) := by
      funext n
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), trigCoordinateDifference_smul, g]
    rw [heq, trigTorusFamilyNorm_smul_eq_weighted p w hw,
      trigTorusWeightedFamilyNorm_smul p _ w hw] at hb
    have ht' : trigTorusFamilyNorm p (fun n => trigAxisListDifference (i :: is) (j n) (f n)) ≤
        B ^ is.length * trigTorusWeightedFamilyNorm p w g := by
      simpa [trigAxisListDifference, g, w] using ht
    calc
      _ ≤ B ^ is.length * trigTorusWeightedFamilyNorm p w g := ht'
      _ ≤ B ^ is.length * (B * trigTorusWeightedFamilyNorm p
          (fun n => trigGeneralGrowth a (j n i) (k n i) * w n) f) :=
        mul_le_mul_right hb _
      _ = _ := by simp [trigAxisListGrowth, w, pow_succ, mul_assoc, mul_comm, mul_left_comm]

/-- Tensorizing the uniform coordinate estimate gives the exact product growth. -/
theorem trigTensorDifference_vector_bound {d : ℕ} (p a : ℝ) (B : ℝ≥0∞)
    (haxis : TrigAxisVectorBound (d := d) p a B)
    (j k : ℕ → Fin d → ℕ) (f : ℕ → UnitAddTorus (Fin d) → ℂ)
    (hf : ∀ n, Continuous (f n))
    (hband : ∀ n i, TorusHasAxisBand i (k n i) (f n)) :
    trigTorusFamilyNorm p (fun n => trigTensorDifference (j n) (f n)) ≤
      B ^ d * trigTorusWeightedFamilyNorm p
        (fun n => ∏ i, trigGeneralGrowth a (j n i) (k n i)) f := by
  have h := trigAxisList_vector_bound p a B haxis (List.ofFn fun i : Fin d => i)
    (List.nodup_ofFn_ofInjective (fun _ _ h => h)) j k f hf (fun n i _ => hband n i)
  simpa [trigTensorDifference, trigAxisListDifference, trigAxisListGrowth,
    List.map_ofFn, List.prod_ofFn] using h

/-- The all-dimensional coordinate estimate, in the tensorization interface. -/
theorem exists_trigAxisVectorBound (p a σ : ℝ) (hp : 1 < p) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (hσ : 1 < σ) (hs : 1 < a * σ)
    (hσp : σ < p) (hσ₂ : σ < 2) (M : ℕ) (hM : a * σ ≤ M)
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ d : ℕ, TrigAxisVectorBound (d := d + 1) p a B := by
  obtain ⟨B, hB, h⟩ := exists_trigCoordinateDifference_vector_le p a σ hp ha hσ hs hσp hσ₂ M hM m hm hpm
  refine ⟨B, hB, ?_⟩
  intro d i j k f hf hband
  simpa [trigTorusFamilyNorm, trigTorusWeightedFamilyNorm, trigGeneralGrowth] using
    h i j k f hf hband

/-- A sufficiently fine coordinate difference annihilates an axis band. -/
theorem TorusHasAxisBand.trigCoordinateDifference_eq_zero {d : ℕ} {i : Fin d}
    {k u : ℕ} {g : UnitAddTorus (Fin d) → ℂ} (hg : TorusHasAxisBand i k g)
    (hku : k + 2 ≤ u) : SparseGridCertificate.trigCoordinateDifference u i g = 0 := by
  funext x
  rw [trigCoordinateDifference_eq_section]
  obtain ⟨c, hc⟩ := hg x
  have he : (fun z => g (Function.update x i z)) =
      ∑ n ∈ frequencyBand k, c n • (AddCircle.fourier n : UnitAddCircle → ℂ) := by
    funext z
    simpa [circleBandPolynomial, smul_eq_mul] using hc (fun _ => z)
  rw [he, trigDifference_frequencyBand_eq_zero u k c hku]
  rfl

@[simp] theorem trigCoordinateDifference_zero {d : ℕ} (u : ℕ) (i : Fin d) :
    trigCoordinateDifference u i (0 : UnitAddTorus (Fin d) → ℂ) = 0 := by
  have h := trigCoordinateDifference_smul u i 0 (0 : UnitAddTorus (Fin d) → ℂ)
  simpa using h

theorem trigAxisListDifference_zero {d : ℕ} (is : List (Fin d)) (u : Fin d → ℕ) :
    trigAxisListDifference is u (0 : UnitAddTorus (Fin d) → ℂ) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => simpa [trigAxisListDifference] using ih

/-- An axis list kills a band once it visits an adequately fine coordinate. -/
theorem trigAxisListDifference_eq_zero_of_band {d : ℕ} (is : List (Fin d))
    (u : Fin d → ℕ) {i : Fin d} {k : ℕ} {g : UnitAddTorus (Fin d) → ℂ}
    (hi : i ∈ is) (hg : TorusHasAxisBand i k g) (hku : k + 2 ≤ u i) :
    trigAxisListDifference is u g = 0 := by
  induction is generalizing g with
  | nil => simp at hi
  | cons j is ih =>
    simp only [trigAxisListDifference, List.foldl_cons]
    by_cases h : j = i
    · subst j
      rw [hg.trigCoordinateDifference_eq_zero hku]
      exact trigAxisListDifference_zero is u
    · have hmem : i ∈ is := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      exact ih hmem (hg.trigCoordinateDifference h _)

/-- A tensor difference vanishes if one frequency band is two levels coarser. -/
theorem trigTensorDifference_fourierBlock_eq_zero {d : ℕ} (j k : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (h : ¬ ∀ i, j i ≤ k i + 1) :
    trigTensorDifference j (fourierBlock k f) = 0 := by
  push_neg at h
  obtain ⟨i, hi⟩ := h
  change trigAxisListDifference (List.ofFn fun i : Fin d => i) j (fourierBlock k f) = 0
  apply trigAxisListDifference_eq_zero_of_band _ _ (i := i) (k := k i)
  · simp
  · exact torusHasAxisBand_fourierBlock k f i
  · omega

/-- Enumeration of the level lattice in positive dimension. -/
noncomputable def trigGeneralLevelEnum (d : ℕ) : ℕ ≃ (Fin (d + 1) → ℕ) :=
  nonempty_equiv_of_countable.some

def trigGeneralShiftSelected {d : ℕ} (J K : Finset (Fin d → ℕ)) (v j : Fin d → ℕ) : Prop :=
  j ∈ J ∧ trigGeneralShiftValid v j ∧ trigGeneralShiftInput v j ∈ K

open Classical in
/-- The weighted sequence on a fixed relative shift is bounded by the
original block sequence times that shift's geometric profile. -/
theorem trigGeneralShift_weighted_lqNorm_le {d : ℕ} (a r : ℝ) (L : ℕ) (ha : 0 ≤ a)
    (J K : Finset (Fin (d + 1) → ℕ)) (v : Fin (d + 1) → ℕ) (G : (Fin (d + 1) → ℕ) → ℝ≥0∞) :
    ENNReal.lqNorm 2 (fun n =>
      let j := trigGeneralLevelEnum d n
      let k := trigGeneralShiftInput v j
      if trigGeneralShiftSelected J K v j then
        Rd.mixedWeight r j *
          ((∏ i, ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a)) * G k)
      else 0) ≤
      (((2 : ℝ≥0∞) ^ (a + L)) ^ (d + 1) *
        (∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ)))) *
        ENNReal.lqNorm 2 (fun k => if k ∈ K then Rd.mixedWeight r k * G k else 0) := by
  let C : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (a + L)) ^ (d + 1) *
    (∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ)))
  let A : (Fin (d + 1) → ℕ) → ℝ≥0∞ := fun k => if k ∈ K then Rd.mixedWeight r k * G k else 0
  let U : ℕ → ℝ≥0∞ := fun n =>
    let j := trigGeneralLevelEnum d n
    if trigGeneralShiftValid v j then A (trigGeneralShiftInput v j) else 0
  have hpoint (n : ℕ) :
      (let j := trigGeneralLevelEnum d n
       let k := trigGeneralShiftInput v j
       if trigGeneralShiftSelected J K v j then
         Rd.mixedWeight r j * ((∏ i, ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a)) * G k)
       else 0) ≤ C * U n := by
    let j := trigGeneralLevelEnum d n
    let k := trigGeneralShiftInput v j
    change (if trigGeneralShiftSelected J K v j then
      Rd.mixedWeight r j * ((∏ i, ENNReal.ofReal (((2 : ℝ) ^ (k i - j i)) ^ a)) * G k)
      else 0) ≤ C * (if trigGeneralShiftValid v j then A k else 0)
    by_cases hsel : trigGeneralShiftSelected J K v j
    · have hvalid : trigGeneralShiftValid v j := hsel.2.1
      have hk : k ∈ K := hsel.2.2
      have hoverlap : ∀ i, j i ≤ k i + 1 := by
        intro i
        have hv := hvalid i
        dsimp [k, trigGeneralShiftInput]
        omega
      have hh := trigGeneral_mixedWeight_growth_profile_le a r L ha j k hoverlap
      have hprof : (∏ i, Rd.almostDiagProfile (r - a) L ((j i : ℤ) - k i)) =
          ∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [trigGeneralShiftInput_profile v j hvalid i]
      rw [hprof] at hh
      rw [if_pos hsel, if_pos hvalid]
      simp only [A, hk, if_true]
      simpa only [C, mul_assoc] using mul_le_mul_left hh (G k)
    · simp [hsel]
  have hsum : ∑' n, U n ^ 2 ≤ ∑' k, A k ^ 2 := by
    have he := (trigGeneralLevelEnum d).tsum_eq (fun j => if trigGeneralShiftValid v j then A (trigGeneralShiftInput v j) ^ 2 else 0)
    have he' : (∑' n, U n ^ 2) =
        ∑' j : Fin (d + 1) → ℕ, (if trigGeneralShiftValid v j then A (trigGeneralShiftInput v j) ^ 2 else 0) := by
      simpa [U, ite_pow] using he
    rw [he']
    exact trigGeneralShift_tsum_indicator_le v (fun k => A k ^ 2)
  have hlq : ENNReal.lqNorm 2 U ≤ ENNReal.lqNorm 2 A := by
    simp only [ENNReal.lqNorm_eq_tsum (q := 2) (by norm_num) (by simp), ENNReal.toReal_ofNat,
      one_div, ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow hsum (by norm_num)
  calc
    _ ≤ ENNReal.lqNorm 2 (fun n => C * U n) := ENNReal.lqNorm_mono hpoint
    _ = C * ENNReal.lqNorm 2 U := ENNReal.lqNorm_const_mul C U
    _ ≤ _ := mul_le_mul_right hlq C


open Classical in
noncomputable def trigGeneralShiftFamily {d : ℕ} (r : ℝ)
    (J K : Finset (Fin (d + 1) → ℕ)) (f : UnitAddTorus (Fin (d + 1)) → ℂ)
    (v : Fin (d + 1) → ℕ) (n : ℕ) : UnitAddTorus (Fin (d + 1)) → ℂ :=
  let j := trigGeneralLevelEnum d n
  if trigGeneralShiftSelected J K v j then
    ((Rd.mixedWeight r j).toReal : ℂ) • fourierBlock (trigGeneralShiftInput v j) f
  else 0

theorem trigGeneral_mixedWeight_scalar_enorm {d : ℕ} (r : ℝ) (j : Fin d → ℕ) :
    ‖((Rd.mixedWeight r j).toReal : ℂ)‖ₑ = Rd.mixedWeight r j := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Rd.mixedWeight_ne_top r j)]

theorem continuous_trigGeneralShiftFamily {d : ℕ} (r : ℝ)
    (J K : Finset (Fin (d + 1) → ℕ)) (f : UnitAddTorus (Fin (d + 1)) → ℂ)
    (v : Fin (d + 1) → ℕ) (n : ℕ) : Continuous (trigGeneralShiftFamily r J K f v n) := by
  classical
  unfold trigGeneralShiftFamily
  dsimp only
  split_ifs
  · apply continuous_const.smul
    unfold fourierBlock
    fun_prop
  · exact continuous_const

theorem trigGeneralShiftFamily_band {d : ℕ} (r : ℝ)
    (J K : Finset (Fin (d + 1) → ℕ)) (f : UnitAddTorus (Fin (d + 1)) → ℂ)
    (v : Fin (d + 1) → ℕ) (n : ℕ) (i : Fin (d + 1)) :
    TorusHasAxisBand i (trigGeneralShiftInput v (trigGeneralLevelEnum d n) i)
      (trigGeneralShiftFamily r J K f v n) := by
  classical
  by_cases h : trigGeneralShiftSelected J K v (trigGeneralLevelEnum d n)
  · simp only [trigGeneralShiftFamily, h, if_true]
    exact (torusHasAxisBand_fourierBlock _ f i).const_smul _
  · simp only [trigGeneralShiftFamily, h, if_false]
    intro x
    exact ⟨0, by simp [circleBandPolynomial]⟩

noncomputable def trigGeneralShiftTensorFamily {d : ℕ} (r : ℝ)
    (J K : Finset (Fin (d + 1) → ℕ)) (f : UnitAddTorus (Fin (d + 1)) → ℂ)
    (v : Fin (d + 1) → ℕ) (n : ℕ) : UnitAddTorus (Fin (d + 1)) → ℂ :=
  trigTensorDifference (trigGeneralLevelEnum d n) (trigGeneralShiftFamily r J K f v n)

noncomputable def trigGeneralFourierBlockNorm {d : ℕ} (p r : ℝ)
    (K : Finset (Fin d → ℕ)) (f : UnitAddTorus (Fin d) → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => ENNReal.lqNorm 2 (fun k =>
    if k ∈ K then Rd.mixedWeight r k * ‖fourierBlock k f x‖ₑ else 0))
      (ENNReal.ofReal p) volume

/-- One complete shifted family is controlled by its geometric shift profile. -/
theorem trigGeneralShiftTensorNorm_le {d : ℕ} (p a r : ℝ) (ha : 0 ≤ a)
    [Fact (1 ≤ ENNReal.ofReal p)] (L : ℕ) (B : ℝ≥0∞)
    (haxis : TrigAxisVectorBound (d := d + 1) p a B)
    (J K : Finset (Fin (d + 1) → ℕ)) (f : UnitAddTorus (Fin (d + 1)) → ℂ)
    (v : Fin (d + 1) → ℕ) :
    trigTorusFamilyNorm p (trigGeneralShiftTensorFamily r J K f v) ≤
      (B ^ (d + 1) * ((2 : ℝ≥0∞) ^ (a + L)) ^ (d + 1)) *
        ((∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ))) *
          trigGeneralFourierBlockNorm p r K f) := by
  let j := trigGeneralLevelEnum d
  let k : ℕ → Fin (d + 1) → ℕ := fun n => trigGeneralShiftInput v (j n)
  let F := trigGeneralShiftFamily r J K f v
  let C : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (a + L)) ^ (d + 1) *
    (∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ)))
  let S : UnitAddTorus (Fin (d + 1)) → ℝ≥0∞ := fun x => ENNReal.lqNorm 2
    (fun n => (∏ i, trigGeneralGrowth a (j n i) (k n i)) * ‖F n x‖ₑ)
  let T : UnitAddTorus (Fin (d + 1)) → ℝ≥0∞ := fun x => ENNReal.lqNorm 2
    (fun k => if k ∈ K then Rd.mixedWeight r k * ‖fourierBlock k f x‖ₑ else 0)
  have hS : AEStronglyMeasurable S volume := by
    apply Measurable.aestronglyMeasurable
    apply measurable_lqNorm_comp
    intro n
    exact ((continuous_trigGeneralShiftFamily r J K f v n).enorm.measurable.const_mul _)
  have hpoint (x : UnitAddTorus (Fin (d + 1))) : S x ≤ C * T x := by
    have hh := trigGeneralShift_weighted_lqNorm_le a r L ha J K v (fun k => ‖fourierBlock k f x‖ₑ)
    change S x ≤ C * T x
    apply le_trans _ hh
    apply ENNReal.lqNorm_mono
    intro n
    by_cases hsel : trigGeneralShiftSelected J K v (j n)
    · simp only [F, trigGeneralShiftFamily, hsel, if_true, Pi.smul_apply, eNorm_smul,
        trigGeneral_mixedWeight_scalar_enorm, trigGeneralGrowth, j, k]
      simp only [mul_assoc, mul_left_comm, mul_comm]
      exact le_rfl
    · simp [F, trigGeneralShiftFamily, hsel, j]
  have hnorm : eLpNorm S (ENNReal.ofReal p) volume ≤ C * trigGeneralFourierBlockNorm p r K f := by
    calc
      _ ≤ eLpNorm (fun x => C * T x) _ _ := by
        apply eLpNorm_mono_eNorm hS
        intro x
        simpa only [eNorm_eq_self] using hpoint x
      _ = _ := eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)
  have hv := trigTensorDifference_vector_bound p a B haxis j k F
    (continuous_trigGeneralShiftFamily r J K f v) (trigGeneralShiftFamily_band r J K f v)
  change trigTorusFamilyNorm p (trigGeneralShiftTensorFamily r J K f v) ≤
    (B ^ (d + 1) * ((2 : ℝ≥0∞) ^ (a + L)) ^ (d + 1)) *
      ((∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ))) * trigGeneralFourierBlockNorm p r K f)
  calc
    _ ≤ B ^ (d + 1) * eLpNorm S (ENNReal.ofReal p) volume := hv
    _ ≤ B ^ (d + 1) * (C * trigGeneralFourierBlockNorm p r K f) := mul_le_mul_right hnorm _
    _ = _ := by dsimp [C]; ac_rfl

theorem measurable_trigTorusFamilySquare {d : ℕ} (u : ℕ → UnitAddTorus (Fin d) → ℂ) (hu : ∀ i, Continuous (u i)) :
    Measurable (fun w => ENNReal.lqNorm 2 (fun i => ‖u i w‖ₑ)) :=
  measurable_lqNorm_comp (fun i => (hu i).enorm.measurable) 2

/-- Minkowski's inequality in the genuine mixed Lp(ℓ²) norm. -/
theorem trigTorusFamilyNorm_add_le {d : ℕ} (p : ℝ) (hp : 1 ≤ p)
    (u v : ℕ → UnitAddTorus (Fin d) → ℂ) (hu : ∀ i, Continuous (u i)) (hv : ∀ i, Continuous (v i)) :
    trigTorusFamilyNorm p (fun i => u i + v i) ≤ trigTorusFamilyNorm p u + trigTorusFamilyNorm p v := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp
  let U : UnitAddTorus (Fin d) → ℝ≥0∞ := fun w => ENNReal.lqNorm 2 (fun i => ‖u i w‖ₑ)
  let V : UnitAddTorus (Fin d) → ℝ≥0∞ := fun w => ENNReal.lqNorm 2 (fun i => ‖v i w‖ₑ)
  let W : UnitAddTorus (Fin d) → ℝ≥0∞ := fun w => ENNReal.lqNorm 2 (fun i => ‖(u i + v i) w‖ₑ)
  have hW : AEStronglyMeasurable W volume :=
    (measurable_trigTorusFamilySquare (fun i => u i + v i) (fun i => (hu i).add (hv i))).aestronglyMeasurable
  have hw (w : UnitAddTorus (Fin d)) : W w ≤ U w + V w := by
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
theorem trigTorusFamilyNorm_finset_sum_le {ι : Type*} {d : ℕ} (p : ℝ) (hp : 1 ≤ p)
    (s : Finset ι) (u : ι → ℕ → UnitAddTorus (Fin d) → ℂ)
    (hu : ∀ i ∈ s, ∀ n, Continuous (u i n)) :
    trigTorusFamilyNorm p (fun n => ∑ i ∈ s, u i n) ≤
      ∑ i ∈ s, trigTorusFamilyNorm p (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trigTorusFamilyNorm]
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
      _ ≤ trigTorusFamilyNorm p (u i) + trigTorusFamilyNorm p (fun n => ∑ k ∈ s, u k n) :=
        trigTorusFamilyNorm_add_le p hp _ _ hi' hscont
      _ ≤ _ := by
        apply add_le_add_right
        exact ih hs'


open Classical in
/-- The selected shift family is the corresponding weighted tensor
hierarchy piece. -/
theorem trigGeneralShiftTensorFamily_apply {d : ℕ} (r : ℝ) (J K : Finset (Fin (d + 1) → ℕ))
    (f : UnitAddTorus (Fin (d + 1)) → ℂ) (v : Fin (d + 1) → ℕ) (n : ℕ) :
    trigGeneralShiftTensorFamily r J K f v n =
      if trigGeneralShiftSelected J K v (trigGeneralLevelEnum d n) then
        ((Rd.mixedWeight r (trigGeneralLevelEnum d n)).toReal : ℂ) •
          trigTensorDifference (trigGeneralLevelEnum d n)
            (fourierBlock (trigGeneralShiftInput v (trigGeneralLevelEnum d n)) f)
      else 0 := by
  unfold trigGeneralShiftTensorFamily trigGeneralShiftFamily
  dsimp only
  by_cases h : trigGeneralShiftSelected J K v (trigGeneralLevelEnum d n)
  · rw [if_pos h, if_pos h]
    exact trigTensorDifference_smul _ _ _
  · rw [if_neg h, if_neg h]
    exact trigAxisListDifference_zero _ _

open Classical in
/-- The finitely selected output hierarchy pieces, expressed as the sum of
weighted sharp-block contributions. -/
noncomputable def trigGeneralFiniteOutput {d : ℕ} (r : ℝ) (J K : Finset (Fin (d + 1) → ℕ))
    (f : UnitAddTorus (Fin (d + 1)) → ℂ) (n : ℕ) : UnitAddTorus (Fin (d + 1)) → ℂ :=
  let j := trigGeneralLevelEnum d n
  if j ∈ J then ∑ k ∈ K, ((Rd.mixedWeight r j).toReal : ℂ) •
    trigTensorDifference j (fourierBlock k f) else 0

/-- The actual weighted finite output is exactly the finite sum of its
relative-shift families. -/
theorem trigGeneralFiniteOutput_eq_shift_sum (r : ℝ) (J K : Finset (Fin (d + 1) → ℕ))
    (f : UnitAddTorus (Fin (d + 1)) → ℂ) :
    trigGeneralFiniteOutput r J K f = ∑ v ∈ trigGeneralFiniteShifts J K, trigGeneralShiftTensorFamily r J K f v := by
  classical
  funext n
  let j := trigGeneralLevelEnum d n
  rw [Finset.sum_apply]
  change (if j ∈ J then ∑ k ∈ K, ((Rd.mixedWeight r j).toReal : ℂ) •
    trigTensorDifference j (fourierBlock k f) else 0) =
      ∑ v ∈ trigGeneralFiniteShifts J K, trigGeneralShiftTensorFamily r J K f v n
  by_cases hj : j ∈ J
  · have hzero : ∀ k ∈ K, (¬ ∀ i, j i ≤ k i + 1) →
        ((Rd.mixedWeight r j).toReal : ℂ) • trigTensorDifference j (fourierBlock k f) = 0 := by
      intro k hk hnot
      rw [trigTensorDifference_fourierBlock_eq_zero j k f hnot, smul_zero]
    have he := trigGeneral_finite_sum_reindex_shifts J K j hj
      (fun k => ((Rd.mixedWeight r j).toReal : ℂ) • trigTensorDifference j (fourierBlock k f)) hzero
    rw [if_pos hj, he]
    apply Finset.sum_congr rfl
    intro v hv
    rw [trigGeneralShiftTensorFamily_apply]
    simp [trigGeneralShiftSelected, hj, j]
  · rw [if_neg hj]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    rw [trigGeneralShiftTensorFamily_apply]
    simp [trigGeneralShiftSelected, hj, j]

set_option maxHeartbeats 1000000 in
/-- The weighted finite sampling output is bounded uniformly in both finite
level sets by the weighted sharp Fourier block norm. -/
theorem trigGeneralFiniteOutput_norm_le {d : ℕ} (p a σ r : ℝ) (hp : 1 < p) (ha : 0 ≤ a) (har : a < r)
    [Fact (1 ≤ ENNReal.ofReal p)] (hσ : 1 < σ) (hs : 1 < a * σ)
    (hσp : σ < p) (hσ₂ : σ < 2) (M : ℕ) (hM : a * σ ≤ M)
    (m : ℕ) (hm : 1 ≤ m) (hpm : ENNReal.ofReal p ≤ (2 * m : ℕ))
    (L : ℕ) (hL : r - a < L) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (J K : Finset (Fin (d + 1) → ℕ)) (f : UnitAddTorus (Fin (d + 1)) → ℂ),
      trigTorusFamilyNorm p (trigGeneralFiniteOutput r J K f) ≤ B * trigGeneralFourierBlockNorm p r K f := by
  obtain ⟨B, hB, haxis⟩ := exists_trigAxisVectorBound p a σ hp ha hσ hs hσp hσ₂ M hM m hm hpm
  have hshift := trigGeneralShiftTensorNorm_le (d := d) p a r ha L B (haxis d)
  let B := B ^ (d + 1)
  have hB : B ≠ ∞ := ENNReal.pow_ne_top hB
  let D : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (a + L)) ^ (d + 1)
  let C : ℝ≥0∞ := ENNReal.almostDiagonalConst (r - a) L
  have hD : D ≠ ∞ := ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top)
  have hC : C ≠ ∞ := ENNReal.almostDiagonalConst_ne_top (sub_pos.mpr har) hL
  refine ⟨(B * D) * C ^ (d + 1), ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hD) (ENNReal.pow_ne_top hC), ?_⟩
  intro J K f
  let S := trigGeneralFiniteShifts J K
  let N := trigGeneralFourierBlockNorm p r K f
  have hcont (v : Fin (d + 1) → ℕ) (n : ℕ) : Continuous (trigGeneralShiftTensorFamily r J K f v n) :=
    trigTensorDifference_continuous _ _ (continuous_trigGeneralShiftFamily r J K f v n)
  have hsum : ∑ v ∈ S, (∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ))) ≤ C ^ (d + 1) := by
    exact (sum_le_tsum S).trans (trigGeneral_shiftProfile_tsum_le (d + 1) (r - a) L (sub_nonneg.mpr har.le))
  rw [trigGeneralFiniteOutput_eq_shift_sum]
  have he : (∑ v ∈ S, trigGeneralShiftTensorFamily r J K f v) =
      fun n => ∑ v ∈ S, trigGeneralShiftTensorFamily r J K f v n := by
    funext n
    exact Finset.sum_apply n S _
  rw [he]
  calc
    _ ≤ ∑ v ∈ S, trigTorusFamilyNorm p (trigGeneralShiftTensorFamily r J K f v) :=
      trigTorusFamilyNorm_finset_sum_le p hp.le S _ (fun v hv n => hcont v n)
    _ ≤ ∑ v ∈ S, (B * D) *
        ((∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ))) * N) :=
      Finset.sum_le_sum (fun v hv => hshift J K f v)
    _ = (B * D) * ((∑ v ∈ S, ∏ i, Rd.almostDiagProfile (r - a) L (1 - (v i : ℤ))) * N) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (B * D) * (C ^ (d + 1) * N) := mul_le_mul_right (mul_le_mul_left hsum N) _
    _ = _ := by dsimp only [N]; simp only [mul_assoc]


/-- Selecting finitely many sharp blocks cannot increase the Sobolev square norm. -/
theorem trigGeneralFourierBlockNorm_le_mixedSobolevNorm {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (K : Finset (Fin d → ℕ)) (f : UnitAddTorus (Fin d) → ℂ) :
    trigGeneralFourierBlockNorm p r K f ≤ mixedSobolevNorm p r f := by
  let G : UnitAddTorus (Fin d) → ℝ≥0∞ := fun x => ENNReal.lqNorm 2
    (fun k => Rd.mixedWeight r k * ‖fourierBlock k f x‖ₑ)
  have hS : Measurable (fun x : UnitAddTorus (Fin d) => ENNReal.lqNorm 2 (fun k =>
      if k ∈ K then Rd.mixedWeight r k * ‖fourierBlock k f x‖ₑ else 0)) := by
    apply measurable_lqNorm_comp
    intro k
    by_cases hk : k ∈ K
    · simpa [hk] using (show Continuous (fourierBlock k f) from by unfold fourierBlock; fun_prop).enorm.measurable.const_mul (Rd.mixedWeight r k)
    · simp [hk]
  rw [← trigSquareNorm_fourierBlock p r f,
    trigSquareNorm_eq_vectorLp p r hp _ (fun k =>
      (show Continuous (fourierBlock k f) from by unfold fourierBlock; fun_prop).measurable)]
  change eLpNorm _ (ENNReal.ofReal p) volume ≤ eLpNorm G (ENNReal.ofReal p) volume
  apply eLpNorm_mono_eNorm hS.aestronglyMeasurable
  intro x
  simp only [eNorm_eq_self, G]
  apply ENNReal.lqNorm_mono
  intro k
  by_cases hk : k ∈ K <;> simp [hk]

/-- The hierarchy operator commutes with finite sums in every dimension. -/
theorem trigGeneralTensorDifference_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (v : Fin d → ℕ) (f : ι → UnitAddTorus (Fin d) → ℂ) :
    trigTensorDifference v (∑ i ∈ s, f i) = ∑ i ∈ s, trigTensorDifference v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using trigTensorDifference_smul v (0 : ℂ) (0 : UnitAddTorus (Fin d) → ℂ)
  | @insert a s ha ih => simp [ha, ih]

/-- The selected output sequence represents precisely the weighted square norm. -/
theorem trigGeneralFiniteOutput_norm_eq_square {d : ℕ} (p r : ℝ) (hp : 0 < p)
    (J K : Finset (Fin (d + 1) → ℕ)) (f : UnitAddTorus (Fin (d + 1)) → ℂ) :
    trigTorusFamilyNorm p (trigGeneralFiniteOutput r J K f) =
      trigSquareNorm p r (fun j => if j ∈ J then
        trigTensorDifference j (∑ k ∈ K, fourierBlock k f) else 0) := by
  classical
  let u (j : Fin (d + 1) → ℕ) : UnitAddTorus (Fin (d + 1)) → ℂ :=
    if j ∈ J then trigTensorDifference j (∑ k ∈ K, fourierBlock k f) else 0
  have hu (j : Fin (d + 1) → ℕ) : Measurable (u j) := by
    by_cases hj : j ∈ J
    · simp only [u, hj, if_true]
      apply Continuous.measurable
      apply trigTensorDifference_continuous
      convert continuous_finsetSum K (fun k hk => (show Continuous (fourierBlock k f) from by unfold fourierBlock; fun_prop)) using 1
      funext x
      exact Finset.sum_apply x K (fun k => fourierBlock k f)
    · simp only [u, hj, if_false]
      exact measurable_const
  rw [trigSquareNorm_eq_vectorLp p r hp u hu]
  unfold trigTorusFamilyNorm
  congr 1
  funext x
  let Q : (Fin (d + 1) → ℕ) → ℝ≥0∞ := fun j => Rd.mixedWeight r j * ‖u j x‖ₑ
  have hq (n : ℕ) : ‖trigGeneralFiniteOutput r J K f n x‖ₑ = Q (trigGeneralLevelEnum d n) := by
    let j := trigGeneralLevelEnum d n
    by_cases hj : j ∈ J
    · change ‖(if j ∈ J then ∑ k ∈ K, ((Rd.mixedWeight r j).toReal : ℂ) •
        trigTensorDifference j (fourierBlock k f) else 0) x‖ₑ =
          Rd.mixedWeight r j * ‖(if j ∈ J then trigTensorDifference j
            (∑ k ∈ K, fourierBlock k f) else 0) x‖ₑ
      rw [if_pos hj, if_pos hj, ← Finset.smul_sum, Pi.smul_apply, eNorm_smul,
        trigGeneral_mixedWeight_scalar_enorm, ← trigGeneralTensorDifference_finset_sum]
    · simp [trigGeneralFiniteOutput, Q, u, hj, j]
  simp_rw [hq]
  simpa only [Q, Function.comp_def] using ENNReal.lqNorm_comp_equiv (trigGeneralLevelEnum d) Q

/-- The finite set of hierarchy levels that can interact with a given
finite collection of sharp Fourier blocks. -/
noncomputable def trigGeneralFiniteAnalysisSupport {d : ℕ} (K : Finset (Fin (d + 1) → ℕ)) : Finset (Fin (d + 1) → ℕ) :=
  K.biUnion fun k => Fintype.piFinset (fun i => Finset.range (k i + 2))

theorem mem_trigGeneralFiniteAnalysisSupport {d : ℕ} (K : Finset (Fin (d + 1) → ℕ)) (j : Fin (d + 1) → ℕ) :
    j ∈ trigGeneralFiniteAnalysisSupport K ↔ ∃ k ∈ K, ∀ i, j i ≤ k i + 1 := by
  simp only [trigGeneralFiniteAnalysisSupport, Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_range]
  constructor <;> rintro ⟨k, hk, h⟩ <;> refine ⟨k, hk, fun i => ?_⟩ <;> have := h i <;> omega

/-- Outside its finite overlap support, sampling a finite sharp-block sum
vanishes exactly. -/
theorem trigGeneralTensorDifference_finset_blocks_eq_zero {d : ℕ} (K : Finset (Fin (d + 1) → ℕ))
    (f : UnitAddTorus (Fin (d + 1)) → ℂ) (j : Fin (d + 1) → ℕ)
    (hj : j ∉ trigGeneralFiniteAnalysisSupport K) :
    trigTensorDifference j (∑ k ∈ K, fourierBlock k f) = 0 := by
  rw [trigGeneralTensorDifference_finset_sum]
  apply Finset.sum_eq_zero
  intro k hk
  have hnot : ¬ ∀ i, j i ≤ k i + 1 := by
    intro h
    exact hj ((mem_trigGeneralFiniteAnalysisSupport K j).mpr ⟨k, hk, h⟩)
  exact trigTensorDifference_fourierBlock_eq_zero j k f hnot

/-- All-p finite analysis for the exact trigonometric hierarchy applied to
a finite sum of sharp Fourier blocks. -/
theorem trigGeneralTensorDifference_finite_square_analysis {d : ℕ} (p r : ℝ) (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (K : Finset (Fin (d + 1) → ℕ)) (f : UnitAddTorus (Fin (d + 1)) → ℂ),
      trigSquareNorm p r (fun j => trigTensorDifference j (∑ k ∈ K, fourierBlock k f)) ≤
        B * mixedSobolevNorm p r f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  obtain ⟨a, σ, ha, har, hσ, hs, hσp, hσ₂⟩ := samplingSquare_parameters hp hr
  obtain ⟨M, hM⟩ := exists_nat_gt (a * σ)
  obtain ⟨L, hL⟩ := exists_nat_gt (r - a)
  obtain ⟨m, hm, hpm⟩ := trig_exists_even_exponent (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  obtain ⟨B, hB, hfinite⟩ := trigGeneralFiniteOutput_norm_le p a σ r hp ha.le har hσ hs hσp hσ₂
    M hM.le m hm hpm L hL
  refine ⟨B, hB, ?_⟩
  intro K f
  let J := trigGeneralFiniteAnalysisSupport K
  have he : (fun j => trigTensorDifference j (∑ k ∈ K, fourierBlock k f)) =
      (fun j => if j ∈ J then trigTensorDifference j (∑ k ∈ K, fourierBlock k f) else 0) := by
    funext j
    by_cases hj : j ∈ J
    · simp [hj]
    · have hz := trigGeneralTensorDifference_finset_blocks_eq_zero K f j hj
      simp [hj, hz]
  have h := hfinite J K f
  rw [trigGeneralFiniteOutput_norm_eq_square p r hp0] at h
  rw [he]
  exact h.trans (mul_le_mul_right (trigGeneralFourierBlockNorm_le_mixedSobolevNorm p r hp0 K f) B)

/-- The finite analysis estimate in the exact form needed for approximation:
every finite Fourier-level polynomial is bounded by its own mixed norm. -/
theorem trigGeneralTensorDifference_fourierLevelPolynomial_analysis {d : ℕ} (p r : ℝ) (hp : 1 < p)
    (hr : max p⁻¹ (1 / 2) < r) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (K : Finset (Fin (d + 1) → ℕ)) (f : C(UnitAddTorus (Fin (d + 1)), ℂ)),
      trigSquareNorm p r (fun j => trigTensorDifference j (fourierLevelPolynomial K f)) ≤
        B * mixedSobolevNorm p r (fourierLevelPolynomial K f) := by
  obtain ⟨B, hB, h⟩ := trigGeneralTensorDifference_finite_square_analysis p r hp hr
  refine ⟨B, hB, ?_⟩
  intro K f
  have he : (fourierLevelPolynomial K f : UnitAddTorus (Fin (d + 1)) → ℂ) =
      ∑ k ∈ K, fourierBlock k (fourierLevelPolynomial K f) := by
    change (trigBandPolynomial K (fun _ => UnitAddTorus.mFourierCoeff f) : UnitAddTorus (Fin (d + 1)) → ℂ) = _
    exact trigBandPolynomial_eq_sum_fourierBlocks K (fun _ => UnitAddTorus.mFourierCoeff f)
  simpa only [← he] using h K (fourierLevelPolynomial K f)

end SparseGridCertificate
