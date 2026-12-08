import SparseGridCertificate.HaarAnalysisTorus
import SparseGridCertificate.HaarAnalysisTensorCompatibility
import SparseGridCertificate.DyadicCellMeasure

open MeasureTheory Set
open scoped ENNReal unitInterval TorusHaar

namespace SparseGridCertificate
noncomputable section

set_option maxHeartbeats 1000000

/-- Away from the duplicated endpoint, the torus cell number agrees with the
unit-interval partition index used by the Haar projections. -/
theorem dyadicCellNumber_intervalToCircle (j : ℕ) {x : I} (hx : (x : ℝ) < 1) :
    dyadicCellNumber j (intervalToCircle x) = TauCeti.unitInterval.cellIdx (2 ^ j) x := by
  have hrep : (AddCircle.equivIco (1 : ℝ) 0 (intervalToCircle x) : ℝ) = x := by
    change (AddCircle.equivIco (1 : ℝ) 0 ((x : ℝ) : UnitAddCircle) : ℝ) = x
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0)
      (by simpa only [zero_add] using (show (x : ℝ) ∈ Ico (0 : ℝ) 1 from ⟨x.property.1, hx⟩)))
  have hfloor : ⌊((2 ^ j : ℕ) : ℝ) * (x : ℝ)⌋₊ < 2 ^ j := by
    apply (Nat.floor_lt (mul_nonneg (by positivity) x.property.1)).2
    simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_one] using
      mul_lt_mul_of_pos_left hx (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)
  rw [dyadicCellNumber, hrep, TauCeti.unitInterval.cellIdx, min_eq_left (by omega)]
  simp

/-- Each manuscript half-open torus cell pulls back to the corresponding Haar
atom, up to the null endpoint. -/
theorem preimage_torusDyadicCell_ae_eq (j : ℕ) (k : Fin (2 ^ j)) :
    intervalToCircle ⁻¹' torusDyadicCell j k =ᵐ[(volume : Measure I)]
      TauCeti.unitInterval.dyadicCell (2 ^ j + k.val) := by
  have hlog : Nat.log 2 (2 ^ j + k.val) = j := by
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> omega
  have hx : ∀ᵐ (x : I) ∂(volume : Measure I), (x : ℝ) < 1 := by
    have hne : ∀ᵐ (x : I) ∂(volume : Measure I), x ≠ 1 := by
      rw [ae_iff]
      simpa using (measure_singleton (1 : I))
    filter_upwards [hne] with x hx
    have hx' : (x : ℝ) ≠ 1 := by intro h; apply hx; exact Subtype.ext h
    exact lt_of_le_of_ne x.property.2 hx'
  filter_upwards [hx] with x hx
  change (dyadicCellNumber j (intervalToCircle x) = k.val) ↔ _
  rw [TauCeti.unitInterval.mem_dyadicCell, hlog, TauCeti.unitInterval.dyadicNum,
    ← dyadicCellNumber_intervalToCircle j hx]
  omega


/-- A measure-preserving map preserves averages over measurable preimages. -/
theorem setAverage_preimage_of_measurePreserving {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure α} {ν : Measure β} {T : α → β}
    (hT : MeasurePreserving T μ ν) {s : Set β} (hs : MeasurableSet s)
    {f : β → E} (hf : AEStronglyMeasurable f ν) :
    (⨍ x in T ⁻¹' s, f (T x) ∂μ) = ⨍ y in s, f y ∂ν := by
  have hmap : (μ.restrict (T ⁻¹' s)).map T = ν.restrict s := by
    rw [← Measure.restrict_map hT.measurable hs, hT.map_eq]
  have hi : (∫ x in T ⁻¹' s, f (T x) ∂μ) = ∫ y in s, f y ∂ν := by
    have h := integral_map (μ := μ.restrict (T ⁻¹' s)) hT.measurable.aemeasurable
      (f := f) (by rw [hmap]; exact hf.restrict)
    rw [hmap] at h
    exact h.symm
  rw [setAverage_eq, setAverage_eq, hi]
  congr 2
  unfold Measure.real
  rw [hT.measure_preimage hs.nullMeasurableSet]

/-- The average over a unit-interval Haar atom equals the average of the
original periodic function over the corresponding torus cell. -/
theorem setAverage_dyadicCell_intervalToCircle {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (k : Fin (2 ^ j)) {f : UnitAddCircle → E} (hf : AEStronglyMeasurable f volume) :
    (⨍ x in TauCeti.unitInterval.dyadicCell (2 ^ j + k.val), f (intervalToCircle x)
      ∂(volume : Measure I)) = ⨍ y in torusDyadicCell j k, f y ∂volume := by
  rw [← setAverage_congr (preimage_torusDyadicCell_ae_eq j k)]
  exact setAverage_preimage_of_measurePreserving measurePreserving_intervalToCircle
    (measurableSet_torusDyadicCell j k) hf


/-- Conditional expectation on the torus dyadic cell containing the point. -/
def torusCellAverage {𝕜 : Type*} [RCLike 𝕜] (j : ℕ) (f : UnitAddCircle → 𝕜)
    (x : UnitAddCircle) : 𝕜 :=
  ⨍ y in torusDyadicCell j (dyadicCellIndex j x), f y ∂volume

/-- The pullback of a circle Lp class to the unit interval. -/
def circleToIntervalLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    (f : Lp 𝕜 p (volume : Measure UnitAddCircle)) : Lp 𝕜 p (volume : Measure I) :=
  Lp.compMeasurePreserving intervalToCircle measurePreserving_intervalToCircle f

/-- TauCeti's dyadic Haar projection is the pullback of the manuscript's
average over the torus cell containing the point. -/
theorem dyadicAverage_ae_eq_torusCellAverage {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ)
    (f : Lp 𝕜 p (volume : Measure UnitAddCircle)) :
    dyadicAverage j (circleToIntervalLp f) =ᵐ[(volume : Measure I)]
      fun x => torusCellAverage j f (intervalToCircle x) := by
  let F := circleToIntervalLp f
  have hcoe : F =ᵐ[(volume : Measure I)] f ∘ intervalToCircle :=
    Lp.coeFn_compMeasurePreserving f measurePreserving_intervalToCircle
  have hproj := TauCeti.unitInterval.dyadicProj_ae_eq (N := 2 ^ j) (𝕜 := 𝕜) (p := p)
    (by positivity) F
  have havg := TauCeti.unitInterval.condExp_dyadicFiltration_ae_eq (2 ^ j)
    ((Lp.memLp F).integrable Fact.out)
  have hx : ∀ᵐ (x : I) ∂(volume : Measure I), (x : ℝ) < 1 := by
    have hne : ∀ᵐ (x : I) ∂(volume : Measure I), x ≠ 1 := by
      rw [ae_iff]
      simpa using (measure_singleton (1 : I))
    filter_upwards [hne] with x hx
    have hx' : (x : ℝ) ≠ 1 := by intro h; apply hx; exact Subtype.ext h
    exact lt_of_le_of_ne x.property.2 hx'
  filter_upwards [hproj, havg, hx] with x hp' ha hx'
  change (TauCeti.unitInterval.dyadicProj 𝕜 p (2 ^ j) F) x = _
  rw [hp', ha]
  let k := dyadicCellIndex j (intervalToCircle x)
  have hk : k.val = TauCeti.unitInterval.cellIdx (2 ^ j) x :=
    dyadicCellNumber_intervalToCircle j hx'
  have hatom : TauCeti.unitInterval.dyadicAtom (2 ^ j) x = 2 ^ j + k.val := by
    unfold TauCeti.unitInterval.dyadicAtom
    rw [Nat.log_pow (by norm_num : 1 < 2), if_pos (by
      exact TauCeti.unitInterval.two_pow_le_dyadicNum j x)]
    rw [TauCeti.unitInterval.dyadicNum, hk]
  rw [hatom]
  have he : (⨍ y in TauCeti.unitInterval.dyadicCell (2 ^ j + k.val), F y
      ∂(volume : Measure I)) =
      ⨍ y in TauCeti.unitInterval.dyadicCell (2 ^ j + k.val), f (intervalToCircle y)
        ∂(volume : Measure I) := average_congr (ae_restrict_of_ae hcoe)
  rw [he, setAverage_dyadicCell_intervalToCircle j k (Lp.aestronglyMeasurable f)]
  rfl


/-- A lifted second-coordinate dyadic projection averages each section over
its Haar atom, for almost every pair of coordinates. -/
theorem liftSecond_dyadicAverage_ae_ae {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (j : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ∀ᵐ x ∂(volume : Measure I), ∀ᵐ y ∂(volume : Measure I),
      liftSecond hp (dyadicAverage j) f (x, y) =
        ⨍ t in TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) y),
          f (x, t) ∂(volume : Measure I) := by
  let E := Lp.curryEquiv 𝕜 𝕜 (volume : Measure I) (volume : Measure I) hp
  let G := (dyadicAverage (𝕜 := 𝕜) (p := p) j).compLpL p (volume : Measure I) (E f)
  have hf : ∀ᵐ x ∂(volume : Measure I), ∀ᵐ y ∂(volume : Measure I), E f x y = f (x, y) := by
    simpa only [E, Lp.curryEquiv_apply] using Lp.ae_ae_curryₗᵢ_apply 𝕜 hp f
  have hg : G =ᵐ[(volume : Measure I)] fun x => dyadicAverage j (E f x) :=
    (dyadicAverage (𝕜 := 𝕜) (p := p) j).coeFn_compLpL (E f)
  have hi : ∀ᵐ x ∂(volume : Measure I), ∀ᵐ y ∂(volume : Measure I),
      G x y = liftSecond hp (dyadicAverage j) f (x, y) := by
    simpa only [G, E, liftSecond] using Lp.ae_ae_curryEquiv_symm_apply 𝕜 hp G
  filter_upwards [hf, hg, hi] with x hfx hgx hix
  have hproj := TauCeti.unitInterval.dyadicProj_ae_eq (N := 2 ^ j) (𝕜 := 𝕜) (p := p)
    (by positivity) (E f x)
  have havg := TauCeti.unitInterval.condExp_dyadicFiltration_ae_eq (2 ^ j)
    ((Lp.memLp (E f x)).integrable Fact.out)
  rw [hgx] at hix
  filter_upwards [hix, hproj, havg] with y hi' hp' ha
  change (dyadicAverage j (E f x)) y = _ at hp'
  rw [← hi', hp', ha]
  exact average_congr (ae_restrict_of_ae hfx)


/-- A lifted first-coordinate dyadic projection averages each section over
its Haar atom, for almost every pair of coordinates. -/
theorem liftFirst_dyadicAverage_ae_ae {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (j : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      liftFirst hp (dyadicAverage j) f (x, y) =
        ⨍ t in TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x),
          f (t, y) ∂(volume : Measure I) := by
  let sf := squareSwap f
  let g := liftSecond hp (dyadicAverage j) sf
  have hsf : sf =ᵐ[(volume : Measure I).prod (volume : Measure I)] f ∘ Prod.swap :=
    Lp.coeFn_compMeasurePreserving f Measure.measurePreserving_swap
  have hsg : squareSwap g =ᵐ[(volume : Measure I).prod (volume : Measure I)] g ∘ Prod.swap :=
    Lp.coeFn_compMeasurePreserving g Measure.measurePreserving_swap
  have hfg := Measure.ae_ae_of_ae_prod hsf
  have hswap := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hsg)
  have havg := liftSecond_dyadicAverage_ae_ae hp j sf
  filter_upwards [hfg, havg, hswap] with y hfy hay hsy
  filter_upwards [hay, hsy] with x ha hs
  have hs' : squareSwap g (x, y) = g (y, x) := by
    simpa only [Function.comp_def, Prod.swap_prod_mk, Prod.swap_swap] using hs
  rw [liftFirst_eq_squareSwap_liftSecond, ← show g = liftSecond hp (dyadicAverage j) (squareSwap f) from rfl, hs', ha]
  exact average_congr (ae_restrict_of_ae hfy)


/-- The pullback of a torus tensor cell is the product of the two Haar atoms,
up to a null set. -/
theorem preimage_tensorDyadicCell_ae_eq (j : Fin 2 → ℕ)
    (k : (i : Fin 2) → Fin (2 ^ j i)) :
    squareToTorus ⁻¹' (Set.pi Set.univ (fun i => torusDyadicCell (j i) (k i))) =ᵐ[
      (volume : Measure I).prod (volume : Measure I)]
      (TauCeti.unitInterval.dyadicCell (2 ^ j 0 + (k 0).val) ×ˢ
        TauCeti.unitInterval.dyadicCell (2 ^ j 1 + (k 1).val)) := by
  have hset : squareToTorus ⁻¹' (Set.pi Set.univ (fun i => torusDyadicCell (j i) (k i))) =
      (intervalToCircle ⁻¹' torusDyadicCell (j 0) (k 0)) ×ˢ
        (intervalToCircle ⁻¹' torusDyadicCell (j 1) (k 1)) := by
    ext x
    simp [squareToTorus, Set.mem_pi, Fin.forall_fin_two]
  rw [hset]
  exact Measure.set_prod_ae_eq (preimage_torusDyadicCell_ae_eq (j 0) (k 0))
    (preimage_torusDyadicCell_ae_eq (j 1) (k 1))

/-- The average over a product of Haar atoms equals the average of the
original periodic function over its torus tensor cell. -/
theorem setAverage_tensorDyadicCell_squareToTorus {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (j : Fin 2 → ℕ) (k : (i : Fin 2) → Fin (2 ^ j i))
    {f : UnitAddTorus (Fin 2) → E} (hf : AEStronglyMeasurable f volume) :
    (⨍ x in (TauCeti.unitInterval.dyadicCell (2 ^ j 0 + (k 0).val) ×ˢ
        TauCeti.unitInterval.dyadicCell (2 ^ j 1 + (k 1).val)), f (squareToTorus x)
      ∂((volume : Measure I).prod (volume : Measure I))) =
      ⨍ y in Set.pi Set.univ (fun i => torusDyadicCell (j i) (k i)), f y ∂volume := by
  rw [← setAverage_congr (preimage_tensorDyadicCell_ae_eq j k)]
  have hm : MeasurableSet (Set.pi Set.univ (fun i => torusDyadicCell (j i) (k i))) := by
    simpa [Set.pi] using (MeasurableSet.univ_pi' fun i => measurableSet_torusDyadicCell (j i) (k i))
  exact setAverage_preimage_of_measurePreserving measurePreserving_squareToTorus hm hf


/-- Averaging successively over two measurable finite-measure sets is the
same as averaging over their product. -/
theorem setAverage_setAverage_prod {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (s : Set α) (t : Set β) {f : α × β → E} (hf : Integrable f (μ.prod ν)) :
    (⨍ x in s, (⨍ y in t, f (x, y) ∂ν) ∂μ) =
      ⨍ z in s ×ˢ t, f z ∂(μ.prod ν) := by
  have hfr : Integrable f ((μ.restrict s).prod (ν.restrict t)) := by
    rw [Measure.prod_restrict]
    exact hf.mono_measure Measure.restrict_le_self
  simp only [setAverage_eq, integral_smul, measureReal_prod_prod, mul_inv_rev, smul_smul]
  rw [← integral_prod f hfr, Measure.prod_restrict]
  congr 1
  ring


/-- The second-coordinate section formula, with the order of the two
almost-everywhere quantifiers interchanged. -/
theorem liftSecond_dyadicAverage_ae_ae_swapped {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (j : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      liftSecond hp (dyadicAverage j) f (x, y) =
        ⨍ t in TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) y),
          f (x, t) ∂(volume : Measure I) := by
  let μ := (volume : Measure I)
  let N := 2 ^ j
  let g := liftSecond hp (dyadicAverage j) f
  let H : ℕ → I → 𝕜 := fun n x => ⨍ t in TauCeti.unitInterval.dyadicCell n, f (x, t) ∂μ
  have hH (n : ℕ) : AEStronglyMeasurable (H n) μ := by
    have hf : AEStronglyMeasurable (fun z : I × I => f z)
        (μ.prod (μ.restrict (TauCeti.unitInterval.dyadicCell n))) :=
      (Lp.aestronglyMeasurable f).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have h := hf.integral_prod_right'
    dsimp only [H]
    simp_rw [setAverage_eq]
    exact h.const_smul _
  have hsec := liftSecond_dyadicAverage_ae_ae hp j f
  have hfixed (n : ℕ) (hn : n ∈ Set.Ico N (2 * N)) :
      ∀ᵐ z ∂μ.prod μ, z.2 ∈ TauCeti.unitInterval.dyadicCell n → g z = H n z.1 := by
    let C : Set (I × I) := Prod.snd ⁻¹' TauCeti.unitInterval.dyadicCell n
    have hC : MeasurableSet C := (TauCeti.unitInterval.measurableSet_dyadicCell n).preimage measurable_snd
    have hleft : AEStronglyMeasurable (C.indicator fun z => g z) (μ.prod μ) :=
      (Lp.aestronglyMeasurable g).indicator hC
    have hright : AEStronglyMeasurable (C.indicator fun z => H n z.1) (μ.prod μ) :=
      ((hH n).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).indicator hC
    have he := ae_eq_prod_of_ae_ae hleft hright (by
      filter_upwards [hsec] with x hx
      filter_upwards [hx] with y hy
      by_cases hyc : y ∈ TauCeti.unitInterval.dyadicCell n
      · have hatom : TauCeti.unitInterval.dyadicAtom N y = n :=
          (TauCeti.unitInterval.dyadicAtom_eq_iff hn).2 hyc
        have hxy : (x, y) ∈ C := hyc
        rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hxy]
        simpa only [N, g, H, hatom] using hy
      · simp [C, hyc])
    filter_upwards [he] with z hz hzC
    simpa [C, hzC] using hz
  have hall : ∀ᵐ y ∂μ, ∀ n : ℕ, n ∈ Set.Ico N (2 * N) →
      ∀ᵐ x ∂μ, y ∈ TauCeti.unitInterval.dyadicCell n → g (x, y) = H n x := by
    apply ae_all_iff.2
    intro n
    by_cases hn : n ∈ Set.Ico N (2 * N)
    · have h := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (hfixed n hn)
      filter_upwards [Measure.ae_ae_of_ae_prod h] with y hy _
      simpa only [Function.comp_def, Prod.swap_prod_mk] using hy
    · exact Filter.Eventually.of_forall fun _ h => (hn h).elim
  filter_upwards [hall] with y hy
  have hn := TauCeti.unitInterval.dyadicAtom_mem_Ico (show 0 < N by dsimp [N]; positivity) y
  have hyc := TauCeti.unitInterval.mem_dyadicCell_dyadicAtom N y
  filter_upwards [hy (TauCeti.unitInterval.dyadicAtom N y) hn] with x hx
  simpa only [g, H, N] using hx hyc


/-- The two lifted dyadic averages equal the average over the product Haar
atom, for almost every pair of coordinates. -/
theorem tensorDyadicAverage_ae_ae {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (j k : ℕ)
    (f : Lp 𝕜 p ((volume : Measure I).prod (volume : Measure I))) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      liftFirst hp (dyadicAverage j) (liftSecond hp (dyadicAverage k) f) (x, y) =
        ⨍ z in (TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x) ×ˢ
          TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ k) y)),
            f z ∂((volume : Measure I).prod (volume : Measure I)) := by
  have hfirst := liftFirst_dyadicAverage_ae_ae hp j (liftSecond hp (dyadicAverage k) f)
  have hsecond := liftSecond_dyadicAverage_ae_ae_swapped hp k f
  filter_upwards [hfirst, hsecond] with y hy₁ hy₂
  filter_upwards [hy₁] with x hx
  rw [hx]
  have h : (⨍ t in TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x),
      liftSecond hp (dyadicAverage k) f (t, y) ∂(volume : Measure I)) =
      ⨍ t in TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ j) x),
        (⨍ s in TauCeti.unitInterval.dyadicCell (TauCeti.unitInterval.dyadicAtom (2 ^ k) y),
          f (t, s) ∂(volume : Measure I)) ∂(volume : Measure I) :=
    average_congr (ae_restrict_of_ae hy₂)
  rw [h, setAverage_setAverage_prod _ _ ((Lp.memLp f).integrable Fact.out)]


/-- The Haar atom number is the breadth-first form of the manuscript's
cell index, except at the duplicated endpoint. -/
theorem dyadicAtom_intervalToCircle (j : ℕ) {x : I} (hx : (x : ℝ) < 1) :
    TauCeti.unitInterval.dyadicAtom (2 ^ j) x =
      2 ^ j + (dyadicCellIndex j (intervalToCircle x)).val := by
  have hk : (dyadicCellIndex j (intervalToCircle x)).val = TauCeti.unitInterval.cellIdx (2 ^ j) x :=
    dyadicCellNumber_intervalToCircle j hx
  unfold TauCeti.unitInterval.dyadicAtom
  rw [Nat.log_pow (by norm_num : 1 < 2), if_pos (TauCeti.unitInterval.two_pow_le_dyadicNum j x)]
  rw [TauCeti.unitInterval.dyadicNum, hk]

/-- The manuscript's average over the torus tensor cell containing a point. -/
def torusTensorCellAverage {𝕜 : Type*} [RCLike 𝕜] (J : Fin 2 → ℕ)
    (f : UnitAddTorus (Fin 2) → 𝕜) (z : UnitAddTorus (Fin 2)) : 𝕜 :=
  ⨍ y in Set.pi Set.univ (fun i => torusDyadicCell (J i) (dyadicCellIndex (J i) (z i))), f y ∂volume

/-- The lifted tensor Haar projection is the pullback of the manuscript's
average over the torus tensor cell containing the point. -/
theorem tensorDyadicAverage_ae_ae_torusCellAverage {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (J : Fin 2 → ℕ)
    (f : Lp 𝕜 p (volume : Measure (UnitAddTorus (Fin 2)))) :
    ∀ᵐ y ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
      liftFirst hp (dyadicAverage (J 0))
        (liftSecond hp (dyadicAverage (J 1)) (torusToSquareLp f)) (x, y) =
      torusTensorCellAverage J f (squareToTorus (x, y)) := by
  have hcoe : torusToSquareLp f =ᵐ[((volume : Measure I).prod (volume : Measure I))]
      f ∘ squareToTorus := Lp.coeFn_compMeasurePreserving f measurePreserving_squareToTorus
  have hlt : ∀ᵐ (x : I) ∂(volume : Measure I), (x : ℝ) < 1 := by
    have hne : ∀ᵐ (x : I) ∂(volume : Measure I), x ≠ 1 := by
      rw [ae_iff]
      simpa using (measure_singleton (1 : I))
    filter_upwards [hne] with x hx
    have hx' : (x : ℝ) ≠ 1 := by intro h; apply hx; exact Subtype.ext h
    exact lt_of_le_of_ne x.property.2 hx'
  have hproj := tensorDyadicAverage_ae_ae hp (J 0) (J 1) (torusToSquareLp f)
  filter_upwards [hproj, hlt] with y hy hylt
  filter_upwards [hy, hlt] with x hx hxlt
  rw [hx, dyadicAtom_intervalToCircle _ hxlt, dyadicAtom_intervalToCircle _ hylt]
  let K : (i : Fin 2) → Fin (2 ^ J i) := fun i => dyadicCellIndex (J i) (squareToTorus (x, y) i)
  have hk0 : K 0 = dyadicCellIndex (J 0) (intervalToCircle x) := by simp [K, squareToTorus]
  have hk1 : K 1 = dyadicCellIndex (J 1) (intervalToCircle y) := by simp [K, squareToTorus]
  rw [← hk0, ← hk1]
  have hAvg : (⨍ z in (TauCeti.unitInterval.dyadicCell (2 ^ J 0 + (K 0).val) ×ˢ
      TauCeti.unitInterval.dyadicCell (2 ^ J 1 + (K 1).val)), torusToSquareLp f z
      ∂((volume : Measure I).prod (volume : Measure I))) =
    ⨍ z in (TauCeti.unitInterval.dyadicCell (2 ^ J 0 + (K 0).val) ×ˢ
      TauCeti.unitInterval.dyadicCell (2 ^ J 1 + (K 1).val)), f (squareToTorus z)
      ∂((volume : Measure I).prod (volume : Measure I)) := average_congr (ae_restrict_of_ae hcoe)
  rw [hAvg, setAverage_tensorDyadicCell_squareToTorus J K (Lp.aestronglyMeasurable f)]
  rfl


/-- The torus tensor-cell average is a measurable finite-valued function. -/
theorem measurable_torusTensorCellAverage {𝕜 : Type*} [RCLike 𝕜]
    (J : Fin 2 → ℕ) (f : UnitAddTorus (Fin 2) → 𝕜) :
    Measurable (torusTensorCellAverage J f) := by
  let K := (i : Fin 2) → Fin (2 ^ J i)
  let idx : UnitAddTorus (Fin 2) → K := fun z i => dyadicCellIndex (J i) (z i)
  let F : K → 𝕜 := fun k => ⨍ y in Set.pi Set.univ (fun i => torusDyadicCell (J i) (k i)), f y ∂volume
  have hidx : Measurable idx := by
    apply Measurable.of_eval
    intro i
    have hi : Measurable (fun z : UnitAddTorus (Fin 2) => z i) := measurable_pi_apply i
    have hsub : Measurable (fun z : UnitAddTorus (Fin 2) =>
        (⟨dyadicCellNumber (J i) (z i), (dyadicCellIndex (J i) (z i)).isLt⟩ :
          {n : ℕ // n < 2 ^ J i})) := ((measurable_dyadicCellNumber (J i)).comp hi).subtype_mk
    have hfin : Measurable (fun a : {n : ℕ // n < 2 ^ J i} => (⟨a.1, a.2⟩ : Fin (2 ^ J i))) :=
      measurable_of_countable _
    exact hfin.comp hsub
  exact (measurable_of_countable F).comp hidx

/-- The tensor Haar projection agrees almost everywhere on the product
square with the pullback of the manuscript's torus cell average. -/
theorem tensorDyadicAverage_ae_eq_torusCellAverage {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (J : Fin 2 → ℕ)
    (f : Lp 𝕜 p (volume : Measure (UnitAddTorus (Fin 2)))) :
    liftFirst hp (dyadicAverage (J 0))
        (liftSecond hp (dyadicAverage (J 1)) (torusToSquareLp f)) =ᵐ[
      (volume : Measure I).prod (volume : Measure I)]
      torusTensorCellAverage J f ∘ squareToTorus := by
  let g := liftFirst hp (dyadicAverage (J 0))
    (liftSecond hp (dyadicAverage (J 1)) (torusToSquareLp f))
  let h := torusTensorCellAverage J f ∘ squareToTorus
  have hmeas : AEStronglyMeasurable h ((volume : Measure I).prod (volume : Measure I)) :=
    ((measurable_torusTensorCellAverage J f).comp measurePreserving_squareToTorus.measurable).aestronglyMeasurable
  have hswap : (fun z : I × I => g z.swap) =ᵐ[(volume : Measure I).prod (volume : Measure I)]
      fun z => h z.swap := by
    apply ae_eq_prod_of_ae_ae (Lp.aestronglyMeasurable g).prod_swap hmeas.prod_swap
    simpa only [g, h, Function.comp_def, Prod.swap_prod_mk] using
      tensorDyadicAverage_ae_ae_torusCellAverage hp J f
  have hcomp := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hswap
  simpa only [g, h, Function.comp_def, Prod.swap_swap] using hcomp


end
end SparseGridCertificate
