import SparseGridCertificate.HaarAnalysisAxisBounds
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

open MeasureTheory Filter
open scoped ENNReal unitInterval TorusHaar Topology
namespace SparseGridCertificate
noncomputable section

/-- The two circle/interval Lp pullbacks are inverse on interval classes. -/
theorem interval_circle_pullback_inverse {p : ℝ≥0∞}
    (f : Lp ℂ p (volume : Measure I)) :
    Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus
      (Lp.compMeasurePreserving circlePointInterval measurePreserving_circlePointInterval f) = f := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving
    (Lp.compMeasurePreserving circlePointInterval measurePreserving_circlePointInterval f)
      measurePreserving_intervalToCircleTorus
  have h2 := measurePreserving_intervalToCircleTorus.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f measurePreserving_circlePointInterval)
  filter_upwards [h1, h2, circlePointInterval_intervalToCircleTorus_ae] with x h1 h2 hx
  simp only [Function.comp_def, id_eq] at h1 h2 hx
  rw [h1, h2, hx]

/-- The two circle/interval Lp pullbacks are inverse on torus classes. -/
theorem circle_interval_pullback_inverse {p : ℝ≥0∞}
    (f : Lp ℂ p (volume : Measure CircleTorus)) :
    Lp.compMeasurePreserving circlePointInterval measurePreserving_circlePointInterval
      (Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus f) = f := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving
    (Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus f)
      measurePreserving_circlePointInterval
  have h2 := measurePreserving_circlePointInterval.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f measurePreserving_intervalToCircleTorus)
  filter_upwards [h1, h2] with t h1 h2
  simp only [Function.comp_def] at h1 h2
  rw [h1, h2]
  congr 1
  funext i
  fin_cases i
  exact intervalToCircle_circlePointInterval t

/-- Circle transport preserves composition of the interval operators. -/
theorem circleHaarOperator_comp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L M : Lp ℂ p (volume : Measure I) →L[ℂ] Lp ℂ p (volume : Measure I)) :
    (circleHaarOperator L).comp (circleHaarOperator M) = circleHaarOperator (L.comp M) := by
  apply ContinuousLinearMap.ext
  intro f
  change Lp.compMeasurePreserving circlePointInterval measurePreserving_circlePointInterval
    (L (Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus
      (Lp.compMeasurePreserving circlePointInterval measurePreserving_circlePointInterval
        (M (Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus f))))) = _
  rw [interval_circle_pullback_inverse]
  rfl

/-- Pulling an Lp class across a product swap and back is the identity. -/
theorem prodSwap_pullback_inverse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {p : ℝ≥0∞}
    (f : Lp ℂ p (ν.prod μ)) :
    Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap
      (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap f) = f := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving
    (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap f) Measure.measurePreserving_swap
  have h2 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f Measure.measurePreserving_swap)
  filter_upwards [h1, h2] with z h1 h2
  simpa only [Function.comp_def, Prod.swap_swap] using h1.trans h2

/-- The Fubini lift preserves composition of circle operators. -/
theorem circleFirstLift_comp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (L M : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus)) :
    (circleFirstLift (d := d) hp L).comp (circleFirstLift hp M) = circleFirstLift hp (L.comp M) := by
  let μ := (volume : Measure CircleTorus)
  let ν := (volume : Measure (UnitAddTorus (Fin d)))
  let E := Lp.curryEquiv ℂ ℂ ν μ hp
  apply ContinuousLinearMap.ext
  intro f
  change Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap
    (E.symm (L.compLpL p ν (E (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap
      (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap
        (E.symm (M.compLpL p ν (E (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap f))))))))) = _
  rw [prodSwap_pullback_inverse, E.apply_symm_apply, ContinuousLinearMap.compLpL_compLpL]
  rfl

/-- Pulling an Lp class across a measurable measure-preserving equivalence
and back is the identity. -/
theorem equiv_pullback_inverse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞}
    (E : α ≃ᵐ β) (hE : MeasurePreserving E μ ν) (f : Lp ℂ p ν) :
    Lp.compMeasurePreserving E.symm hE.symm (Lp.compMeasurePreserving E hE f) = f := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving E hE f) hE.symm
  have h2 := hE.symm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hE)
  filter_upwards [h1, h2] with z h1 h2
  simpa only [Function.comp_def, E.apply_symm_apply] using h1.trans h2

/-- Conjugating a circle operator to an arbitrary axis preserves composition. -/
theorem torusAxisOperator_comp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (i : Fin (d + 1))
    (L M : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus)) :
    (torusAxisOperator hp i L).comp (torusAxisOperator hp i M) = torusAxisOperator hp i (L.comp M) := by
  let E := torusAxisCoordinates i
  let hE := measurePreserving_torusAxisCoordinates i
  apply ContinuousLinearMap.ext
  intro f
  change Lp.compMeasurePreserving E hE (circleFirstLift hp L
    (Lp.compMeasurePreserving E.symm hE.symm (Lp.compMeasurePreserving E hE
      (circleFirstLift hp M (Lp.compMeasurePreserving E.symm hE.symm f))))) = _
  rw [equiv_pullback_inverse E hE]
  change Lp.compMeasurePreserving E hE
    (((circleFirstLift hp L).comp (circleFirstLift hp M))
      (Lp.compMeasurePreserving E.symm hE.symm f)) = _
  rw [circleFirstLift_comp]
  rfl

/-- Interval dyadic projections satisfy the exact tower law by level. -/
theorem dyadicAverage_comp_dyadicAverage {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) :
    (dyadicAverage (𝕜 := ℂ) (p := p) j).comp (dyadicAverage k) = dyadicAverage (min j k) := by
  unfold dyadicAverage
  rw [TauCeti.unitInterval.dyadicProj_comp_dyadicProj]
  congr 1
  rcases le_total j k with h | h
  · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right (by norm_num) h)]
  · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right (by norm_num) h)]

/-- Same-axis dyadic averages obey the exact tower law on torus Lp. -/
theorem torusAxisDyadicAverage_comp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (j k : ℕ) :
    (torusAxisDyadicAverage hp i j).comp (torusAxisDyadicAverage hp i k) =
      torusAxisDyadicAverage hp i (min j k) := by
  unfold torusAxisDyadicAverage
  rw [torusAxisOperator_comp, circleHaarOperator_comp, dyadicAverage_comp_dyadicAverage]

/-- Different Haar levels on the same axis are disjoint projections. -/
theorem torusAxisHaarProjection_comp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (j k : ℕ) :
    (torusAxisHaarProjection hp i j).comp (torusAxisHaarProjection hp i k) =
      if j = k then torusAxisHaarProjection hp i k else 0 := by
  have h : (haarBlock (𝕜 := ℂ) (p := p) j).comp (haarBlock k) =
      if j = k then haarBlock k else 0 := by
    apply ContinuousLinearMap.ext
    intro f
    by_cases hjk : j = k <;> simp [haarBlock_apply_haarBlock, hjk]
  rw [torusAxisHaarProjection_eq_transport, torusAxisHaarProjection_eq_transport,
    torusAxisOperator_comp, circleHaarOperator_comp, h]
  by_cases hjk : j = k
  · simp [hjk]
  · simp only [hjk, if_false]
    change (torusAxisOperatorLinear hp i) ((circleHaarOperatorLinear (p := p)) 0) = 0
    rw [map_zero, map_zero]

/-- Applying the same signed Haar transform twice recovers the finite
axis dyadic average. -/
theorem torusAxisSignedHaarLevels_involution {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (ε : ℕ → ℝ) (hε : ∀ j, |ε j| = 1) (N : ℕ) :
    (torusAxisSignedHaarLevels hp i ε N).comp (torusAxisSignedHaarLevels hp i ε N) =
      torusAxisDyadicAverage hp i N := by
  have h : (signedHaarLevels (𝕜 := ℂ) (p := p) ε N).comp (signedHaarLevels ε N) = dyadicAverage N := by
    apply ContinuousLinearMap.ext
    intro f
    have hsum (s : Finset ℕ) (g : Lp ℂ p (volume : Measure I)) :
        (∑ j ∈ s, (ε j : ℂ) • haarBlock j) g = ∑ j ∈ s, (ε j : ℂ) • haarBlock j g := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => simp [hj, ih]
    change (∑ j ∈ Finset.range (N + 1), (ε j : ℂ) • haarBlock j)
      ((∑ j ∈ Finset.range (N + 1), (ε j : ℂ) • haarBlock j) f) = _
    rw [hsum, hsum]
    exact sum_signed_haarBlocks_involution ε hε N f
  rw [torusAxisSignedHaarLevels_eq_transport, torusAxisOperator_comp, circleHaarOperator_comp, h]
  rfl

/-- The transported circle dyadic averages converge strongly to the identity. -/
theorem tendsto_circleDyadicAverage {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure CircleTorus)) :
    Tendsto (fun n => circleHaarOperator (dyadicAverage n) f) atTop (𝓝 f) := by
  let A := Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus f
  let R : Lp ℂ p (volume : Measure I) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus) :=
    (Lp.compMeasurePreservingₗᵢ ℂ circlePointInterval measurePreserving_circlePointInterval).toContinuousLinearMap
  have h := R.continuous.continuousAt.tendsto.comp (tendsto_dyadicAverage hp A)
  change Tendsto (fun n => circleHaarOperator (dyadicAverage n) f) atTop
    (𝓝 (Lp.compMeasurePreserving circlePointInterval measurePreserving_circlePointInterval A)) at h
  rw [circle_interval_pullback_inverse] at h
  exact h

/-- Convergence of the circle averages remains valid after lifting them to
Lp families over any sigma-finite space. -/
theorem tendsto_compLpL_circleDyadicAverage {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : Lp (Lp ℂ p (volume : Measure CircleTorus)) p μ) :
    Tendsto (fun n => (circleHaarOperator (dyadicAverage n)).compLpL p μ u) atTop (𝓝 u) := by
  let L (n : ℕ) := circleHaarOperator (p := p) (dyadicAverage n)
  let us (n : ℕ) (x : α) := L n (u x)
  have hcoe (n : ℕ) : (L n).compLpL p μ u =ᵐ[μ] us n := (L n).coeFn_compLpL u
  have hus (n : ℕ) : MemLp (us n) p μ := (Lp.memLp ((L n).compLpL p μ u)).ae_eq (hcoe n)
  have hle (n : ℕ) : ∀ᵐ x ∂μ, ‖us n x‖ ≤ ‖u x‖ := by
    apply Filter.Eventually.of_forall
    intro x
    refine (norm_circleHaarOperator_le (dyadicAverage n) (u x)).trans ?_
    simpa using mul_le_mul_of_nonneg_right (norm_dyadicAverage_le (𝕜 := ℂ) (p := p) n) (norm_nonneg (u x))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => us n x) atTop (𝓝 (u x)) :=
    Filter.Eventually.of_forall fun x => tendsto_circleDyadicAverage hp (u x)
  have h := TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le hp hus
    (v := u) (u := fun x => u x) Filter.EventuallyEq.rfl hle hlim
  have he (n : ℕ) : (hus n).toLp (us n) = (L n).compLpL p μ u := by
    apply Lp.ext
    exact (hus n).coeFn_toLp.trans (hcoe n).symm
  simpa only [he] using h

/-- The first-coordinate lifted circle dyadic averages converge strongly. -/
theorem tendsto_circleFirstLift_dyadicAverage {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞)
    (f : Lp ℂ p ((volume : Measure CircleTorus).prod (volume : Measure (UnitAddTorus (Fin d))))) :
    Tendsto (fun n => circleFirstLift hp (circleHaarOperator (dyadicAverage n)) f) atTop (𝓝 f) := by
  let μ := (volume : Measure CircleTorus)
  let ν := (volume : Measure (UnitAddTorus (Fin d)))
  let E := Lp.curryEquiv ℂ ℂ ν μ hp
  let S : Lp ℂ p (μ.prod ν) →ₗᵢ[ℂ] Lp ℂ p (ν.prod μ) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap
  let R : Lp ℂ p (ν.prod μ) →ₗᵢ[ℂ] Lp ℂ p (μ.prod ν) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap
  have h := (R.continuous.comp E.symm.continuous).continuousAt.tendsto.comp
    (tendsto_compLpL_circleDyadicAverage hp (E (S f)))
  change Tendsto (fun n => circleFirstLift hp (circleHaarOperator (dyadicAverage n)) f)
    atTop (𝓝 (R (E.symm (E (S f))))) at h
  simp only [LinearIsometryEquiv.symm_apply_apply] at h
  change Tendsto _ atTop (𝓝 (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap
    (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap f))) at h
  rw [prodSwap_pullback_inverse] at h
  exact h

/-- Dyadic averages along any torus axis converge strongly to the identity. -/
theorem tendsto_torusAxisDyadicAverage {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1))
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    Tendsto (fun n => torusAxisDyadicAverage hp i n f) atTop (𝓝 f) := by
  let E := torusAxisCoordinates i
  let hE := measurePreserving_torusAxisCoordinates i
  let R : Lp ℂ p ((volume : Measure CircleTorus).prod (volume : Measure (UnitAddTorus (Fin d)))) →L[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) :=
    (Lp.compMeasurePreservingₗᵢ ℂ E hE).toContinuousLinearMap
  let g := Lp.compMeasurePreserving E.symm hE.symm f
  have h := R.continuous.continuousAt.tendsto.comp (tendsto_circleFirstLift_dyadicAverage hp g)
  change Tendsto (fun n => torusAxisDyadicAverage hp i n f) atTop
    (𝓝 (Lp.compMeasurePreserving E hE (Lp.compMeasurePreserving E.symm hE.symm f))) at h
  have hinv : Lp.compMeasurePreserving E hE (Lp.compMeasurePreserving E.symm hE.symm f) = f := by
    simpa only [MeasurableEquiv.symm_symm] using equiv_pullback_inverse E.symm hE.symm f
  rw [hinv] at h
  exact h

/-- Composition of dyadic averages over a list of torus axes. -/
def torusAxesDyadicAverage {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (axes : List (Fin (d + 1))) (N : ℕ) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) :=
  axes.foldr (fun i L => (torusAxisDyadicAverage hp i N).comp L) (ContinuousLinearMap.id ℂ _)

/-- Finite compositions of axis dyadic averages converge strongly to the
identity as their common level grows. -/
theorem tendsto_torusAxesDyadicAverage {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (axes : List (Fin (d + 1)))
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    Tendsto (fun n => torusAxesDyadicAverage hp axes n f) atTop (𝓝 f) := by
  induction axes with
  | nil => simpa [torusAxesDyadicAverage] using tendsto_const_nhds
  | cons i axes ih =>
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := (tendsto_torusAxisDyadicAverage hp i f).sub_const f |>.norm
    have h2 := ih.sub_const f |>.norm
    have hs : Tendsto (fun n => ‖torusAxesDyadicAverage hp axes n f - f‖ +
        ‖torusAxisDyadicAverage hp i n f - f‖) atTop (𝓝 0) := by simpa using h2.add h1
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hs
    change ‖torusAxisDyadicAverage hp i n (torusAxesDyadicAverage hp axes n f) - f‖ ≤ _
    calc
      _ ≤ ‖torusAxisDyadicAverage hp i n (torusAxesDyadicAverage hp axes n f) -
          torusAxisDyadicAverage hp i n f‖ + ‖torusAxisDyadicAverage hp i n f - f‖ := by
        simpa only [dist_eq_norm] using dist_triangle
          (torusAxisDyadicAverage hp i n (torusAxesDyadicAverage hp axes n f))
          (torusAxisDyadicAverage hp i n f) f
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        simpa only [map_sub] using norm_torusAxisDyadicAverage_le hp i n
          (torusAxesDyadicAverage hp axes n f - f)

end
end SparseGridCertificate
