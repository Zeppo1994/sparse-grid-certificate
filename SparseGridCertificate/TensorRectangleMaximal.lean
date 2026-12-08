import SparseGridCertificate.TensorDyadicMaximal
import SparseGridCertificate.TensorPeetreMaximal

open MeasureTheory Set Filter
open scoped ENNReal TorusHaar Classical Topology

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private abbrev Line := EuclideanSpace ℝ (Fin 1)

private noncomputable def lineQuotient (x : Line) : UnitAddCircle := Torus.quotientProj x 0

private theorem measurable_lineQuotient : Measurable lineQuotient :=
  (measurable_pi_apply 0).comp Torus.measurable_quotientProj

/-- Push the normalized average of a real interval to the circle.
The interval can wrap around the circle or cover it more than once. -/
noncomputable def torusIntervalProbability (a b : ℝ) : Measure UnitAddCircle :=
  (ENNReal.ofReal (b - a))⁻¹ • Measure.map lineQuotient (volume.restrict (lineInterval a b))

instance (a b : ℝ) : IsFiniteMeasure (torusIntervalProbability a b) := by
  constructor
  rw [torusIntervalProbability, smul_apply, smul_eq_mul, Measure.map_apply measurable_lineQuotient MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, volume_lineInterval]
  by_cases hab : a < b
  · rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top]
    exact ENNReal.one_lt_top
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hab)), mul_zero]
    exact ENNReal.zero_lt_top

/-- The probability average over an arbitrary interval containing the
chosen real lift is dominated by the directional circle maximal function. -/
theorem torusIntervalProbability_lintegral_le_max {Z : Type*} [MeasurableSpace Z]
    {a b : ℝ} (g : CircleTorus × Z → ℝ≥0∞) (hg : Measurable g) (x : CircleTorus × Z)
    (hax : a ≤ torusCoordinateLift x.1 0) (hxb : torusCoordinateLift x.1 0 ≤ b) :
    (∫⁻ y : UnitAddCircle, g ((fun _ => y), x.2) ∂torusIntervalProbability a b) ≤
      torusCoordinateMax g x := by
  have hm : Measurable (fun y : UnitAddCircle => g ((fun _ : Fin 1 => y), x.2)) :=
    hg.comp ((measurable_pi_iff.mpr fun _ => measurable_id).prodMk measurable_const)
  rw [torusIntervalProbability, lintegral_smul_measure, lintegral_map hm measurable_lineQuotient]
  have he (y : Line) : ((fun _ : Fin 1 => lineQuotient y) : CircleTorus) = Torus.quotientProj y := by
    funext j
    fin_cases j
    rfl
  change (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ y in lineInterval a b, g ((fun _ => lineQuotient y), x.2) ≤ _
  simp_rw [he]
  by_cases hab : a < b
  · exact line_interval_average_le_rationalMax _ _ hab hax hxb
  · have hs : lineInterval a b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun _ hy => hab (hy.1.trans hy.2)
    rw [hs, setLIntegral_empty, mul_zero]
    exact zero_le

private noncomputable def torusRectanglePartialMeasure {d : ℕ} (is : List (Fin (d + 1)))
    (a b : Fin (d + 1) → ℝ) (x : X d) (i : Fin (d + 1)) : Measure UnitAddCircle :=
  if i ∈ is then torusIntervalProbability (a i) (b i) else Measure.dirac (x i)

private instance {d : ℕ} (is : List (Fin (d + 1))) (a b : Fin (d + 1) → ℝ)
    (x : X d) (i : Fin (d + 1)) : IsFiniteMeasure (torusRectanglePartialMeasure is a b x i) := by
  unfold torusRectanglePartialMeasure
  split <;> infer_instance

private theorem lintegral_pi_intervalProbability_le_axesMax {d : ℕ}
    (is : List (Fin (d + 1))) (hn : is.Nodup) (a b : Fin (d + 1) → ℝ)
    (g : X d → ℝ≥0∞) (hg : Measurable g) (x : X d)
    (hbox : ∀ i ∈ is, a i ≤ torusCoordinateLift (fun _ => x i) 0 ∧ torusCoordinateLift (fun _ => x i) 0 ≤ b i) :
    ∫⁻ z, g z ∂Measure.pi (torusRectanglePartialMeasure is a b x) ≤ torusAxesMax is g x := by
  induction is generalizing x with
  | nil =>
    change (∫⁻ z, g z ∂Measure.pi (torusRectanglePartialMeasure [] a b x)) ≤ g x
    have he : torusRectanglePartialMeasure [] a b x = fun i => Measure.dirac (x i) := by
      funext i
      simp [torusRectanglePartialMeasure]
    rw [he, pi_dirac_unitCircle, lintegral_dirac]
  | cons i is ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => UnitAddCircle) i
    let F (y : UnitAddCircle) : X d := E.symm (y, fun k => x (i.succAbove k))
    let μ := torusRectanglePartialMeasure (i :: is) a b x
    let ν (y : UnitAddCircle) := torusRectanglePartialMeasure is a b (F y)
    have hsplit := (measurePreserving_piFinSuccAbove μ i).symm.lintegral_comp hg
    have hm : μ i = torusIntervalProbability (a i) (b i) := by simp [μ, torusRectanglePartialMeasure]
    have hxi := hbox i List.mem_cons_self
    change ∫⁻ z, g z ∂Measure.pi μ ≤ torusAxesMax (i :: is) g x
    rw [← hsplit]
    change (∫⁻ z, (g ∘ E.symm) z ∂(μ i).prod (Measure.pi fun k => μ (i.succAbove k))) ≤ _
    rw [lintegral_prod _ (hg.comp E.symm.measurable).aemeasurable, hm]
    apply (lintegral_mono ?_).trans (torusIntervalProbability_lintegral_le_max
      (torusAxesMax is g ∘ (torusAxisCoordinates i).symm)
      ((measurable_torusAxesMax is hg).comp (torusAxisCoordinates i).symm.measurable)
      (torusAxisCoordinates i x) hxi.1 hxi.2)
    intro y
    have hh := (measurePreserving_piFinSuccAbove (ν y) i).symm.lintegral_comp hg
    have hdi : ν y i = Measure.dirac y := by
      simp [ν, F, E, Fin.insertNthEquiv_apply, torusRectanglePartialMeasure, (List.nodup_cons.mp hn).1]
    have hfy : F y = Function.update x i y := by
      funext j
      change Fin.insertNth (α := fun _ => UnitAddCircle) i y (fun k => x (i.succAbove k)) j = _
      induction j using i.succAboveCases with
      | x => simp
      | p k => simp [Fin.succAbove_ne]
    have he : (fun k : Fin d => μ (i.succAbove k)) = fun k => ν y (i.succAbove k) := by
      funext k
      simp [μ, ν, hfy, torusRectanglePartialMeasure, Fin.succAbove_ne]
    change (∫⁻ z, (g ∘ E.symm) z ∂(ν y i).prod (Measure.pi fun k => ν y (i.succAbove k))) = _ at hh
    rw [lintegral_prod _ (hg.comp E.symm.measurable).aemeasurable, hdi, lintegral_dirac, ← he] at hh
    change (∫⁻ u, (g ∘ E.symm) (y, u) ∂Measure.pi (fun k => μ (i.succAbove k))) ≤
      torusAxesMax is g (F y)
    rw [hh]
    apply ih (List.nodup_cons.mp hn).2 (F y)
    intro j hj
    have hij : j ≠ i := fun e => (List.nodup_cons.mp hn).1 (e ▸ hj)
    simpa only [hfy, Function.update_of_ne hij] using hbox j (List.mem_cons_of_mem _ hj)

set_option maxHeartbeats 600000 in
/-- Every ordinary real-endpoint rectangle mean is dominated by the
iterated coordinate maximal functions. The result uses the normalized
product of the one-dimensional interval measures. -/
theorem torusRectangle_mean_le_axesMax {d : ℕ} (a b : Fin (d + 1) → ℝ) (x : X d)
    (g : X d → ℝ≥0∞) (hg : Measurable g)
    (hbox : ∀ i, a i ≤ torusCoordinateLift (fun _ => x i) 0 ∧ torusCoordinateLift (fun _ => x i) 0 ≤ b i) :
    (∫⁻ z, g z ∂Measure.pi (fun i => torusIntervalProbability (a i) (b i))) ≤
      torusAxesMax (List.finRange (d + 1)) g x := by
  have he : torusRectanglePartialMeasure (List.finRange (d + 1)) a b x =
      fun i => torusIntervalProbability (a i) (b i) := by
    funext i
    exact ite_eq_left (List.mem_finRange i)
  rw [← he]
  exact lintegral_pi_intervalProbability_le_axesMax (List.finRange (d + 1)) (List.nodup_finRange _) a b g hg x
    (fun i _ => hbox i)

/-- The strong maximal function of a periodic torus function, using
measurable rectangular means with rational endpoints. -/
noncomputable def torusStrongMax {d : ℕ} (g : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ :=
  ⨆ a : Fin (d + 1) → ℚ, ⨆ b : Fin (d + 1) → ℚ,
    {x | ∀ i, (a i : ℝ) < torusCoordinateLift (fun _ => x i) 0 ∧
        torusCoordinateLift (fun _ => x i) 0 < (b i : ℝ)}.indicator
      (fun _ => ∫⁻ z, g z ∂Measure.pi (fun i => torusIntervalProbability (a i) (b i))) x

theorem measurable_torusStrongMax {d : ℕ} (g : X d → ℝ≥0∞) :
    Measurable (torusStrongMax g) := by
  apply Measurable.iSup
  intro a
  apply Measurable.iSup
  intro b
  apply measurable_const.indicator
  let A (i : Fin (d + 1)) := (fun x : X d => torusCoordinateLift (fun _ => x i) 0) ⁻¹' Ioo (a i : ℝ) (b i : ℝ)
  rw [show {x : X d | ∀ i, (a i : ℝ) < torusCoordinateLift (fun _ => x i) 0 ∧
        torusCoordinateLift (fun _ => x i) 0 < (b i : ℝ)} = ⋂ i, A i by ext x; simp [A]]
  apply MeasurableSet.iInter
  intro i
  have hcoord : Measurable (fun x : X d => torusCoordinateLift (fun _ => x i) 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable.comp
      (measurable_torusCoordinateLift.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply i))
  exact measurableSet_Ioo.preimage hcoord

theorem torusStrongMax_le_axesMax {d : ℕ} (g : X d → ℝ≥0∞) (hg : Measurable g) (x : X d) :
    torusStrongMax g x ≤ torusAxesMax (List.finRange (d + 1)) g x := by
  unfold torusStrongMax
  apply iSup_le
  intro a
  apply iSup_le
  intro b
  by_cases hx : x ∈ {y : X d | ∀ i, (a i : ℝ) < torusCoordinateLift (fun _ => y i) 0 ∧
      torusCoordinateLift (fun _ => y i) 0 < (b i : ℝ)}
  · rw [Set.indicator_of_mem hx]
    exact torusRectangle_mean_le_axesMax (fun i => a i) (fun i => b i) x g hg
      (fun i => ⟨(hx i).1.le, (hx i).2.le⟩)
  · rw [Set.indicator_of_notMem hx]
    exact zero_le


private def rectangleLength {d : ℕ} (a b : Fin (d + 1) → ℝ) : ℝ :=
  ∏ i, (b i - a i)

private def lineRectangle {d : ℕ} (a b : Fin (d + 1) → ℝ) : Set (Fin (d + 1) → Line) :=
  Set.pi Set.univ (fun i => lineInterval (a i) (b i))

private theorem torusRectangleProbability_eq_map {d : ℕ} (a b : Fin (d + 1) → ℝ)
    (hab : ∀ i, a i < b i) :
    Measure.pi (fun i => torusIntervalProbability (a i) (b i)) =
      (ENNReal.ofReal (rectangleLength a b))⁻¹ •
        Measure.map (fun x : Fin (d + 1) → Line => fun i => lineQuotient (x i))
          ((volume : Measure (Fin (d + 1) → Line)).restrict (lineRectangle a b)) := by
  let μ (i : Fin (d + 1)) := Measure.map lineQuotient (volume.restrict (lineInterval (a i) (b i)))
  haveI (i : Fin (d + 1)) : IsFiniteMeasure (μ i) := by
    constructor
    rw [show μ i = _ from rfl, Measure.map_apply measurable_lineQuotient MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, volume_lineInterval]
    exact ENNReal.ofReal_lt_top
  have he : Measure.map (fun x : Fin (d + 1) → Line => fun i => lineQuotient (x i))
      ((volume : Measure (Fin (d + 1) → Line)).restrict (lineRectangle a b)) = Measure.pi μ := by
    rw [show (volume : Measure (Fin (d + 1) → Line)) = Measure.pi (fun _ => volume) from volume_pi,
      lineRectangle, Measure.restrict_pi_pi]
    exact Measure.pi_map_pi (fun i => measurable_lineQuotient.aemeasurable)
  rw [he]
  have hl : ENNReal.ofReal (rectangleLength a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
    simp only [rectangleLength, ENNReal.ofReal_prod_of_nonneg (fun i _ => (sub_pos.mpr (hab i)).le)]
  have hs : ∏ i, (ENNReal.ofReal (b i - a i))⁻¹ = (ENNReal.ofReal (rectangleLength a b))⁻¹ := by
    rw [hl]
    induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, ENNReal.mul_inv
        (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))).ne') (Or.inl ENNReal.ofReal_ne_top)]
  apply Measure.pi_eq
  intro T hT
  rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← hs, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [torusIntervalProbability, smul_apply, smul_eq_mul]

/-- The probability formulation equals a normalized integral over the
ordinary lifted rectangle, including rectangles larger than one period. -/
theorem torusRectangle_mean_eq_lifted {d : ℕ} (a b : Fin (d + 1) → ℝ) (g : X d → ℝ≥0∞)
    (hg : Measurable g) (hab : ∀ i, a i < b i) :
    (∫⁻ z, g z ∂Measure.pi (fun i => torusIntervalProbability (a i) (b i))) =
      (ENNReal.ofReal (rectangleLength a b))⁻¹ *
        ∫⁻ y in lineRectangle a b, g (fun i => lineQuotient (y i)) := by
  have hm : Measurable (fun x : Fin (d + 1) → Line => fun i => lineQuotient (x i)) :=
    measurable_pi_iff.mpr (fun i => measurable_lineQuotient.comp (measurable_pi_apply i))
  rw [torusRectangleProbability_eq_map a b hab, lintegral_smul_measure, lintegral_map hg hm, smul_eq_mul]

/-- The rational representation of the strong maximal function dominates
every ordinary real-endpoint rectangle mean. -/
theorem torusRectangle_mean_le_strongMax {d : ℕ} (a b : Fin (d + 1) → ℝ) (x : X d)
    (g : X d → ℝ≥0∞) (hg : Measurable g) (hab : ∀ i, a i < b i)
    (hbox : ∀ i, a i ≤ torusCoordinateLift (fun _ => x i) 0 ∧ torusCoordinateLift (fun _ => x i) 0 ≤ b i) :
    (∫⁻ z, g z ∂Measure.pi (fun i => torusIntervalProbability (a i) (b i))) ≤ torusStrongMax g x := by
  rw [torusRectangle_mean_eq_lifted a b g hg hab]
  let M := torusStrongMax g x
  by_cases hM : M = ∞
  · change _ ≤ M
    rw [hM]
    exact le_top
  have hlen : 0 < rectangleLength a b := Finset.prod_pos (fun i _ => sub_pos.mpr (hab i))
  have heps (ε : ℝ) (hε : 0 < ε) : (∫⁻ y in lineRectangle a b, g (fun i => lineQuotient (y i))) ≤
      ENNReal.ofReal (∏ i, (b i - a i + ε)) * M := by
    choose α hα using fun i : Fin (d + 1) => exists_rat_btwn (show a i - ε / 2 < a i by linarith)
    choose β hβ using fun i : Fin (d + 1) => exists_rat_btwn (show b i < b i + ε / 2 by linarith)
    let a' : Fin (d + 1) → ℝ := fun i => α i
    let b' : Fin (d + 1) → ℝ := fun i => β i
    have hab' (i : Fin (d + 1)) : a' i < b' i := ((hα i).2.trans (hab i)).trans (hβ i).1
    have hlen' : 0 < rectangleLength a' b' := Finset.prod_pos (fun i _ => sub_pos.mpr (hab' i))
    have hsub : lineRectangle a b ⊆ lineRectangle a' b' := by
      intro y hy
      exact Set.mem_univ_pi.mpr (fun i => ⟨(hα i).2.trans ((Set.mem_univ_pi.mp hy i).1),
        (Set.mem_univ_pi.mp hy i).2.trans (hβ i).1⟩)
    have hbox' (i : Fin (d + 1)) : a' i < torusCoordinateLift (fun _ => x i) 0 ∧
        torusCoordinateLift (fun _ => x i) 0 < b' i :=
      ⟨(hα i).2.trans_le (hbox i).1, (hbox i).2.trans_lt (hβ i).1⟩
    have hmajor : (∫⁻ z, g z ∂Measure.pi (fun i => torusIntervalProbability (a' i) (b' i))) ≤ M := by
      unfold M torusStrongMax
      refine le_iSup_of_le α (le_iSup_of_le β ?_)
      rw [Set.indicator_of_mem hbox']
    rw [torusRectangle_mean_eq_lifted a' b' g hg hab'] at hmajor
    calc
      _ ≤ ∫⁻ y in lineRectangle a' b', g (fun i => lineQuotient (y i)) := lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal (rectangleLength a' b') * M :=
        (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hlen').ne' ENNReal.ofReal_ne_top).mp hmajor
      _ ≤ _ := by
        apply mul_le_mul' _ le_rfl
        apply ENNReal.ofReal_le_ofReal
        exact Finset.prod_le_prod₀ (f := fun i => b' i - a' i) (g := fun i => b i - a i + ε) (fun i _ => (sub_pos.mpr (hab' i)).le) (fun i _ => by
          have ha := (hα i).1
          have hb := (hβ i).2
          dsimp [a', b']
          linarith)
  have ht : Filter.Tendsto (fun n : ℕ => ∏ i, (b i - a i + 1 / ((n : ℝ) + 1))) Filter.atTop
      (𝓝 (rectangleLength a b)) := by
    apply tendsto_finsetProd
    intro i _
    simpa using (tendsto_const_nhds (x := b i - a i)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht' := (ENNReal.continuous_mul_const hM).continuousAt.tendsto.comp
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
  apply (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hlen).ne' ENNReal.ofReal_ne_top).mpr
  exact ge_of_tendsto ht' (Filter.Eventually.of_forall fun n => heps _ (one_div_pos.mpr (by positivity)))

end SparseGridCertificate
