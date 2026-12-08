import SparseGridCertificate.HaarAnalysisPointwiseTorus
import SparseGridCertificate.TensorDirectionalMaximal
import TauCeti.MeasureTheory.Function.Lp.Curry

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 1200000

/-- The measure-preserving map from the closed unit interval to the
one-coordinate torus. -/
def intervalToCircleTorus (x : I) : CircleTorus := fun _ => intervalToCircle x

theorem measurePreserving_intervalToCircleTorus :
    MeasurePreserving intervalToCircleTorus (volume : Measure I) (volume : Measure CircleTorus) := by
  have h := (measurePreserving_funUnique (volume : Measure UnitAddCircle) (Fin 1)).symm
  exact h.comp measurePreserving_intervalToCircle

theorem measurable_circlePointInterval : Measurable circlePointInterval := by
  apply Measurable.subtype_mk
  exact measurable_subtypeVal.comp ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
    (measurable_pi_apply 0))

theorem circlePointInterval_intervalToCircleTorus_ae :
    (circlePointInterval ∘ intervalToCircleTorus) =ᵐ[(volume : Measure I)] id := by
  have hne : ∀ᵐ (x : I) ∂(volume : Measure I), x ≠ 1 := by
    rw [ae_iff]
    simpa using (measure_singleton (1 : I))
  filter_upwards [hne] with x hx
  have hx' : (x : ℝ) < 1 := by
    have h : (x : ℝ) ≠ 1 := by intro h; apply hx; exact Subtype.ext h
    exact lt_of_le_of_ne x.property.2 h
  apply Subtype.ext
  have hmem : (x : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ⟨x.property.1, hx'⟩
  change ((AddCircle.equivIco (1 : ℝ) 0 ((x : ℝ) : UnitAddCircle) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ) = (x : ℝ)
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) hmem)

theorem measurePreserving_circlePointInterval :
    MeasurePreserving circlePointInterval (volume : Measure CircleTorus) (volume : Measure I) := by
  refine ⟨measurable_circlePointInterval, ?_⟩
  rw [← measurePreserving_intervalToCircleTorus.map_eq,
    Measure.map_map measurable_circlePointInterval measurePreserving_intervalToCircleTorus.measurable,
    Measure.map_congr circlePointInterval_intervalToCircleTorus_ae, Measure.map_id]

/-- The circle version of an interval Lp operator, transported through the
measure-preserving almost-everywhere inverse. -/
def circleHaarOperator {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : Lp ℂ p (volume : Measure I) →L[ℂ] Lp ℂ p (volume : Measure I)) :
    Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus) :=
  (Lp.compMeasurePreservingₗᵢ ℂ circlePointInterval measurePreserving_circlePointInterval).toContinuousLinearMap.comp
    (L.comp (Lp.compMeasurePreservingₗᵢ ℂ intervalToCircleTorus measurePreserving_intervalToCircleTorus).toContinuousLinearMap)

/-- The circle Haar operator has the same upper operator norm as its interval source. -/
theorem norm_circleHaarOperator_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : Lp ℂ p (volume : Measure I) →L[ℂ] Lp ℂ p (volume : Measure I))
    (f : Lp ℂ p (volume : Measure CircleTorus)) :
    ‖circleHaarOperator L f‖ ≤ ‖L‖ * ‖f‖ := by
  change ‖Lp.compMeasurePreserving circlePointInterval measurePreserving_circlePointInterval
    (L (Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus f))‖ ≤ _
  rw [Lp.norm_compMeasurePreserving]
  calc
    _ ≤ ‖L‖ * ‖Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus f‖ :=
      L.le_opNorm _
    _ = _ := by rw [Lp.norm_compMeasurePreserving]

/-- Lift a circle operator to the first factor of the circle-times-torus
product through the Lp Fubini isometry. -/
def circleFirstLift {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (L : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus)) :
    Lp ℂ p ((volume : Measure CircleTorus).prod (volume : Measure (UnitAddTorus (Fin d)))) →L[ℂ]
      Lp ℂ p ((volume : Measure CircleTorus).prod (volume : Measure (UnitAddTorus (Fin d)))) :=
  let μ := (volume : Measure CircleTorus)
  let ν := (volume : Measure (UnitAddTorus (Fin d)))
  let E := Lp.curryEquiv ℂ ℂ ν μ hp
  let Sin : Lp ℂ p (μ.prod ν) →ₗᵢ[ℂ] Lp ℂ p (ν.prod μ) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap
  let Sout : Lp ℂ p (ν.prod μ) →ₗᵢ[ℂ] Lp ℂ p (μ.prod ν) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap
  Sout.toContinuousLinearMap.comp
    (E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((L.compLpL p ν).comp (E.toContinuousLinearEquiv.toContinuousLinearMap.comp Sin.toContinuousLinearMap)))

/-- Conjugate a one-coordinate circle operator to any chosen torus axis. -/
def torusAxisOperator {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (i : Fin (d + 1))
    (L : Lp ℂ p (volume : Measure CircleTorus) →L[ℂ] Lp ℂ p (volume : Measure CircleTorus)) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) :=
  let E := torusAxisCoordinates i
  let hE := measurePreserving_torusAxisCoordinates i
  (Lp.compMeasurePreservingₗᵢ ℂ E hE).toContinuousLinearMap.comp
    ((circleFirstLift hp L).comp (Lp.compMeasurePreservingₗᵢ ℂ E.symm hE.symm).toContinuousLinearMap)

/-- The actual Lp dyadic average along a chosen torus axis. -/
def torusAxisDyadicAverage {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (i : Fin (d + 1)) (j : ℕ) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) :=
  torusAxisOperator hp i (circleHaarOperator (dyadicAverage j))

/-- The actual Lp Haar block along a chosen torus axis. -/
def torusAxisHaarProjection {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (i : Fin (d + 1)) (j : ℕ) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) :=
  match j with
  | 0 => torusAxisDyadicAverage hp i 0
  | n + 1 => torusAxisDyadicAverage hp i (n + 1) - torusAxisDyadicAverage hp i n

@[simp] theorem torusAxisHaarProjection_zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) :
    torusAxisHaarProjection hp i 0 = torusAxisDyadicAverage hp i 0 := rfl

@[simp] theorem torusAxisHaarProjection_succ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (j : ℕ) :
    torusAxisHaarProjection hp i (j + 1) =
      torusAxisDyadicAverage hp i (j + 1) - torusAxisDyadicAverage hp i j := rfl

/-- Tensor Haar projection formed by composing the selected axis blocks. -/
def torusTensorHaarProjection {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (axes : List (Fin (d + 1))) (levels : Fin (d + 1) → ℕ) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) :=
  axes.foldr (fun i L => (torusAxisHaarProjection hp i (levels i)).comp L) (ContinuousLinearMap.id ℂ _)

/-- The transported one-dimensional Lp projection agrees almost everywhere
with the torus cell mean of its input representative. -/
theorem circleHaarOperator_dyadicAverage_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (j : ℕ) (f : Lp ℂ p (volume : Measure CircleTorus)) :
    circleHaarOperator (dyadicAverage j) f =ᵐ[(volume : Measure CircleTorus)] fun t =>
      torusCellAverage j (fun z => f (fun _ => z)) (t 0) := by
  let A := Lp.compMeasurePreserving intervalToCircleTorus measurePreserving_intervalToCircleTorus f
  let B := dyadicAverage j A
  let g (z : UnitAddCircle) := f (fun _ => z)
  have hg : AEStronglyMeasurable g (volume : Measure UnitAddCircle) := by
    have H : Measurable (fun z : UnitAddCircle => ((fun _ : Fin 1 => z) : CircleTorus)) := by
      apply measurable_pi_iff.mpr
      intro i
      exact measurable_id
    exact (Lp.stronglyMeasurable f).measurable.comp H |>.aestronglyMeasurable
  have hA : A =ᵐ[(volume : Measure I)] g ∘ intervalToCircle := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f measurePreserving_intervalToCircleTorus] with x hx
    exact hx
  have hB := dyadicAverage_ae_eq_average_of_ae_eq j A hA
  have hx : ∀ᵐ (x : I) ∂(volume : Measure I), (x : ℝ) < 1 := by
    have hne : ∀ᵐ (x : I) ∂(volume : Measure I), x ≠ 1 := by
      rw [ae_iff]
      simpa using (measure_singleton (1 : I))
    filter_upwards [hne] with x hx
    have hx' : (x : ℝ) ≠ 1 := by intro h; apply hx; exact Subtype.ext h
    exact lt_of_le_of_ne x.property.2 hx'
  have hcell : B =ᵐ[(volume : Measure I)] fun x => torusCellAverage j g (intervalToCircle x) := by
    filter_upwards [hB, hx] with x hB hx
    change B x = intervalCellValue j (g ∘ intervalToCircle) x at hB
    rw [hB]
    exact intervalCellValue_eq_torusCellAverage j g hg x hx
  have h1 := Lp.coeFn_compMeasurePreserving B measurePreserving_circlePointInterval
  have h2 := measurePreserving_circlePointInterval.quasiMeasurePreserving.ae_eq_comp hcell
  filter_upwards [h1, h2] with t h1 h2
  change (Lp.compMeasurePreserving circlePointInterval measurePreserving_circlePointInterval B) t = _
  rw [h1, h2]
  simp only [Function.comp_def, intervalToCircle_circlePointInterval, g]

/-- The lifted circle dyadic projection acts by cell averages on almost
every section of the other coordinates. -/
theorem circleFirstLift_dyadicAverage_ae_ae {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (j : ℕ)
    (f : Lp ℂ p ((volume : Measure CircleTorus).prod (volume : Measure (UnitAddTorus (Fin d))))) :
    ∀ᵐ r ∂(volume : Measure (UnitAddTorus (Fin d))), ∀ᵐ t ∂(volume : Measure CircleTorus),
      circleFirstLift hp (circleHaarOperator (dyadicAverage j)) f (t, r) =
        torusCellAverage j (fun z => f (fun _ => z, r)) (t 0) := by
  let μ := (volume : Measure CircleTorus)
  let ν := (volume : Measure (UnitAddTorus (Fin d)))
  let sf : Lp ℂ p (ν.prod μ) := Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap f
  let E := Lp.curryEquiv ℂ ℂ ν μ hp
  let L := circleHaarOperator (p := p) (dyadicAverage j)
  let B := L.compLpL p ν (E sf)
  let out : Lp ℂ p (ν.prod μ) := E.symm B
  have hsf : sf =ᵐ[ν.prod μ] f ∘ Prod.swap :=
    Lp.coeFn_compMeasurePreserving f Measure.measurePreserving_swap
  have hf : ∀ᵐ r ∂ν, ∀ᵐ t ∂μ, E sf r t = f (t, r) := by
    have H := Lp.ae_ae_curryₗᵢ_apply ℂ hp sf
    have H' := Measure.ae_ae_of_ae_prod hsf
    filter_upwards [H, H'] with r H H'
    filter_upwards [H, H'] with t H H'
    exact H.trans H'
  have hb : B =ᵐ[ν] fun r => L (E sf r) := L.coeFn_compLpL (E sf)
  have hout : ∀ᵐ r ∂ν, ∀ᵐ t ∂μ, B r t = out (r, t) := by
    simpa only [B, E, out] using Lp.ae_ae_curryEquiv_symm_apply ℂ hp B
  have hswap : circleFirstLift hp L f =ᵐ[μ.prod ν] fun z => out z.swap := by
    change Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap out =ᵐ[μ.prod ν] _
    exact Lp.coeFn_compMeasurePreserving out Measure.measurePreserving_swap
  have hswap' : ∀ᵐ r ∂ν, ∀ᵐ t ∂μ, circleFirstLift hp L f (t, r) = out (r, t) := by
    have H := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hswap
    simpa only [Function.comp_def, Prod.swap_prod_mk, Prod.swap_swap] using Measure.ae_ae_of_ae_prod H
  filter_upwards [hf, hb, hout, hswap'] with r hfr hbr hor hsr
  have havg := circleHaarOperator_dyadicAverage_ae j (E sf r)
  have hfr' : (fun z : UnitAddCircle => E sf r (fun _ => z)) =ᵐ[(volume : Measure UnitAddCircle)]
      (fun z => f (fun _ => z, r)) := by
    have H := (measurePreserving_funUnique (volume : Measure UnitAddCircle) (Fin 1)).symm.quasiMeasurePreserving.ae hfr
    exact H
  rw [hbr] at hor
  filter_upwards [havg, hor, hsr] with t ht ho hs
  rw [hs, ← ho, ht]
  unfold torusCellAverage
  exact average_congr (ae_restrict_of_ae hfr')

/-- The actual torus axis dyadic average is the corresponding cell mean of
almost every one-coordinate Lp section, in axis coordinates. -/
theorem torusAxisDyadicAverage_ae_ae_cellMean {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (j : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ∀ᵐ r ∂(volume : Measure (UnitAddTorus (Fin d))), ∀ᵐ t ∂(volume : Measure CircleTorus),
      torusAxisDyadicAverage hp i j f ((torusAxisCoordinates i).symm (t, r)) =
        torusCellAverage j (fun z => f ((torusAxisCoordinates i).symm (fun _ => z, r))) (t 0) := by
  let E := torusAxisCoordinates i
  let hE := measurePreserving_torusAxisCoordinates i
  let μ := (volume : Measure CircleTorus)
  let ν := (volume : Measure (UnitAddTorus (Fin d)))
  let Q : Lp ℂ p (μ.prod ν) := Lp.compMeasurePreserving E.symm hE.symm f
  let P := circleFirstLift hp (circleHaarOperator (p := p) (dyadicAverage j)) Q
  have hQ : Q =ᵐ[μ.prod ν] f ∘ E.symm := Lp.coeFn_compMeasurePreserving f hE.symm
  have hQsec : ∀ᵐ r ∂ν, ∀ᵐ t ∂μ, Q (t, r) = f (E.symm (t, r)) := by
    have H := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hQ
    simpa only [Function.comp_def, Prod.swap_prod_mk] using Measure.ae_ae_of_ae_prod H
  have hP : torusAxisDyadicAverage hp i j f =ᵐ[volume] P ∘ E := by
    change Lp.compMeasurePreserving E hE P =ᵐ[volume] _
    exact Lp.coeFn_compMeasurePreserving P hE
  have hPsec : ∀ᵐ r ∂ν, ∀ᵐ t ∂μ,
      torusAxisDyadicAverage hp i j f (E.symm (t, r)) = P (t, r) := by
    have H := hE.symm.quasiMeasurePreserving.ae_eq_comp hP
    have H' := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp H
    filter_upwards [Measure.ae_ae_of_ae_prod H'] with r Hr
    filter_upwards [Hr] with t Hrt
    change torusAxisDyadicAverage hp i j f (E.symm (t, r)) = P (E (E.symm (t, r))) at Hrt
    simpa only [E.apply_symm_apply] using Hrt
  have havg := circleFirstLift_dyadicAverage_ae_ae hp j Q
  filter_upwards [hQsec, hPsec, havg] with r hQr hPr har
  have hQcircle : (fun z : UnitAddCircle => Q (fun _ => z, r)) =ᵐ[(volume : Measure UnitAddCircle)]
      fun z => f (E.symm (fun _ => z, r)) := by
    have H := (measurePreserving_funUnique (volume : Measure UnitAddCircle) (Fin 1)).symm.quasiMeasurePreserving.ae hQr
    exact H
  filter_upwards [hPr, har] with t hp' ha'
  rw [hp', ha']
  unfold torusCellAverage
  exact average_congr (ae_restrict_of_ae hQcircle)

/-- The axis cell-mean formula can use any almost-everywhere representative,
including a finite dyadic table function. -/
theorem torusAxisDyadicAverage_ae_ae_cellMean_of_ae {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (j : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))))
    {g : UnitAddTorus (Fin (d + 1)) → ℂ} (hfg : f =ᵐ[volume] g) :
    ∀ᵐ r ∂(volume : Measure (UnitAddTorus (Fin d))), ∀ᵐ t ∂(volume : Measure CircleTorus),
      torusAxisDyadicAverage hp i j f ((torusAxisCoordinates i).symm (t, r)) =
        torusCellAverage j (fun z => g ((torusAxisCoordinates i).symm (fun _ => z, r))) (t 0) := by
  let E := torusAxisCoordinates i
  have h := (measurePreserving_torusAxisCoordinates i).symm.quasiMeasurePreserving.ae_eq_comp hfg
  have h' := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp h
  have hsec : ∀ᵐ r ∂(volume : Measure (UnitAddTorus (Fin d))), ∀ᵐ t ∂(volume : Measure CircleTorus),
      f (E.symm (t, r)) = g (E.symm (t, r)) := by
    simpa only [Function.comp_def, Prod.swap_prod_mk] using Measure.ae_ae_of_ae_prod h'
  filter_upwards [hsec, torusAxisDyadicAverage_ae_ae_cellMean hp i j f] with r hr hmean
  have hcircle : (fun z : UnitAddCircle => f (E.symm (fun _ => z, r))) =ᵐ[(volume : Measure UnitAddCircle)]
      fun z => g (E.symm (fun _ => z, r)) :=
    (measurePreserving_funUnique (volume : Measure UnitAddCircle) (Fin 1)).symm.quasiMeasurePreserving.ae hr
  filter_upwards [hmean] with t ht
  rw [ht]
  unfold torusCellAverage
  exact average_congr (ae_restrict_of_ae hcircle)

end
end SparseGridCertificate
