import SparseGridCertificate.PeriodicMaximal

open MeasureTheory Set
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- The half-open lift of a one-coordinate torus point. -/
noncomputable def torusCoordinateLift (t : UnitAddTorus (Fin 1)) : Line :=
  WithLp.toLp 2 fun i => (AddCircle.equivIco (1 : ℝ) 0 (t i) : ℝ)

theorem measurable_torusCoordinateLift : Measurable torusCoordinateLift := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  have he : Measurable (fun t : UnitAddTorus (Fin 1) => t i) := measurable_pi_apply i
  exact measurable_subtypeVal.comp ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp he)

theorem quotientProj_torusCoordinateLift (t : UnitAddTorus (Fin 1)) :
    Torus.quotientProj (torusCoordinateLift t) = t := by
  funext i
  exact AddCircle.coe_equivIco

theorem torusCoordinateLift_quotientProj_ae :
    (fun x : Line => torusCoordinateLift (Torus.quotientProj x)) =ᵐ[
      volume.restrict (Torus.periodBox (0 : Fin 1 → ℝ))] id := by
  have hn : ∀ᵐ x : Line ∂(volume.restrict (Torus.periodBox (0 : Fin 1 → ℝ))),
      x ≠ WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) :=
    Measure.ae_ne _ _
  filter_upwards [ae_restrict_mem (Torus.measurableSet_periodBox (0 : Fin 1 → ℝ)), hn] with x hx hne
  have hbox : x 0 ∈ Ioc (0 : ℝ) 1 := by
    simpa [Torus.periodBox] using hx 0
  have h1 : x 0 < 1 := lt_of_le_of_ne hbox.2 (fun h => hne (by
    apply (WithLp.equiv 2 _).injective
    funext i
    fin_cases i
    exact h))
  have hl (i : Fin 1) : x i ∈ Ico (0 : ℝ) (0 + 1) := by
    fin_cases i
    exact ⟨hbox.1.le, by simpa using h1⟩
  apply (WithLp.equiv 2 _).injective
  funext i
  change (AddCircle.equivIco (1 : ℝ) 0 ((x i : ℝ) : UnitAddCircle) : ℝ) = x i
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (hl i))

/-- The noncentered maximal function of a coordinate of a periodic family,
with the other variables treated as parameters. -/
noncomputable def torusCoordinateMax {Z : Type*} (g : UnitAddTorus (Fin 1) × Z → ℝ≥0∞)
    (w : UnitAddTorus (Fin 1) × Z) : ℝ≥0∞ :=
  rationalIntervalMax (fun y => g (Torus.quotientProj y, w.2)) (torusCoordinateLift w.1)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem measurable_torusCoordinateMax {Z : Type*} [MeasurableSpace Z]
    {g : UnitAddTorus (Fin 1) × Z → ℝ≥0∞} (hg : Measurable g) :
    Measurable (torusCoordinateMax g) := by
  have hp : Measurable (fun w : Line × Z => (Torus.quotientProj w.1, w.2)) :=
    (Torus.measurable_quotientProj.comp measurable_fst).prodMk measurable_snd
  have hFam : Measurable (fun w : Line × Z =>
      rationalIntervalMax (fun y => g (Torus.quotientProj y, w.2)) w.1) :=
    measurable_rationalIntervalMax_family (Z := Z)
      (g := fun w : Line × Z => g (Torus.quotientProj w.1, w.2)) (hg.comp hp)
  let emb (w : UnitAddTorus (Fin 1) × Z) : Line × Z := (torusCoordinateLift w.1, w.2)
  have hemb : Measurable emb := (measurable_torusCoordinateLift.comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun w : Line × Z =>
    rationalIntervalMax (fun y => g (Torus.quotientProj y, w.2)) w.1) ∘ emb)
  exact hFam.comp hemb

private theorem centeredMax_le_rationalIntervalMax (g : Line → ℝ≥0∞) (x : Line) :
    Rd.maximalFunction g x ≤ rationalIntervalMax g x := by
  unfold Rd.maximalFunction
  apply iSup₂_le
  intro r hr
  rw [line_ball_eq_interval, line_ball_eq_interval, volume_lineInterval]
  have hvol : x 0 + r - (x 0 - r) = (0 : Line) 0 + r - ((0 : Line) 0 - r) := by ring
  rw [← hvol]
  exact line_interval_average_le_rationalMax g x (a := x 0 - r) (b := x 0 + r)
    (by linarith) (by linarith) (by linarith)

/-- The periodic noncentered maximal value dominates the centered maximal
function at the half-open lift. -/
theorem maximalFunction_le_torusCoordinateMax {Z : Type*}
    (g : UnitAddTorus (Fin 1) × Z → ℝ≥0∞) (w : UnitAddTorus (Fin 1) × Z) :
    Rd.maximalFunction (fun y => g (Torus.quotientProj y, w.2)) (torusCoordinateLift w.1) ≤
      torusCoordinateMax g w :=
  centeredMax_le_rationalIntervalMax _ _

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Fefferman–Stein for one torus coordinate of a product, in the actual
torus product measure. The endpoint (q=∞) is included. -/
theorem torusCoordinateMax_sequence_bound {Z : Type*} [MeasurableSpace Z]
    {η : Measure Z} [SFinite η] {p q : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hq1 : 1 < q)
    (g : ℕ → UnitAddTorus (Fin 1) × Z → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    eLpNorm (fun w => ENNReal.lqNorm q (fun j => torusCoordinateMax (g j) w)) p
        (volume.prod η) ≤
      (2 * Torus.periodicFSConst (Fin 1) p q) *
        eLpNorm (fun w => ENNReal.lqNorm q (fun j => g j w)) p (volume.prod η) := by
  let η₀ := volume.restrict (Torus.periodBox (0 : Fin 1 → ℝ))
  let a (j : ℕ) (w : Line × Z) := rationalIntervalMax
    (fun y => g j (Torus.quotientProj y, w.2)) w.1
  let G (w : UnitAddTorus (Fin 1) × Z) := ENNReal.lqNorm q (fun j => torusCoordinateMax (g j) w)
  have hπ : Measurable (fun w : Line × Z => (Torus.quotientProj w.1, w.2)) :=
    (Torus.measurable_quotientProj.comp measurable_fst).prodMk measurable_snd
  have ha (j : ℕ) : Measurable (a j) :=
    measurable_rationalIntervalMax_family (Z := Z)
      (g := fun w : Line × Z => g j (Torus.quotientProj w.1, w.2)) ((hg j).comp hπ)
  have hG : Measurable G := measurable_lqNorm_comp
    (fun j => measurable_torusCoordinateMax (hg j)) q
  have hMP : MeasurePreserving (Prod.map Torus.quotientProj (id : Z → Z)) (η₀.prod η) (volume.prod η) :=
    (Torus.measurePreserving_quotientProj_periodBox (0 : Fin 1 → ℝ)).prod (MeasurePreserving.id η)
  have he : G ∘ Prod.map Torus.quotientProj (id : Z → Z) =ᵐ[η₀.prod η]
      (fun w => ENNReal.lqNorm q (fun j => a j w)) := by
    have hqmp : QuasiMeasurePreserving (Prod.fst : Line × Z → Line) (η₀.prod η) η₀ :=
      Measure.quasiMeasurePreserving_fst
    have hcoord : (fun w : Line × Z => torusCoordinateLift (Torus.quotientProj w.1)) =ᵐ[η₀.prod η]
        Prod.fst := hqmp.ae_eq_comp torusCoordinateLift_quotientProj_ae
    filter_upwards [hcoord] with w hw
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, G, torusCoordinateMax, hw, a]
  have hbound : eLpNorm (fun w : Line × Z => ENNReal.lqNorm q (fun j => a j w)) p
      (η₀.prod η) ≤ (2 * Torus.periodicFSConst (Fin 1) p q) *
        eLpNorm (fun w : UnitAddTorus (Fin 1) × Z => ENNReal.lqNorm q (fun j => g j w)) p (volume.prod η) :=
    periodic_slice_sequence_bound
    (d := Fin 1) (η := η) (C := 2) hp1 hp hq1 g hg a ha ENNReal.ofNat_ne_top
    (fun x z j => rationalIntervalMax_le_centered (fun y => g j (Torus.quotientProj y, z)) x)
  change eLpNorm G p (volume.prod η) ≤ _
  rw [← eLpNorm_comp_measurePreserving hG.aestronglyMeasurable hMP, eLpNorm_congr_ae he]
  exact hbound

end SparseGridCertificate
