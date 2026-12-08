import SparseGridCertificate.TensorHaarCommute

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- Axis dyadic averages agree across exponents for Lp classes with the
same almost-everywhere representative. -/
theorem torusAxisDyadicAverage_ae_eq_of_ae_eq {d : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (i : Fin (d + 1)) (j : ℕ)
    {f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))}
    {g : Lp ℂ q (volume : Measure (UnitAddTorus (Fin (d + 1))))}
    (hfg : f =ᵐ[volume] g) : torusAxisDyadicAverage hp i j f =ᵐ[volume] torusAxisDyadicAverage hq i j g := by
  have hm : AEStronglyMeasurable (torusAxisCellAverage i j f)
      (volume : Measure (UnitAddTorus (Fin (d + 1)))) :=
    (measurable_torusAxisCellAverage i j (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  have hf := torusAxisDyadicAverage_ae_cellAverage hp i j f Filter.EventuallyEq.rfl hm
  have hg := torusAxisDyadicAverage_ae_cellAverage hq i j g hfg.symm hm
  exact hf.trans hg.symm

/-- Axis Haar blocks agree across exponents on common representatives. -/
theorem torusAxisHaarProjection_ae_eq_of_ae_eq {d : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (i : Fin (d + 1)) (j : ℕ)
    {f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))}
    {g : Lp ℂ q (volume : Measure (UnitAddTorus (Fin (d + 1))))}
    (hfg : f =ᵐ[volume] g) : torusAxisHaarProjection hp i j f =ᵐ[volume] torusAxisHaarProjection hq i j g := by
  cases j with
  | zero => exact torusAxisDyadicAverage_ae_eq_of_ae_eq hp hq i 0 hfg
  | succ j =>
    have h1 := torusAxisDyadicAverage_ae_eq_of_ae_eq hp hq i (j + 1) hfg
    have h0 := torusAxisDyadicAverage_ae_eq_of_ae_eq hp hq i j hfg
    have hp' := Lp.coeFn_sub (torusAxisDyadicAverage hp i (j + 1) f) (torusAxisDyadicAverage hp i j f)
    have hq' := Lp.coeFn_sub (torusAxisDyadicAverage hq i (j + 1) g) (torusAxisDyadicAverage hq i j g)
    filter_upwards [h1, h0, hp', hq'] with x h1 h0 hp' hq'
    change (torusAxisDyadicAverage hp i (j + 1) f - torusAxisDyadicAverage hp i j f) x = _ at hp'
    change (torusAxisDyadicAverage hq i (j + 1) g - torusAxisDyadicAverage hq i j g) x = _ at hq'
    change (torusAxisDyadicAverage hp i (j + 1) f - torusAxisDyadicAverage hp i j f) x =
      (torusAxisDyadicAverage hq i (j + 1) g - torusAxisDyadicAverage hq i j g) x
    rw [hp', hq']
    simp only [Pi.sub_apply, h1, h0]

/-- All-axis tensor Haar projections agree across Lp exponents whenever
the input functions agree almost everywhere. -/
theorem torusTensorHaarProjection_ae_eq_of_ae_eq {d : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (axes : List (Fin (d + 1))) (levels : Fin (d + 1) → ℕ)
    {f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))}
    {g : Lp ℂ q (volume : Measure (UnitAddTorus (Fin (d + 1))))}
    (hfg : f =ᵐ[volume] g) : torusTensorHaarProjection hp axes levels f =ᵐ[volume]
      torusTensorHaarProjection hq axes levels g := by
  induction axes generalizing f g with
  | nil => exact hfg
  | cons i axes ih =>
    change torusAxisHaarProjection hp i (levels i) (torusTensorHaarProjection hp axes levels f) =ᵐ[volume]
      torusAxisHaarProjection hq i (levels i) (torusTensorHaarProjection hq axes levels g)
    exact torusAxisHaarProjection_ae_eq_of_ae_eq hp hq i (levels i) (ih hfg)

end
end SparseGridCertificate
