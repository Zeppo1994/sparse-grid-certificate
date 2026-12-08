import SparseGridCertificate.TorusAxisSquareTensor

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- Tensor Haar projection indexed position-by-position by a level tuple. -/
def torusListHaarProjection {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (N : ℕ) : (axes : List (Fin (d + 1))) →
      HaarLevelTuple N axes.length →
        (Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1)))) →L[ℂ]
          Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :=
  torusListAxisProjection (torusAxisHaarProjection hp) N

/-- A dimension-independent constant for one vector-valued axis step. -/
def torusAxisVectorSquareConstant (p : ℝ≥0∞) (m : ℕ) : ℝ≥0∞ :=
  3 * (3 * ENNReal.ofReal (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1))) *
    (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ))

/-- The finite tensor Haar square over any list of torus axes satisfies a
uniform Lp estimate with one vector-square constant per axis. -/
theorem eLpNorm_torusListHaarSquare_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) (m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ))
    (N : ℕ) (axes : List (Fin (d + 1)))
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm (fun x => Real.sqrt (∑ levels : HaarLevelTuple N axes.length,
      ‖torusListHaarProjection hp N axes levels f x‖ ^ 2)) p volume ≤
        (torusAxisVectorSquareConstant p m) ^ axes.length * ‖f‖ₑ :=
  eLpNorm_torusListAxisSquare_le (torusAxisHaarProjection hp) (torusAxisVectorSquareConstant p m)
    N axes (fun i n u => eLpNorm_vectorTorusAxisHaarSquare_le hp1 hp n m hm hpm i N u) f

/-- The all-axis finite tensor Haar square estimate extends to finite
families, uniformly in the family size and level cutoff. -/
theorem eLpNorm_vectorTorusListHaarSquare_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) (n m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ))
    (N : ℕ) (axes : List (Fin (d + 1)))
    (f : Fin n → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm (fun x => Real.sqrt (∑ l : Fin n, ∑ levels : HaarLevelTuple N axes.length,
      ‖torusListHaarProjection hp N axes levels (f l) x‖ ^ 2)) p volume ≤
      (3 * (torusAxisVectorSquareConstant p m) ^ axes.length *
        (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ))) *
      eLpNorm (fun x => Real.sqrt (∑ l : Fin n, ‖f l x‖ ^ 2)) p volume := by
  exact eLpNorm_vectorSquare_le n m hm hpm
    (fun levels : HaarLevelTuple N axes.length => torusListHaarProjection hp N axes levels)
    ((torusAxisVectorSquareConstant p m) ^ axes.length)
    (fun g => eLpNorm_torusListHaarSquare_le hp1 hp m hm hpm N axes g) f

/-- The all-axis square constant is finite for every positive moment order. -/
theorem torusAxisVectorSquareConstant_ne_top (p : ℝ≥0∞) {m : ℕ} (hm : 0 < m) :
    torusAxisVectorSquareConstant p m ≠ ∞ := by
  unfold torusAxisVectorSquareConstant
  apply ENNReal.mul_ne_top
  · exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  · apply ENNReal.rpow_ne_top_of_nonneg
    · positivity
    · exact ENNReal.ofReal_ne_top

/-- The positional tensor projection is the same actual operator as the
axis-indexed tensor projection when their levels agree. -/
theorem torusListHaarProjection_eq_torusTensorHaarProjection
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (N : ℕ)
    (axes : List (Fin (d + 1))) (levels : Fin (d + 1) → Fin (N + 1)) :
    torusListHaarProjection hp N axes (haarLevelTupleOfAxes N axes levels) =
      torusTensorHaarProjection hp axes (fun i => (levels i).val) :=
  torusListAxisProjection_eq_fold (torusAxisHaarProjection hp) N axes levels

/-- The finite all-dimensional Haar square estimate in the public
axis-indexed rectangular level coordinates. -/
theorem eLpNorm_torusTensorHaarSquare_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) (m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ))
    (N : ℕ) (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm (fun x => Real.sqrt (∑ levels : Fin (d + 1) → Fin (N + 1),
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) (fun i => (levels i).val) f x‖ ^ 2)) p volume ≤
        (torusAxisVectorSquareConstant p m) ^ (d + 1) * ‖f‖ₑ :=
  eLpNorm_torusTensorAxisSquare_le (torusAxisHaarProjection hp) (torusAxisVectorSquareConstant p m)
    N (fun i n u => eLpNorm_vectorTorusAxisHaarSquare_le hp1 hp n m hm hpm i N u) f

/-- The all-axis rectangular tensor Haar square estimate for finite
families, expressed in public axis-indexed level coordinates. -/
theorem eLpNorm_vectorTorusTensorHaarSquare_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) (n m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ))
    (N : ℕ) (f : Fin n → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm (fun x => Real.sqrt (∑ l : Fin n, ∑ levels : Fin (d + 1) → Fin (N + 1),
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) (fun i => (levels i).val) (f l) x‖ ^ 2)) p volume ≤
      (3 * (torusAxisVectorSquareConstant p m) ^ (d + 1) *
        (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ))) *
      eLpNorm (fun x => Real.sqrt (∑ l : Fin n, ‖f l x‖ ^ 2)) p volume := by
  exact eLpNorm_vectorSquare_le n m hm hpm
    (fun levels : Fin (d + 1) → Fin (N + 1) =>
      torusTensorHaarProjection hp (List.finRange (d + 1)) (fun i => (levels i).val))
    ((torusAxisVectorSquareConstant p m) ^ (d + 1))
    (fun g => eLpNorm_torusTensorHaarSquare_le hp1 hp m hm hpm N g) f

/-- The full countable tensor Haar square is Lp-bounded in arbitrary finite
dimension, with a constant depending only on p and the dimension. -/
theorem eLpNorm_torusTensorHaarSquare_tsum_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) (m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ))
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm (fun x => (∑' u : Fin (d + 1) → ℕ,
      ‖torusTensorHaarProjection hp (List.finRange (d + 1)) u f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      (torusAxisVectorSquareConstant p m) ^ (d + 1) * ‖f‖ₑ :=
  eLpNorm_torusSquare_tsum_le_of_rectangles
    (fun k => torusTensorHaarProjection hp (List.finRange (d + 1)) k f)
    (fun _ => Lp.aestronglyMeasurable _) (fun N => eLpNorm_torusTensorHaarSquare_le hp1 hp m hm hpm N f)

end
end SparseGridCertificate
