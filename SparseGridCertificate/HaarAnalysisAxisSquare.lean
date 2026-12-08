import SparseGridCertificate.HaarAnalysisGenericSquare
import SparseGridCertificate.HaarAnalysisAxisBounds

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- The finite Haar square function along an arbitrary torus axis is
bounded by the input Lp norm, uniformly in the level cutoff. -/
theorem eLpNorm_torusAxisHaarSquare_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) (i : Fin (d + 1)) (N : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm (fun x => Real.sqrt (∑ j : Fin (N + 1),
      ‖torusAxisHaarProjection hp i j.val f x‖ ^ 2)) p volume ≤
      (3 * ENNReal.ofReal (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1))) * ‖f‖ₑ := by
  let C := 2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)
  have hr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hC : 0 ≤ C := by dsimp [C]; have := le_max_left p.toReal (p.toReal / (p.toReal - 1)); linarith
  apply eLpNorm_square_le_of_signed hp (N + 1) (fun j => torusAxisHaarProjection hp i j.val) C hC
  intro ω hω g
  let ε := extendSigns (N + 1) ω
  have hε : ∀ j, |ε j| = 1 := by
    intro j
    simp only [ε, extendSigns]
    split_ifs with h
    · exact hω ⟨j, h⟩
    · norm_num
  have h := norm_torusAxisSignedHaarLevels_le hp1 hp i ε hε N g
  have hsum (s : Finset ℕ) :
      (∑ j ∈ s, (ε j : ℂ) • torusAxisHaarProjection hp i j) g =
        ∑ j ∈ s, (ε j : ℂ) • torusAxisHaarProjection hp i j g := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [hj, ih]
  change ‖(∑ j ∈ Finset.range (N + 1), (ε j : ℂ) • torusAxisHaarProjection hp i j) g‖ ≤ _ at h
  rw [hsum] at h
  convert h using 1
  congr 1
  simp only [randomLpFamily, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < N + 1 := Finset.mem_range.mp hj
  simp [ε, extendSigns, hj']

/-- The one-axis square estimate extends to arbitrary finite vector-valued
families, uniformly in both the family size and Haar cutoff. -/
theorem eLpNorm_vectorTorusAxisHaarSquare_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) (n m : ℕ) (hm : 0 < m) (hpm : p ≤ (2 * m : ℕ))
    (i : Fin (d + 1)) (N : ℕ)
    (f : Fin n → Lp ℂ p (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    eLpNorm (fun x => Real.sqrt (∑ l : Fin n, ∑ j : Fin (N + 1),
      ‖torusAxisHaarProjection hp i j.val (f l) x‖ ^ 2)) p volume ≤
      (3 * (3 * ENNReal.ofReal (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1))) *
        (ENNReal.ofReal ((m : ℝ) ^ m)) ^ (1 / (2 * m : ℝ))) *
      eLpNorm (fun x => Real.sqrt (∑ l : Fin n, ‖f l x‖ ^ 2)) p volume := by
  exact eLpNorm_vectorSquare_le n m hm hpm
    (fun j : Fin (N + 1) => torusAxisHaarProjection hp i j.val)
    (3 * ENNReal.ofReal (2 * (max p.toReal (p.toReal / (p.toReal - 1)) - 1)))
    (fun g => eLpNorm_torusAxisHaarSquare_le hp1 hp i N g) f

end
end SparseGridCertificate
