import SparseGridCertificate.HaarAnalysisZeroFrequencyOverlap
import SparseGridCertificate.HaarAnalysisZeroNeighbor
import SparseGridCertificate.TrigZeroKernel
import FunctionSpaces.Torus.SquareFunction

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- A uniform smooth-convolution vector estimate gives the reverse sharp
Fourier square estimate on the one-dimensional torus. -/
theorem sharpFourierSquare_reverse_of_vector_bound {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) (B : ℝ≥0∞)
    (hvec : ∀ (g : ℕ → UnitAddTorus (Fin 1) → ℂ), (∀ j, Measurable (g j)) →
      eLpNorm (fun t => ENNReal.lqNorm 2 (fun j =>
        ‖Torus.periodicEconv (Rd.lpBlockKernel (V := EuclideanSpace ℝ (Fin 1)) j) (g j) t‖ₑ)) p volume ≤
      B * eLpNorm (fun t => ENNReal.lqNorm 2 (fun j => ‖g j t‖ₑ)) p volume)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin 1)))) :
    ‖f‖ₑ ≤ (Torus.periodicSquareSynthesisConst (Fin 1) p * (B * 2)) *
      eLpNorm (fun x => ENNReal.lqNorm 2 (fun j =>
        ‖fourierBlockLp p (fun _ : Fin 1 => j) f x‖ₑ)) p volume := by
  let P (j : ℕ) := fourierBlockLp p (fun _ : Fin 1 => j) f
  let G (j : ℕ) := P j + P (j+1)
  have hG (j : ℕ) : Measurable (G j : UnitAddTorus (Fin 1) → ℂ) :=
    (Lp.stronglyMeasurable (G j)).measurable
  have hvec' := hvec (fun j => G j) hG
  have hneighbor := eLpNorm_adjacentLpSum_square_le P
  have hcomp : (fun t : UnitAddTorus (Fin 1) => ENNReal.lqNorm 2 (fun j => ‖Torus.periodicBlockFun j f t‖ₑ)) =ᵐ[volume]
      (fun t => ENNReal.lqNorm 2 (fun j => ‖Torus.periodicEconv
        (Rd.lpBlockKernel (V := EuclideanSpace ℝ (Fin 1)) j) (G j) t‖ₑ)) := by
    have hj (j : ℕ) : Torus.periodicBlockFun j f =ᵐ[volume]
        Torus.periodicEconv (Rd.lpBlockKernel (V := EuclideanSpace ℝ (Fin 1)) j) (G j) := by
      have h := Torus.periodicLpBlock_ae_eq_periodicBlockFun hp j f
      rw [periodicLpBlock_eq_adjacent_sharpBlocks hp j f] at h
      exact h.symm.trans (Torus.periodicLpBlock_ae_eq_periodicBlockFun hp j (G j))
    filter_upwards [ae_all_iff.2 hj] with x hx
    congr 1
    funext j
    rw [hx j]
  have h := Torus.enorm_le_periodicTriebelLizorkinNorm_zero_two hp1 hp f
  rw [Torus.periodicTriebelLizorkinNorm_zero_left, eLpNorm_congr_ae hcomp] at h
  exact h.trans ((mul_le_mul_right (hvec'.trans (mul_le_mul_right hneighbor B)) _).trans_eq (by ring))

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory
open scoped ENNReal TorusHaar
noncomputable section

/-- The one-dimensional sharp Fourier square controls the Lp norm for all
Banach exponents strictly between one and infinity. -/
theorem exists_sharpFourierSquare_reverse {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin 1)))),
      ‖f‖ₑ ≤ C * eLpNorm (fun x => ENNReal.lqNorm 2 (fun j =>
        ‖fourierBlockLp p (fun _ : Fin 1 => j) f x‖ₑ)) p volume := by
  obtain ⟨B, hB, hvec⟩ := periodicLpBlock_vector_le hp1 hp (show (1 : ℝ≥0∞) < 2 by norm_num)
  refine ⟨Torus.periodicSquareSynthesisConst (Fin 1) p * (B * 2),
    ENNReal.mul_ne_top (Torus.periodicSquareSynthesisConst_ne_top hp1 hp)
      (ENNReal.mul_ne_top hB ENNReal.ofNat_ne_top), ?_⟩
  intro f
  exact sharpFourierSquare_reverse_of_vector_bound hp1 hp B (fun g hg => hvec id g hg) f

end
end SparseGridCertificate
