import SparseGridCertificate.HaarAnalysisOverlapFinal

open MeasureTheory
open scoped ENNReal unitInterval TorusHaar
namespace SparseGridCertificate
noncomputable section
set_option maxHeartbeats 1500000

variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Finite-set form of the weighted torus Haar overlap inequality. -/
theorem exists_torusHaarFamily_finset_overlap_constant (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (U : ι → Finset (ℕ × ℕ)) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i)
      (f : ι → Lp 𝕜 p (volume : Measure (UnitAddTorus (Fin 2))))
      (B : ℝ), 0 ≤ B →
      (∀ u, ∑ i ∈ s.filter (fun i => u ∈ U i), w i ≤ B) →
      eLpNorm (tensorHaarFamily hp s U (fun i => torusToSquareLp (f i))) p
        ((volume : Measure I).prod (volume : Measure I)) ≤
        C * ENNReal.ofReal (Real.sqrt B) * eLpNorm (fun z =>
          Real.sqrt (∑ i ∈ s, ‖f i z‖ ^ 2 / w i)) p volume := by
  obtain ⟨C, hC, hbound⟩ := exists_torusHaarFamily_overlap_constant (𝕜 := 𝕜) hp1 hp
  refine ⟨C, hC, ?_⟩
  intro ι _ s U w hw f B hB hoverlap
  classical
  let e : Fin s.card ≃ {i // i ∈ s} := s.equivFin.symm
  have he {M : Type} [AddCommMonoid M] (g : ι → M) :
      (∑ i : Fin s.card, g (e i).1) = ∑ i ∈ s, g i := by
    calc
      _ = ∑ i : {i // i ∈ s}, g i.1 := e.sum_comp (fun i => g i.1)
      _ = _ := by simpa using Finset.sum_attach s g
  have h := hbound s.card (fun i => U (e i).1) (fun i => w (e i).1)
    (fun i => hw (e i).1 (e i).2) (fun i => f (e i).1) B hB (by
      intro u
      simpa only [Finset.sum_filter] using (show (∑ i : Fin s.card,
        if u ∈ U (e i).1 then w (e i).1 else 0) ≤ B by
          have hx := he (fun i => if u ∈ U i then w i else 0)
          simpa only [Finset.sum_filter] using hx.le.trans (by simpa only [Finset.sum_filter] using hoverlap u)))
  have hfamily : tensorHaarFamily hp Finset.univ (fun i => U (e i).1)
      (fun i => torusToSquareLp (f (e i).1)) =
      tensorHaarFamily hp s U (fun i => torusToSquareLp (f i)) := by
    unfold tensorHaarFamily
    exact he (fun i => ∑ u ∈ U i, tensorHaarBlock hp u.2 u.1 (torusToSquareLp (f i)))
  rw [hfamily] at h
  convert h using 1
  congr 2
  funext z
  exact congrArg Real.sqrt (he (fun i => ‖f i z‖ ^ 2 / w i)).symm

end
end SparseGridCertificate
