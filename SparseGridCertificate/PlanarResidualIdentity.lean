import SparseGridCertificate.PlanarCorrectionError
import SparseGridCertificate.PlanarSampling
import SparseGridCertificate.HaarAnalysisOverlap

open MeasureTheory
open scoped ENNReal TorusHaar unitInterval Classical

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)
private noncomputable abbrev ν : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)

/-- A finite sum of the actual dyadic tensor sampling pieces. -/
noncomputable def planarSamplingPartialSum (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) : X → ℂ :=
  ∑ v ∈ s, tensorSamplingPiece2 (v 0) (v 1) f

/-- The levels above the original sparse-grid cutoff. -/
def planarSamplingTailLevels (N : ℕ) (s : Finset (Fin 2 → ℕ)) : Finset (Fin 2 → ℕ) :=
  s.filter (fun v => N < ∑ i, v i)

theorem planarSamplingPartialSum_residual_eq (N : ℕ) (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) :
    planarSamplingPartialSum s f - sparseGridInterpolant2 N (planarSamplingPartialSum s f) =
      planarSamplingPartialSum (planarSamplingTailLevels N s) f := by
  have h := tensorSparseInterpolant_filter_partialSum (d := 2) (N := N) s f
  simp only [coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2, tensorSparseInterpolant_two_eq] at h
  unfold planarSamplingPartialSum planarSamplingTailLevels
  rw [h, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hv' : (∑ i, v i) ≤ N
  · rw [if_pos hv', if_neg (not_lt.mpr hv'), sub_self]
  · rw [if_neg hv', if_pos (lt_of_not_ge hv'), sub_zero]

theorem planarSamplingPartialSum_block_residual_eq (N : ℕ) {b : WhitneyBlock 2} (hb : b.Valid N)
    (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) :
    samplingBoxFilter N b (planarSamplingPartialSum s f - sparseGridInterpolant2 N (planarSamplingPartialSum s f)) =
      filteredSamplingSum N b (planarSamplingTailLevels N s) f := by
  funext x
  have h := samplingBoxFilter_tensorPiecePartialSum_residual hb s f x
  simp only [coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2, tensorSparseInterpolant_two_eq] at h
  unfold planarSamplingPartialSum filteredSamplingSum planarSamplingTailLevels
  rw [h, Finset.filter_filter, Finset.sum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : N < ∑ i, v i <;> by_cases hw : b.SamplingBoxInterval N v <;> simp [hv, hw]

private theorem haarBoxOfTable_sub (N : ℕ) (b : WhitneyBlock 2) (a c : DyadicTable (b.shape N)) (x : X) :
    haarBoxOfTable N b (a - c) x = haarBoxOfTable N b a x - haarBoxOfTable N b c x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ c, haarBoxOfTable_add, haarBoxOfTable_smul]
  ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The projected quadrature errors are genuine Haar projections of the
step functions represented by the difference tables. -/
noncomputable def planarProjectedQuadratureError (hp : p ≠ ∞) (N : ℕ)
    (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) : Lp ℂ p ν :=
  tensorHaarFamily hp (whitneyBlocks 2 N) (fun b => b.haarLevelBox N)
    (fun b => torusToSquareLp (dyadicTableLp (hammersleyErrorTable N b (filteredSamplingSum N b s f)) p))

/-- The part of the finite residual discarded by the ideal block correction. -/
noncomputable def planarNearResidual (hp : p ≠ ∞) (N : ℕ)
    (s : Finset (Fin 2 → ℕ)) (f : X → ℂ) : Lp ℂ p ν :=
  tensorHaarFamily hp s (nearHaarLevels N) (fun v => tensorSamplingPieceOnSquare p v f)

/-- The manuscript’s error identity, first on every finite sampling sum. -/
theorem planarCorrectionError_ae (hp : p ≠ ∞) (N : ℕ) (sources : Finset (Fin 2 → ℕ)) (f : X → ℂ) :
    let g := planarSamplingPartialSum sources f
    let s := planarSamplingTailLevels N sources
    ((g - correctedSparseGrid2 N g) ∘ squareToTorus) =ᵐ[ν]
      ⇑((planarNearResidual hp N s f - planarProjectedQuadratureError hp N s f) : Lp ℂ p ν) := by
  let g := planarSamplingPartialSum sources f
  let s := planarSamplingTailLevels N sources
  let F (b : WhitneyBlock 2) := filteredSamplingSum N b s f
  let Q (b : WhitneyBlock 2) := haarBoxOfTable N b (hammersleyAverageTable N b (F b))
  let A (b : WhitneyBlock 2) := haarBoxOfTable N b (exactDyadicTable (b.shape N) (F b))
  let E (b : WhitneyBlock 2) := haarBoxOfTable N b (hammersleyErrorTable N b (F b))
  let Near := planarNearResidual hp N s f
  let Quad := planarProjectedQuadratureError hp N s f
  let Far (b : WhitneyBlock 2) : Lp ℂ p ν :=
    ∑ v ∈ s.filter (b.SamplingBoxInterval N),
      ∑ u ∈ b.haarLevelBox N, tensorHaarBlock hp u.2 u.1 (tensorSamplingPieceOnSquare p v f)
  have he (b : WhitneyBlock 2) : Q b = A b + E b := by
    funext x
    change Q b x = A b x + haarBoxOfTable N b (_ - _) x
    rw [haarBoxOfTable_sub]
    change Q b x = A b x + (Q b x - A b x)
    abel
  have hQ (b : WhitneyBlock 2) (hb : b ∈ whitneyBlocks 2 N) :
      (E b ∘ squareToTorus) =ᵐ[ν]
        ⇑((∑ u ∈ b.haarLevelBox N, tensorHaarBlock hp u.2 u.1
          (torusToSquareLp (dyadicTableLp (hammersleyErrorTable N b (F b)) p))) : Lp ℂ p ν) :=
    (haarBoxOfTable_ae_eq_tensorHaar hp (mem_whitneyBlocks.mp hb) _).trans
      (Lp.coeFn_finsetSum _ _).symm
  have hA (b : WhitneyBlock 2) (hb : b ∈ whitneyBlocks 2 N) :
      (A b ∘ squareToTorus) =ᵐ[ν] Far b :=
    exact_block_correction_ae hp (mem_whitneyBlocks.mp hb) s f
  have hn : (∑ v ∈ s, tensorSamplingPieceOnSquare p v f) = Near + ∑ b ∈ whitneyBlocks 2 N, Far b :=
    finite_sampling_residual_partition hp N s f (fun v hv => (Finset.mem_filter.mp hv).2)
  have hu : (planarSamplingPartialSum s f ∘ squareToTorus) =ᵐ[ν]
      ⇑((∑ v ∈ s, tensorSamplingPieceOnSquare p v f) : Lp ℂ p ν) := by
    refine (Filter.EventuallyEq.trans ?_ (Lp.coeFn_finsetSum _ _).symm)
    have heq : planarSamplingPartialSum s f ∘ squareToTorus =
        ∑ v ∈ s, (tensorSamplingPiece2 (v 0) (v 1) f ∘ squareToTorus) := by
      funext x
      simp only [Function.comp_apply, planarSamplingPartialSum, Finset.sum_apply]
    rw [heq]
    exact eventuallyEq_sum fun v _ => (tensorSamplingPieceOnSquare_ae_eq p v f).symm
  rw [show (planarSamplingPartialSum s f ∘ squareToTorus) =
    ((g - sparseGridInterpolant2 N g) ∘ squareToTorus) by rw [planarSamplingPartialSum_residual_eq]] at hu
  rw [hn] at hu
  have hfarsum := eventuallyEq_sum hA
  have hquadsum := eventuallyEq_sum hQ
  have hcoeFar := Lp.coeFn_finsetSum (whitneyBlocks 2 N) Far
  have hcoeNear := Lp.coeFn_add Near (∑ b ∈ whitneyBlocks 2 N, Far b)
  have hcoeQuad := Lp.coeFn_finsetSum (whitneyBlocks 2 N) (fun b => ∑ u ∈ b.haarLevelBox N,
    tensorHaarBlock hp u.2 u.1 (torusToSquareLp (dyadicTableLp (hammersleyErrorTable N b (F b)) p)))
  have hcoeSub := Lp.coeFn_sub Near Quad
  have hR : (g - correctedSparseGrid2 N g) = g - sparseGridInterpolant2 N g - ∑ b ∈ whitneyBlocks 2 N, Q b := by
    funext x
    unfold correctedSparseGrid2
    simp only [whitneyCorrection2, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Finset.sum_apply]
    have hr (b : WhitneyBlock 2) (hb : b ∈ whitneyBlocks 2 N) :=
      planarSamplingPartialSum_block_residual_eq N (mem_whitneyBlocks.mp hb) sources f
    have heq : (∑ b ∈ whitneyBlocks 2 N, haarBoxOfTable N b
        (hammersleyAverageTable N b (samplingBoxFilter N b (g - sparseGridInterpolant2 N g))) x) =
        ∑ b ∈ whitneyBlocks 2 N, Q b x :=
      Finset.sum_congr rfl fun b hb => by rw [hr b hb]
    rw [heq]
    abel
  change ((g - correctedSparseGrid2 N g) ∘ squareToTorus) =ᵐ[ν] ⇑(Near - Quad)
  rw [hR]
  filter_upwards [hu, hfarsum, hquadsum, hcoeFar, hcoeNear, hcoeQuad, hcoeSub] with x hx h1 h2 h3 h4 h5 h6
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hx h1 h2 h3 h4 h5 h6 ⊢
  change _ = _ at h5
  change _ = _ at h6
  have hQx : (∑ b ∈ whitneyBlocks 2 N, Q b (squareToTorus x)) =
      (∑ b ∈ whitneyBlocks 2 N, A b (squareToTorus x)) + ∑ b ∈ whitneyBlocks 2 N, E b (squareToTorus x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => congrFun (he b) (squareToTorus x)
  change Quad x = _ at h5
  rw [hQx, h1, h2, ← h3, ← h5, hx, h4, h6]
  abel

end SparseGridCertificate
