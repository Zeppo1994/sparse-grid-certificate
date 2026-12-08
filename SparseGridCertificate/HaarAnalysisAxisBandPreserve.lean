import SparseGridCertificate.HaarAnalysisTensorAxisMaximal

open MeasureTheory
open scoped ENNReal TorusHaar
namespace SparseGridCertificate
noncomputable section

/-- The canonical Fourier coefficients recover the coefficients of a
finite sharp-band circle polynomial. -/
theorem circleBandPolynomial_fourierCoeff (k : ℕ) (c : ℤ → ℂ) (n : ℤ) :
    AddCircle.fourierCoeff (fun z : UnitAddCircle => circleBandPolynomial k c (fun _ => z)) n =
      if n ∈ frequencyBand k then c n else 0 := by
  have he : (fun z : UnitAddCircle => circleBandPolynomial k c (fun _ => z)) =
      ∑ m ∈ frequencyBand k, (fun z : UnitAddCircle => c m * AddCircle.fourier m z) := by
    funext z
    simp [circleBandPolynomial, Finset.sum_apply]
  rw [he, AddCircle.fourierCoeff_sum]
  · simp only [Finset.sum_apply, AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier]
    by_cases hn : n ∈ frequencyBand k
    · rw [if_pos hn, Finset.sum_eq_single_of_mem n hn]
      · simp
      · intro m hm hmn
        simp [Pi.single_apply, hmn]
    · rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro m hm
      have hmn : m ≠ n := fun h => hn (h ▸ hm)
      simp [Pi.single_apply, hmn]
  · intro m hm
    exact ((continuous_const.mul (AddCircle.fourier m).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory
open scoped ENNReal TorusHaar
noncomputable section
set_option maxHeartbeats 600000

/-- Canonical circle Fourier coefficients preserve a sharp band section. -/
theorem circleBandPolynomial_reconstruct_fourierCoeff (k : ℕ) (g : CircleTorus → ℂ)
    (hg : ∃ c, g = circleBandPolynomial k c) :
    g = circleBandPolynomial k (fun n => AddCircle.fourierCoeff (fun z : UnitAddCircle => g (fun _ => z)) n) := by
  obtain ⟨c, rfl⟩ := hg
  simp_rw [circleBandPolynomial_fourierCoeff]
  funext t
  simp only [circleBandPolynomial]
  apply Finset.sum_congr rfl
  intro n hn
  simp [hn]

/-- Averaging any bounded measurable two-variable function in the second
coordinate preserves a sharp Fourier band in its first coordinate. -/
theorem torusHaarCellValue_preserves_band_of_measurable_bounded
    (k j : ℕ) (g : CircleTorus × CircleTorus → ℂ) (hg : Measurable g)
    (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B)
    (hband : ∀ v, ∃ c, (fun u => g (u,v)) = circleBandPolynomial k c)
    (t : CircleTorus) :
    ∃ b : ℤ → ℂ, (fun u => torusHaarCellValue j (fun v => g (u,v)) t) =
      circleBandPolynomial k b := by
  let c (n : ℤ) (v : UnitAddCircle) := AddCircle.fourierCoeff (fun z : UnitAddCircle =>
    g (fun _ => z, fun _ => v)) n
  have hcmeas (n : ℤ) : Measurable (c n) := by
    change Measurable (fun v => ∫ z : UnitAddCircle, AddCircle.fourier (-n) z •
      g (fun _ => z, fun _ => v) ∂AddCircle.haarAddCircle)
    have h1 : Measurable (fun z : UnitAddCircle × UnitAddCircle => AddCircle.fourier (-n) z.2) :=
      (AddCircle.fourier (-n)).continuous.measurable.comp measurable_snd
    have h2 : Measurable (fun z : UnitAddCircle × UnitAddCircle => g (fun _ => z.2, fun _ => z.1)) := by
      apply hg.comp
      exact (measurable_pi_iff.mpr fun _ => measurable_snd).prodMk (measurable_pi_iff.mpr fun _ => measurable_fst)
    exact ((h1.smul h2).stronglyMeasurable.integral_prod_right'
      (ν := AddCircle.haarAddCircle)).measurable
  have hcbound (n : ℤ) (v : UnitAddCircle) : ‖c n v‖ ≤ B := by
    change ‖∫ z : UnitAddCircle, AddCircle.fourier (-n) z • g (fun _ => z, fun _ => v)
      ∂AddCircle.haarAddCircle‖ ≤ B
    have h := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
      (f := fun z : UnitAddCircle => AddCircle.fourier (-n) z • g (fun _ => z, fun _ => v))
      (C := B) (Filter.Eventually.of_forall fun z => by
        simpa [norm_smul, AddCircle.fourier_apply, Circle.norm_coe] using hB (fun _ => z, fun _ => v))
    simpa [measureReal_def] using h
  have hcint (l : ℕ) (n : ℤ) : IntegrableOn (c n)
      (torusDyadicCell l (dyadicCellIndex l (t 0))) volume := by
    have h : Integrable (c n) (volume : Measure UnitAddCircle) :=
      (integrable_const B).mono' (hcmeas n).aestronglyMeasurable (Filter.Eventually.of_forall (hcbound n))
    exact h.integrableOn
  obtain ⟨b, hb⟩ := torusHaarCellValue_preserves_circleBand k j c t (fun l n _ => hcint l n)
  refine ⟨b, ?_⟩
  rw [← hb]
  funext u
  congr 1
  funext v
  have hv := circleBandPolynomial_reconstruct_fourierCoeff k (fun w => g (w,v)) (hband v)
  have he : (fun _ : Fin 1 => v 0) = v := by funext i; fin_cases i; rfl
  simpa [c, he] using congrFun hv u

end
end SparseGridCertificate

namespace SparseGridCertificate
open MeasureTheory
open scoped ENNReal TorusHaar
noncomputable section
set_option maxHeartbeats 600000

/-- Directional cell Haar blocks preserve boundedness uniformly in level. -/
theorem norm_torusAxisHaarCellValue_le {d : ℕ} (i : Fin (d + 1)) (j : ℕ)
    (g : UnitAddTorus (Fin (d + 1)) → ℂ) (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B)
    (x : UnitAddTorus (Fin (d + 1))) : ‖torusAxisHaarCellValue i j g x‖ ≤ 2 * B := by
  have hA (l : ℕ) : ‖torusAxisCellAverage i l g x‖ ≤ B := by
    unfold torusAxisCellAverage
    simpa [measureReal_def] using (norm_integral_le_of_norm_le_const
      (μ := dyadicCellProbability l (x i)) (Filter.Eventually.of_forall fun y => hB (Function.update x i y)))
  have he (l : ℕ) : torusAxisCellAverage i l g x =
      torusCellAverage l (fun z => g (Function.update x i z)) (x i) := by
    unfold torusAxisCellAverage torusCellAverage dyadicCellProbability
    simp only [integral_smul_measure, setAverage_eq, measureReal_def,
      volume_torusDyadicCell, ENNReal.toReal_inv, inv_inv]
  cases j with
  | zero =>
    change ‖torusCellAverage 0 (fun z => g (Function.update x i z)) (x i)‖ ≤ 2 * B
    rw [← he]
    have hb : 0 ≤ B := (norm_nonneg _).trans (hB x)
    linarith [hA 0]
  | succ j =>
    change ‖torusCellAverage (j+1) (fun z => g (Function.update x i z)) (x i) -
      torusCellAverage j (fun z => g (Function.update x i z)) (x i)‖ ≤ _
    rw [← he, ← he]
    exact (norm_sub_le _ _).trans (by linarith [hA (j+1), hA j])

/-- A Haar operation in one axis preserves sharp Fourier bands in any
distinct, unprocessed axis. -/
theorem TorusHasAxisBand.torusAxisHaarCellValue {d : ℕ} {i j : Fin (d + 1)}
    (hij : i ≠ j) {k : ℕ} (l : ℕ) {g : UnitAddTorus (Fin (d + 1)) → ℂ}
    (hg : Measurable g) (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B)
    (hband : TorusHasAxisBand i k g) : TorusHasAxisBand i k (SparseGridCertificate.torusAxisHaarCellValue j l g) := by
  intro x
  let G (z : CircleTorus × CircleTorus) := g (Function.update (Function.update x j (z.2 0)) i (z.1 0))
  have hG : Measurable G := by
    have hm1 : Measurable (fun z : CircleTorus × CircleTorus => Function.update x j (z.2 0)) :=
      (measurable_update x).comp ((measurable_pi_apply 0).comp measurable_snd)
    have hm2 : Measurable (fun z : CircleTorus × CircleTorus =>
        Function.update (Function.update x j (z.2 0)) i (z.1 0)) :=
      measurable_update'.comp (hm1.prodMk ((measurable_pi_apply 0).comp measurable_fst))
    exact hg.comp hm2
  have hGb (z : CircleTorus × CircleTorus) : ‖G z‖ ≤ B := hB _
  have hbandG (v : CircleTorus) : ∃ c, (fun u => G (u,v)) = circleBandPolynomial k c := by
    obtain ⟨c, hc⟩ := hband (Function.update x j (v 0))
    exact ⟨c, funext hc⟩
  obtain ⟨b, hb⟩ := torusHaarCellValue_preserves_band_of_measurable_bounded k l G hG B hGb hbandG (fun _ => x j)
  refine ⟨b, fun u => ?_⟩
  have he : SparseGridCertificate.torusAxisHaarCellValue j l g (Function.update x i (u 0)) =
      torusHaarCellValue l (fun v => G (u,v)) (fun _ => x j) := by
    unfold SparseGridCertificate.torusAxisHaarCellValue G
    rw [Function.update_of_ne hij.symm]
    congr 1
    funext v
    rw [Function.update_comm hij]
  rw [he]
  exact congrFun hb u

end
end SparseGridCertificate
