import SparseGridCertificate.TrigSharpSynthesisAxis
import SparseGridCertificate.SamplingLowerBound
import SparseGridCertificate.TrigSynthesisShifts

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

/-- Sharp Fourier blocks of a finite polynomial are given by filtering
its frequency set. -/
theorem fourierBlock_torusFinitePolynomial {d : ℕ} (u : Fin d → ℕ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    fourierBlock u (torusFinitePolynomial S c) =
      torusFinitePolynomial (S.filter (fun n => n ∈ frequencyBox u)) c := by
  have he : torusFinitePolynomial S c = synthesizeFourier S (fun n => c n.val) := by
    funext x
    rw [synthesizeFourier_apply, torusFinitePolynomial, ← Finset.sum_coe_sort S]
  funext x
  rw [he, fourierBlock, torusFinitePolynomial]
  have hfilter : S.filter (fun n => n ∈ frequencyBox u) =
      (frequencyBox u).filter (fun n => n ∈ S) := by ext n; simp [and_comm]
  rw [hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  rw [mFourierCoeff_synthesizeFourier]
  by_cases hn : n ∈ S <;> simp [hn]

/-- Sharp Fourier blocks commute with finite sums of continuous functions. -/
theorem fourierBlock_finsetSum {ι : Type*} {d : ℕ} (T : Finset ι)
    (f : ι → UnitAddTorus (Fin d) → ℂ) (hf : ∀ i ∈ T, Continuous (f i))
    (u : Fin d → ℕ) :
    fourierBlock u (∑ i ∈ T, f i) = ∑ i ∈ T, fourierBlock u (f i) := by
  have hCoeff (n : Fin d → ℤ) :
      UnitAddTorus.mFourierCoeff (∑ i ∈ T, f i) n = ∑ i ∈ T, UnitAddTorus.mFourierCoeff (f i) n := by
    unfold UnitAddTorus.mFourierCoeff
    simp only [Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [integral_finsetSum]
    intro i hi
    exact ((UnitAddTorus.mFourier (-n)).continuous.mul (hf i hi)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  funext x
  simp only [fourierBlock, Finset.sum_apply, hCoeff, Finset.sum_mul]
  exact Finset.sum_comm

/-- A sharp output band has zero overlap if it sits two or more levels
above the input's rectangle in any coordinate. -/
theorem fourierBlock_torusFinitePolynomial_eq_zero_of_rect_support {d : ℕ}
    (u v : Fin d → ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : ∀ n ∈ S, ∀ i, (n i).natAbs ≤ 2 ^ v i) (h : ¬ (∀ i, u i ≤ v i + 1)) :
    fourierBlock u (torusFinitePolynomial S c) = 0 := by
  have ⟨i, hi⟩ := not_forall.mp h
  have hp : (2 : ℕ) ^ v i < 2 ^ u i / 2 := by
    have hu : v i + 2 ≤ u i := by omega
    have hpow : (2 : ℕ) ^ (v i + 2) ≤ 2 ^ u i := Nat.pow_le_pow_right (by norm_num) hu
    rw [pow_add] at hpow
    norm_num at hpow
    have hpos : (0 : ℕ) < 2 ^ v i := by positivity
    omega
  have he : S.filter (fun n => n ∈ frequencyBox u) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hSn, hun⟩ := Finset.mem_filter.mp hn
    exact hp.not_ge (((mem_frequencyBox u n).mp hun i).1.trans (hS n hSn i))
  rw [fourierBlock_torusFinitePolynomial, he]
  ext x
  simp [torusFinitePolynomial]

/-- A scalar coefficient multiplies the whole finite torus polynomial. -/
theorem torusFinitePolynomial_mul_coeff {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (a : ℂ) (x : UnitAddTorus (Fin d)) :
    torusFinitePolynomial S (fun n => a * c n) x = a * torusFinitePolynomial S c x := by
  simp only [torusFinitePolynomial, Finset.mul_sum, mul_assoc]

/-- Zero extension of a fixed valid shift contracts the square norm. -/
theorem lqNorm_trigSynthesisShift_le {d : ℕ} (h : Fin d → ℕ)
    (t : Finset (Fin d → ℕ)) (f : (Fin d → ℕ) → ℝ≥0∞) :
    ENNReal.lqNorm 2 (fun u =>
      if trigSynthesisShiftValid u h ∧ trigSynthesisSource u h ∈ t
      then f (trigSynthesisSource u h) else 0) ≤
    ENNReal.lqNorm 2 (fun v => if v ∈ t then f v else 0) := by
  let V := {u | trigSynthesisShiftValid u h ∧ trigSynthesisSource u h ∈ t}
  rw [ENNReal.lqNorm_eq_tsum (by norm_num) (by simp), ENNReal.lqNorm_eq_tsum (by norm_num) (by simp)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  let a := fun v => (if v ∈ t then f v else 0) ^ ((2 : ℝ≥0∞).toReal)
  calc
    _ = ∑' u : V, a (trigSynthesisSource u.val h) := by
      rw [tsum_subtype V (fun u => a (trigSynthesisSource u h))]
      apply tsum_congr
      intro u
      by_cases hu : u ∈ V
      · have hv : trigSynthesisShiftValid u h ∧ trigSynthesisSource u h ∈ t := hu
        rw [Set.indicator_of_mem hu]
        simp [a, hv, hv.2]
      · have hv : ¬ (trigSynthesisShiftValid u h ∧ trigSynthesisSource u h ∈ t) := hu
        rw [Set.indicator_of_notMem hu]
        simp [hv]
    _ ≤ ∑' v, a v := by
      apply tsum_comp_le_tsum_of_injective (f := fun u : V => trigSynthesisSource u.val h) _ a
      intro u v huv
      exact Subtype.ext (trigSynthesisSource_injOn h u.property.1 v.property.1 huv)

end SparseGridCertificate
