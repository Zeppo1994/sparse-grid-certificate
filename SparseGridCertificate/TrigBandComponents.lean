import SparseGridCertificate.SamplingLowerBound
import SparseGridCertificate.TrigSynthesis

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

/-- The union of the sharp Fourier boxes in a finite set of level vectors. -/
def trigBandUnion {d : ℕ} (K : Finset (Fin d → ℕ)) : Finset (Fin d → ℤ) :=
  K.biUnion frequencyBox

/-- A finite multivariate Fourier polynomial whose coefficient at each
frequency is indexed by the unique sharp box containing that frequency. -/
noncomputable def trigBandPolynomial {d : ℕ} (K : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → (Fin d → ℤ) → ℂ) : C(UnitAddTorus (Fin d), ℂ) :=
  synthesizeFourier (trigBandUnion K) (fun n => c ((frequencyBoxEquiv d).symm n.val).1 n.val)

/-- A selected Fourier block is exactly its corresponding finite band
polynomial. -/
theorem fourierBlock_trigBandPolynomial_of_mem {d : ℕ} (K : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → (Fin d → ℤ) → ℂ) (k : Fin d → ℕ) (hk : k ∈ K)
    (x : UnitAddTorus (Fin d)) :
    fourierBlock k (trigBandPolynomial K c) x =
      ∑ n ∈ frequencyBox k, c k n * mFourier n x := by
  unfold fourierBlock
  apply Finset.sum_congr rfl
  intro n hn
  have hnU : n ∈ trigBandUnion K := Finset.mem_biUnion.mpr ⟨k, hk, hn⟩
  have hlev : ((frequencyBoxEquiv d).symm n).1 = k := by
    have he := (frequencyBoxEquiv d).left_inv ⟨k, ⟨n, hn⟩⟩
    exact congrArg Sigma.fst he
  unfold trigBandPolynomial
  rw [mFourierCoeff_synthesizeFourier, dite_eq_left hnU]
  simp [hlev]

/-- A sharp block outside the selected finite level set vanishes. -/
theorem fourierBlock_trigBandPolynomial_of_notMem {d : ℕ} (K : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → (Fin d → ℤ) → ℂ) (k : Fin d → ℕ) (hk : k ∉ K)
    (x : UnitAddTorus (Fin d)) :
    fourierBlock k (trigBandPolynomial K c) x = 0 := by
  unfold fourierBlock
  apply Finset.sum_eq_zero
  intro n hn
  have hnU : n ∉ trigBandUnion K := by
    intro hu
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hu
    have hkj : k ≠ j := by intro h; subst j; exact hk hj
    exact Finset.disjoint_left.mp (frequencyBox_disjoint hkj) hn hnj
  unfold trigBandPolynomial
  rw [mFourierCoeff_synthesizeFourier, dite_eq_right hnU]
  simp

/-- The project mixed Sobolev norm of a finite box-polynomial is exactly the
weighted ℓ² norm of its actual band components. -/
theorem mixedSobolevNorm_two_trigBandPolynomial {d : ℕ} (K : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → (Fin d → ℤ) → ℂ) (r : ℝ) :
    mixedSobolevNorm 2 r (trigBandPolynomial K c) = ENNReal.lqNorm 2 (fun k =>
      (↑K : Set (Fin d → ℕ)).indicator (fun k => Rd.mixedWeight r k *
        eLpNorm (fun x => ∑ n ∈ frequencyBox k, c k n * mFourier n x) 2 volume) k) := by
  have hc (k : Fin d → ℕ) : Continuous (fourierBlock k (trigBandPolynomial K c)) := by
    unfold fourierBlock
    fun_prop
  rw [← trigSquareNorm_fourierBlock 2 r (trigBandPolynomial K c),
    trigSquareNorm_two_eq_lq r (fun k => fourierBlock k (trigBandPolynomial K c))
      (fun k => (hc k).aestronglyMeasurable)]
  congr 1
  funext k
  rw [← trig_mixedWeight_eq_ofReal]
  by_cases hk : k ∈ K
  · have heq : fourierBlock k (trigBandPolynomial K c) =
        fun x => ∑ n ∈ frequencyBox k, c k n * mFourier n x := by
      funext x
      exact fourierBlock_trigBandPolynomial_of_mem K c k hk x
    simp only [Set.indicator_of_mem hk, heq]
  · have hz : fourierBlock k (trigBandPolynomial K c) = 0 := by
      funext x
      exact fourierBlock_trigBandPolynomial_of_notMem K c k hk x
    simp [hk, hz]

end SparseGridCertificate
