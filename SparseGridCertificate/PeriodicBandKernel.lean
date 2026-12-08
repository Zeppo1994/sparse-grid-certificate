import FunctionSpaces.Rd.LocalMeans.KernelMajorants
import FunctionSpaces.Torus.EuclideanConvolution

open MeasureTheory UnitAddTorus
open scoped ENNReal BoundedContinuousFunction

namespace SparseGridCertificate

variable {d : Type*} [Fintype d]

/-- On the frequency ball of radius `2^(j+1)`, the smooth Euclidean
band kernel reproduces the continuous torus polynomial pointwise. -/
theorem periodicBandKernel_reproduces (j : ℕ) (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (hs : ∀ m ∈ s, ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (j + 1)) (t : UnitAddTorus d) :
    Torus.periodicEconv (Rd.dilatedBandKernel j) (fun u => ∑ m ∈ s, c m * mFourier m u) t =
      ∑ m ∈ s, c m * mFourier m t := by
  let K := Rd.dilatedBandKernel (V := EuclideanSpace ℝ d) j
  have hK : Integrable K := Rd.integrable_dilatedBandKernel j
  change (∫ y, K y * ∑ m ∈ s, c m * mFourier m (t - Torus.quotientProj y)) = _
  simp_rw [Finset.mul_sum, mul_left_comm (K _) (c _)]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [integral_const_mul]
    change c m * Torus.periodicEconv K (mFourier m) t = _
    rw [Torus.periodicEconv_mFourier, Rd.fourier_dilatedBandKernel_eq_one (hs m hm), one_mul]
  · intro m _
    have hb (y : EuclideanSpace ℝ d) : ‖mFourier m (t - Torus.quotientProj y)‖ ≤ 1 := by
      simpa only [mFourier_norm] using (mFourier m).norm_coe_le_norm (t - Torus.quotientProj y)
    have hm : Continuous (fun y : EuclideanSpace ℝ d => mFourier m (t - Torus.quotientProj y)) :=
      (mFourier m).continuous.comp (continuous_const.sub Torus.continuous_quotientProj)
    exact (hK.mul_bdd hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)).const_mul _

/-- The forward difference of a reproduced trigonometric polynomial can
be evaluated by differencing the Euclidean kernel. -/
theorem periodicBandKernel_sub_eq (j : ℕ) (s : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (hs : ∀ m ∈ s, ‖Torus.latticeVec m‖ ≤ (2 : ℝ) ^ (j + 1))
    (t : UnitAddTorus d) (h : EuclideanSpace ℝ d) :
    (∑ m ∈ s, c m * mFourier m (t + Torus.quotientProj h)) - (∑ m ∈ s, c m * mFourier m t) =
      Torus.periodicEconv (fwdDiff h (Rd.dilatedBandKernel j))
        (fun u => ∑ m ∈ s, c m * mFourier m u) t := by
  let φ : UnitAddTorus d → ℂ := fun u => ∑ m ∈ s, c m * mFourier m u
  let K := Rd.dilatedBandKernel (V := EuclideanSpace ℝ d) j
  have hK : Integrable K := Rd.integrable_dilatedBandKernel j
  have hφ : Continuous φ := by
    exact continuous_finsetSum _ (fun m _ => continuous_const.mul (mFourier m).continuous)
  let f : UnitAddTorus d →ᵇ ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩
  have ha : Integrable (fun y => K (y + h) * φ (t - Torus.quotientProj y)) :=
    Torus.integrable_mul_comp_sub_quotientProj (hK.comp_add_right h) f t
  have hb : Integrable (fun y => K y * φ (t - Torus.quotientProj y)) :=
    Torus.integrable_mul_comp_sub_quotientProj hK f t
  change φ (t + Torus.quotientProj h) - φ t = Torus.periodicEconv (fwdDiff h K) φ t
  have hrep (z : UnitAddTorus d) : Torus.periodicEconv K φ z = φ z :=
    periodicBandKernel_reproduces j s c hs z
  rw [← hrep (t + Torus.quotientProj h), ← hrep t, Torus.periodicEconv_add_quotientProj]
  simp only [Torus.periodicEconv, fwdDiff, sub_mul]
  exact (integral_sub ha hb).symm

end SparseGridCertificate
