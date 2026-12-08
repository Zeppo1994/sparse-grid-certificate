import SparseGridCertificate.FourierParseval
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open MeasureTheory UnitAddTorus
open scoped ENNReal TorusHaar ComplexConjugate InnerProductSpace

namespace SparseGridCertificate

variable {d : ℕ}

/-- The linear map that evaluates a finite Fourier coefficient vector at
the chosen sites. The coefficients carry the Euclidean Hilbert norm. -/
noncomputable def fourierSiteEvaluation (F : Finset (Fin d → ℤ))
    (nodes : Finset (UnitAddTorus (Fin d))) :
    EuclideanSpace ℂ F →ₗ[ℂ] (nodes → ℂ) where
  toFun c x := synthesizeFourier F (fun n => c n) x.val
  map_add' c u := by
    funext x
    exact congrFun (congrArg DFunLike.coe (map_add (synthesizeFourier F) (fun n => c n) (fun n => u n))) x.val
  map_smul' a c := by
    funext x
    exact congrFun (congrArg DFunLike.coe (map_smul (synthesizeFourier F) a (fun n => c n))) x.val

theorem finrank_fourierSiteEvaluation_ker_ge (F : Finset (Fin d → ℤ))
    (nodes : Finset (UnitAddTorus (Fin d))) :
    F.card - nodes.card ≤ Module.finrank ℂ (fourierSiteEvaluation F nodes).ker := by
  let A := fourierSiteEvaluation F nodes
  have ha := A.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le A.range
  have hd : Module.finrank ℂ (EuclideanSpace ℂ F) = F.card := by
    rw [finrank_euclideanSpace, Fintype.card_coe]
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hr
  rw [hd] at ha
  change F.card - nodes.card ≤ Module.finrank ℂ A.ker
  omega

/-- An orthonormal family spanning the vanishing Fourier polynomials. -/
noncomputable def fourierVanishingBasis (F : Finset (Fin d → ℤ))
    (nodes : Finset (UnitAddTorus (Fin d))) :
    Fin (Module.finrank ℂ (fourierSiteEvaluation F nodes).ker) → EuclideanSpace ℂ F :=
  fun i => (stdOrthonormalBasis ℂ (fourierSiteEvaluation F nodes).ker i).val

theorem orthonormal_fourierVanishingBasis (F : Finset (Fin d → ℤ))
    (nodes : Finset (UnitAddTorus (Fin d))) :
    Orthonormal ℂ (fourierVanishingBasis F nodes) := by
  rw [orthonormal_iff_ite]
  intro i j
  change inner ℂ ((stdOrthonormalBasis ℂ (fourierSiteEvaluation F nodes).ker) i)
    ((stdOrthonormalBasis ℂ (fourierSiteEvaluation F nodes).ker) j) = _
  have ho : Orthonormal ℂ (stdOrthonormalBasis ℂ (fourierSiteEvaluation F nodes).ker) :=
    (stdOrthonormalBasis ℂ (fourierSiteEvaluation F nodes).ker).orthonormal
  exact orthonormal_iff_ite.mp ho i j

theorem fourierVanishingBasis_eval_zero (F : Finset (Fin d → ℤ))
    (nodes : Finset (UnitAddTorus (Fin d)))
    (i : Fin (Module.finrank ℂ (fourierSiteEvaluation F nodes).ker)) (x : nodes) :
    synthesizeFourier F (fun n => fourierVanishingBasis F nodes i n) x.val = 0 := by
  let A := fourierSiteEvaluation F nodes
  let v : A.ker := stdOrthonormalBasis ℂ A.ker i
  have h : A v.val = 0 := LinearMap.mem_ker.mp v.property
  exact congrFun h x

private theorem norm_mFourier_apply {n : Fin d → ℤ} {x : UnitAddTorus (Fin d)} :
    ‖mFourier n x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, AddCircle.fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

/-- At each spatial point, Bessel bounds the squared energy of an
orthonormal coefficient family restricted to any subset of the frequencies. -/
theorem sum_norm_restricted_fourier_eval_sq_le {F : Finset (Fin d → ℤ)} {ι : Type*} [Fintype ι]
    (b : ι → EuclideanSpace ℂ F) (hb : Orthonormal ℂ b)
    (s : Finset F) (x : UnitAddTorus (Fin d)) :
    ∑ i, ‖∑ n ∈ s, b i n * mFourier n.val x‖ ^ 2 ≤ s.card := by
  classical
  let e : EuclideanSpace ℂ F := WithLp.toLp 2 (fun n => if n ∈ s then conj (mFourier n.val x) else 0)
  have he (i : ι) : inner ℂ e (b i) = ∑ n ∈ s, b i n * mFourier n.val x := by
    rw [PiLp.inner_apply]
    have hterm (n : F) : inner ℂ (e n) (b i n) =
        if n ∈ s then b i n * mFourier n.val x else 0 := by
      by_cases hn : n ∈ s <;>
        simp [e, hn, RCLike.inner_apply, mul_comm]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ _)]
  have hnorm : ‖e‖ ^ 2 = (s.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (n : F) : ‖e n‖ ^ 2 = if n ∈ s then (1 : ℝ) else 0 := by
      by_cases hn : n ∈ s <;> simp [e, hn, norm_mFourier_apply]
    simp only [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ _),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have H := hb.sum_inner_products_le e (s := Finset.univ)
  have he' (i : ι) : ‖inner ℂ (b i) e‖ = ‖∑ n ∈ s, b i n * mFourier n.val x‖ := by
    rw [norm_inner_symm, he]
  simpa only [he', hnorm] using H

/-- The expected squared evaluation energy of a unit coefficient vector
integrated over the torus equals one. -/
theorem integral_norm_sq_synthesizeFourier {F : Finset (Fin d → ℤ)}
    (b : EuclideanSpace ℂ F) :
    (∫ x, ‖synthesizeFourier F (fun n => b n) x‖ ^ 2) = ‖b‖ ^ 2 := by
  classical
  let c (n : Fin d → ℤ) := if hn : n ∈ F then b ⟨n, hn⟩ else 0
  have he (x : UnitAddTorus (Fin d)) :
      synthesizeFourier F (fun n => b n) x = ∑ n ∈ F, c n * mFourier n x := by
    rw [synthesizeFourier_apply, ← Finset.sum_coe_sort F (fun n => c n * mFourier n x)]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [c]
    rw [dite_eq_left n.property]
  have hi : Integrable (fun x : UnitAddTorus (Fin d) => ‖synthesizeFourier F (fun n => b n) x‖ ^ 2) :=
    ((synthesizeFourier F (fun n => b n)).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  simp_rw [he]
  rw [torus_finset_parseval F c, EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [← Finset.sum_coe_sort F (fun n => ENNReal.ofReal (‖c n‖ ^ 2))]
  apply Finset.sum_congr rfl
  intro n _
  simp [c, n.property]

/-- Bessel's pointwise bound for the full polynomial family. -/
theorem sum_norm_sq_synthesizeFourier_le {F : Finset (Fin d → ℤ)} {ι : Type*} [Fintype ι]
    (b : ι → EuclideanSpace ℂ F) (hb : Orthonormal ℂ b) (x : UnitAddTorus (Fin d)) :
    ∑ i, ‖synthesizeFourier F (fun n => b i n) x‖ ^ 2 ≤ F.card := by
  simpa only [synthesizeFourier_apply, Finset.card_univ, Fintype.card_coe] using
    sum_norm_restricted_fourier_eval_sq_le b hb Finset.univ x

end SparseGridCertificate
