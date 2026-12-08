import SparseGridCertificate.TrigSampling
import SparseGridCertificate.TensorSamplingOperator

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

/-- The same exact dyadic sparse grid supplies the trigonometric
interpolant in every dimension. -/
theorem trigSparseGrid_congr_tensorSparseGridNodes {d : ℕ} (N : ℕ) (f g : X d → ℂ)
    (h : ∀ x ∈ tensorSparseGridNodes d N, f x = g x) : trigSparseGrid N f = trigSparseGrid N g := by
  apply trigSparseGrid_congr_samples N f g
  rintro x ⟨v, hv, hx⟩
  let k (i : Fin d) : Fin (2 ^ v i) := Classical.choose (hx i)
  have he : x = tensorDyadicNode v k := by
    funext i
    exact (Classical.choose_spec (hx i)).symm
  apply h x
  rw [he]
  exact Finset.mem_biUnion.mpr ⟨v, (mem_tensorSparseLevels_iff_sum_le v).mpr ((mem_trigIndexSet v).mp hv),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private theorem trigCoordinate_mul_separated {d : ℕ} (j : ℕ) (i : Fin d)
    (u : Fin d → UnitAddCircle → ℂ) (x : X d) :
    trigCoordinate j i (fun x => ∏ k, u k (x k)) x =
      ∏ k, Function.update u i (trigInterpolant j (u i)) k (x k) := by
  let C := ∏ k ∈ Finset.univ.erase i, u k (x k)
  have h (t : UnitAddCircle) : (∏ k, u k (Function.update x i t k)) = C * u i t := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm C]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have he : (∏ k, Function.update u i (trigInterpolant j (u i)) k (x k)) = C * trigInterpolant j (u i) (x i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm C]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  unfold trigCoordinate
  rw [funext h, he]
  exact congrFun (trigInterpolant_smul j C (u i)) (x i)

private theorem trigCoordinateDifference_mul_separated {d : ℕ} (j : ℕ) (i : Fin d)
    (u : Fin d → UnitAddCircle → ℂ) :
    trigCoordinateDifference j i (fun x : X d => ∏ k, u k (x k)) =
      fun x => ∏ k, Function.update u i (trigDifference j (u i)) k (x k) := by
  funext x
  let C := ∏ k ∈ Finset.univ.erase i, u k (x k)
  have hprod (z : UnitAddCircle → ℂ) : (∏ k, Function.update u i z k (x k)) = C * z (x i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm C]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  unfold trigCoordinateDifference
  split_ifs with h
  · simp only [trigDifference, h, ite_true]
    exact trigCoordinate_mul_separated _ _ _ _
  · simp only [Pi.sub_apply, trigCoordinate_mul_separated, hprod, trigDifference, h, ite_false, mul_sub]

private theorem trigTensorDifference_product {d : ℕ} (j : Fin d → ℕ) (u : Fin d → UnitAddCircle → ℂ) :
    trigTensorDifference j (fun x : X d => ∏ k, u k (x k)) =
      fun x => ∏ k, trigDifference (j k) (u k) (x k) := by
  let L := List.ofFn fun i : Fin d => i
  have hL : L.Nodup := by simpa [L, List.finRange] using List.nodup_finRange d
  have hfold (is : List (Fin d)) (hi : is.Nodup) (U : Fin d → UnitAddCircle → ℂ) :
      is.foldl (fun g i => trigCoordinateDifference (j i) i g) (fun x : X d => ∏ k, U k (x k)) =
        fun x => ∏ k, (if k ∈ is then trigDifference (j k) (U k) else U k) (x k) := by
    induction is generalizing U with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldl_cons, trigCoordinateDifference_mul_separated, ih (List.nodup_cons.mp hi).2]
      funext x
      apply Finset.prod_congr rfl
      intro k _
      by_cases hki : k = i
      · subst k
        simp [(List.nodup_cons.mp hi).1]
      · simp [Function.update_of_ne hki, hki]
  have h := hfold L hL u
  simp only [L, List.mem_ofFn, exists_eq, ite_true] at h
  exact h

private theorem continuous_trigSparseGrid_pointBasis {d : ℕ} (N : ℕ) (z : X d) :
    Continuous (trigSparseGrid N (fun x => if x = z then 1 else 0)) := by
  let u (i : Fin d) (y : UnitAddCircle) : ℂ := if y = z i then 1 else 0
  have he : (fun x : X d => if x = z then (1 : ℂ) else 0) = fun x => ∏ i, u i (x i) := by
    funext x
    by_cases h : x = z
    · subst x
      simp [u]
    · rw [ite_eq_right h]
      have hn : ∃ i, x i ≠ z i := by
        by_contra hn
        push Not at hn
        exact h (funext hn)
      obtain ⟨i, hi⟩ := hn
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [u, hi])).symm
  rw [he]
  unfold trigSparseGrid
  apply continuous_finsetSum
  intro j _
  rw [trigTensorDifference_product]
  apply continuous_finsetProd
  intro i _
  have h : Continuous (trigDifference (j i) (u i)) := by
    unfold trigDifference
    split_ifs
    · exact trigInterpolant_continuous _ _
    · exact (trigInterpolant_continuous _ _).sub (trigInterpolant_continuous _ _)
  exact h.comp (continuous_apply i)

/-- The tensor trigonometric interpolation operator is linear. -/
noncomputable def tensorTrigLinear (d N : ℕ) : (X d → ℂ) →ₗ[ℂ] (X d → ℂ) where
  toFun := trigSparseGrid N
  map_add' := trigSparseGrid_add N
  map_smul' := trigSparseGrid_smul N

private noncomputable def tensorTrigSampleBasis {d : ℕ} (N : ℕ) (z : tensorSparseGridNodes d N) : C(X d, ℂ) :=
  ⟨trigSparseGrid N (fun x => if x = z.val then 1 else 0), continuous_trigSparseGrid_pointBasis N z.val⟩

private theorem trigSparseGrid_eq_tensorTrigSampleBasis {d : ℕ} (N : ℕ) (f : X d → ℂ) :
    trigSparseGrid N f = ∑ z : tensorSparseGridNodes d N, f z.val • (tensorTrigSampleBasis N z : X d → ℂ) := by
  let E (z : tensorSparseGridNodes d N) (x : X d) : ℂ := if x = z.val then 1 else 0
  let T := tensorTrigLinear d N
  have he (x : X d) (hx : x ∈ tensorSparseGridNodes d N) :
      (∑ z : tensorSparseGridNodes d N, f z.val • E z) x = f x := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E]
    rw [Finset.sum_eq_single (⟨x, hx⟩ : tensorSparseGridNodes d N)]
    · simp
    · intro z _ hne
      have hz : x ≠ z.val := fun h => hne (Subtype.ext h.symm)
      simp [hz]
    · simp
  have h := trigSparseGrid_congr_tensorSparseGridNodes N f (∑ z : tensorSparseGridNodes d N, f z.val • E z)
    (fun x hx => (he x hx).symm)
  change T f = T (∑ z : tensorSparseGridNodes d N, f z.val • E z) at h
  simp only [map_sum, map_smul] at h
  exact h

/-- For arbitrary input sample data the tensor trig reconstruction is a
continuous function on the torus. -/
theorem trigSparseGrid_continuous_forall {d : ℕ} (N : ℕ) (f : X d → ℂ) : Continuous (trigSparseGrid N f) := by
  rw [trigSparseGrid_eq_tensorTrigSampleBasis]
  have he : (∑ z : tensorSparseGridNodes d N, f z.val • (tensorTrigSampleBasis N z : X d → ℂ)) =
      fun x => ∑ z : tensorSparseGridNodes d N, f z.val • tensorTrigSampleBasis N z x := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply]
  rw [he]
  exact continuous_finsetSum _ (fun z _ => (continuous_const (y := f z.val)).smul (tensorTrigSampleBasis N z).continuous)

/-- The actual fixed-level trigonometric interpolant between continuous maps. -/
noncomputable def tensorTrigContinuous {d : ℕ} (N : ℕ) (f : C(X d, ℂ)) : C(X d, ℂ) :=
  ⟨trigSparseGrid N f, trigSparseGrid_continuous_forall N f⟩

theorem continuous_tensorTrigContinuous {d : ℕ} (N : ℕ) : Continuous (tensorTrigContinuous (d := d) N) := by
  have he (f : C(X d, ℂ)) : tensorTrigContinuous N f =
      ∑ z : tensorSparseGridNodes d N, f z.val • tensorTrigSampleBasis N z := by
    ext x
    simpa only [tensorTrigContinuous, ContinuousMap.coe_mk, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply] using congrFun (trigSparseGrid_eq_tensorTrigSampleBasis N f) x
  rw [show tensorTrigContinuous (d := d) N =
    fun f => ∑ z : tensorSparseGridNodes d N, f z.val • tensorTrigSampleBasis N z from funext he]
  apply continuous_finsetSum
  intro z _
  have hEval : Continuous (fun f : C(X d, ℂ) => f z.val) := continuous_eval_const z.val
  have hBasis : Continuous (fun _ : C(X d, ℂ) => tensorTrigSampleBasis N z) := continuous_const
  exact hEval.smul hBasis

end SparseGridCertificate
