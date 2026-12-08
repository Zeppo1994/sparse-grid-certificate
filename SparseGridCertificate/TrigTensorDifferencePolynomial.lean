import SparseGridCertificate.TrigTensorGridExact
import SparseGridCertificate.TrigTensorSampling
import SparseGridCertificate.TrigSharpSynthesisAxis
import SparseGridCertificate.FourierApproximation

namespace SparseGridCertificate

open scoped BigOperators TorusHaar Classical

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

/-- A rectangular frequency box large enough for a level-`j` hierarchical
kernel. -/
private def trigKernelModes (j : ℕ) : Finset ℤ :=
  if j = 0 then trigModes 0 else trigModes j ∪ trigModes (j - 1)

private noncomputable def trigKernelCoeff (j : ℕ) (z : UnitAddCircle) (n : ℤ) : ℂ :=
  (if n ∈ trigModes j then
    trigSampleCoeff j (fun t => if t = z then 1 else 0) n else 0) -
  (if j = 0 then 0 else if n ∈ trigModes (j - 1) then
    trigSampleCoeff (j - 1) (fun t => if t = z then 1 else 0) n else 0)

private theorem trigCoordinate_mul_separated {d : ℕ} (j : ℕ) (i : Fin d)
    (u : Fin d → UnitAddCircle → ℂ) (x : X d) :
    trigCoordinate j i (fun x => ∏ k, u k (x k)) x =
      ∏ k, Function.update u i (trigInterpolant j (u i)) k (x k) := by
  let C := ∏ k ∈ Finset.univ.erase i, u k (x k)
  have h (t : UnitAddCircle) :
      (∏ k, u k (Function.update x i t k)) = C * u i t := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, mul_comm C]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have he :
      (∏ k, Function.update u i (trigInterpolant j (u i)) k (x k)) =
        C * trigInterpolant j (u i) (x i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, mul_comm C]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  unfold trigCoordinate
  rw [funext h, he]
  exact congrFun (trigInterpolant_smul j C (u i)) (x i)

private theorem trigCoordinateDifference_mul_separated {d : ℕ} (j : ℕ) (i : Fin d)
    (u : Fin d → UnitAddCircle → ℂ) :
    trigCoordinateDifference j i (fun x : X d => ∏ k, u k (x k)) =
      fun x => ∏ k, Function.update u i (trigDifference j (u i)) k (x k) := by
  funext x
  let C := ∏ k ∈ Finset.univ.erase i, u k (x k)
  have hprod (z : UnitAddCircle → ℂ) :
      (∏ k, Function.update u i z k (x k)) = C * z (x i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, mul_comm C]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  unfold trigCoordinateDifference
  split_ifs with h
  · simp only [trigDifference, h, ite_true]
    exact trigCoordinate_mul_separated _ _ _ _
  · simp only [Pi.sub_apply, trigCoordinate_mul_separated, hprod, trigDifference,
      h, ite_false, mul_sub]

private theorem trigKernelCoeff_repr (j : ℕ) (z : UnitAddCircle) :
    trigDifference j (fun t => if t = z then 1 else 0) =
      fun x => ∑ n ∈ trigKernelModes j,
        trigKernelCoeff j z n * AddCircle.fourier n x := by
  classical
  funext x
  by_cases hj : j = 0
  · subst j
    simp [trigDifference, trigKernelModes, trigKernelCoeff, trigInterpolant]
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    let A := trigModes j
    let B := trigModes (j - 1)
    let q : UnitAddCircle → ℂ := fun t => if t = z then 1 else 0
    have hA' :
        (∑ n ∈ A ∪ B, (if n ∈ A then trigSampleCoeff j q n else 0) * AddCircle.fourier n x) =
          ∑ n ∈ A, trigSampleCoeff j q n * AddCircle.fourier n x := by
      calc
        _ = ∑ n ∈ A, (if n ∈ A then trigSampleCoeff j q n else 0) * AddCircle.fourier n x := by
          symm
          apply Finset.sum_subset (Finset.subset_union_left)
          intro n hn hnot
          simp [hnot]
        _ = _ := by simp
    have hB :
        (∑ n ∈ A ∪ B, (if n ∈ B then trigSampleCoeff (j - 1) q n else 0) * AddCircle.fourier n x) =
          ∑ n ∈ B, trigSampleCoeff (j - 1) q n * AddCircle.fourier n x := by
      calc
        _ = ∑ n ∈ B, (if n ∈ B then trigSampleCoeff (j - 1) q n else 0) * AddCircle.fourier n x := by
          symm
          apply Finset.sum_subset (Finset.subset_union_right)
          intro n hn hnot
          simp [hnot]
        _ = _ := by simp
    have hsum :
        (∑ n ∈ A ∪ B,
          ((if n ∈ A then trigSampleCoeff j q n else 0) -
            (if n ∈ B then trigSampleCoeff (j - 1) q n else 0)) *
              AddCircle.fourier n x) =
          (∑ n ∈ A, trigSampleCoeff j q n * AddCircle.fourier n x) -
            ∑ n ∈ B, trigSampleCoeff (j - 1) q n * AddCircle.fourier n x := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hA', hB]
    simp only [trigDifference, hj, if_neg hj]
    change trigInterpolant j q x - trigInterpolant (j - 1) q x = _
    simp only [trigKernelModes, hj, if_neg hj, ↓reduceIte, trigKernelCoeff]
    rw [hsum]
    simp only [trigInterpolant, A, B]

private theorem trigTensorDifference_product (d : ℕ) (v : Fin d → ℕ)
    (u : Fin d → UnitAddCircle → ℂ) :
    trigTensorDifference v (fun x : X d => ∏ i, u i (x i)) =
      fun x => ∏ i, trigDifference (v i) (u i) (x i) := by
  let L := List.ofFn fun i : Fin d => i
  have hL : L.Nodup := by simpa [L, List.finRange] using List.nodup_finRange d
  have hfold (is : List (Fin d)) (hi : is.Nodup) (U : Fin d → UnitAddCircle → ℂ) :
      is.foldl (fun g i => trigCoordinateDifference (v i) i g)
          (fun x : X d => ∏ k, U k (x k)) =
        fun x => ∏ k, (if k ∈ is then trigDifference (v k) (U k) else U k) (x k) := by
    induction is generalizing U with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldl_cons, trigCoordinateDifference_mul_separated,
        ih (List.nodup_cons.mp hi).2]
      funext x
      apply Finset.prod_congr rfl
      intro k _
      by_cases hki : k = i
      · subst k
        simp [(List.nodup_cons.mp hi).1]
      · simp [Function.update_of_ne hki, hki]
  have h := hfold L hL u
  simpa [trigTensorDifference, L, List.mem_ofFn, exists_eq, ite_true] using h

private noncomputable def tensorPointIndicator {d : ℕ} (z : X d) : X d → ℂ :=
  fun x => if x = z then 1 else 0

private noncomputable def trigTensorDifferenceLinear {d : ℕ} (v : Fin d → ℕ) :
    (X d → ℂ) →ₗ[ℂ] (X d → ℂ) where
  toFun := trigTensorDifference v
  map_add' := trigTensorDifference_add v
  map_smul' := trigTensorDifference_smul v

private theorem tensorDifference_expansion {d : ℕ} (v : Fin d → ℕ)
    (g : X d → ℂ) :
    trigTensorDifference v g =
      ∑ z ∈ tensorDyadicGridNodes v, g z •
        (fun x => ∏ i, trigDifference (v i) (fun t => if t = z i then 1 else 0) (x i)) := by
  classical
  let G := tensorDyadicGridNodes v
  have hgrid (y : X d) (hy : y ∈ trigTensorGrid v) : y ∈ G := by
    let k (i : Fin d) : Fin (2 ^ v i) := Classical.choose (hy i)
    have he : y = tensorDyadicNode v k := by
      funext i
      exact (Classical.choose_spec (hy i)).symm
    rw [he]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsample (y : X d) (hy : y ∈ trigTensorGrid v) :
      g y = (∑ z ∈ G, g z • tensorPointIndicator z) y := by
    have hmem : y ∈ G := hgrid y hy
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensorPointIndicator]
    rw [Finset.sum_eq_single y]
    · simp
    · intro z hz hzy
      simp [Ne.symm hzy]
    · exact fun h => (h hmem).elim
  have hcongr := trigTensorDifference_congr_samples v g
    (∑ z ∈ G, g z • tensorPointIndicator z) hsample
  rw [hcongr]
  change (trigTensorDifferenceLinear v) (∑ z ∈ G, g z • tensorPointIndicator z) = _
  rw [map_sum]
  simp only [map_smul, trigTensorDifferenceLinear]
  apply Finset.sum_congr rfl
  intro z hz
  have hprod : tensorPointIndicator z =
      fun x : X d => ∏ i, (if x i = z i then (1 : ℂ) else 0) := by
    funext x
    by_cases h : x = z
    · subst x
      simp [tensorPointIndicator]
    · have hne : ∃ i, x i ≠ z i := by
        by_contra hn
        push Not at hn
        exact h (funext hn)
      obtain ⟨i, hi⟩ := hne
      simp only [tensorPointIndicator, if_neg h]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
  change g z • trigTensorDifference v (tensorPointIndicator z) = _
  rw [hprod]
  change g z • trigTensorDifference v
      (fun x : X d => ∏ i, (fun t => if t = z i then (1 : ℂ) else 0) (x i)) = _
  rw [trigTensorDifference_product d v (fun i t => if t = z i then (1 : ℂ) else 0)]

private theorem trigKernelModes_frequency_bound (j : ℕ) (n : ℤ)
    (hn : n ∈ trigKernelModes j) : n.natAbs ≤ 2 ^ j := by
  by_cases hj : j = 0
  · subst j
    simp [trigKernelModes, trigModes] at hn
    subst n
    simp
  · simp only [trigKernelModes, hj, if_false, Finset.mem_union] at hn
    rcases hn with hn | hn
    · exact trigModes_frequency_bound j n hn
    · have hprev := trigModes_frequency_bound (j - 1) n hn
      exact hprev.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le j 1))

private theorem tensorKernel_polynomial {d : ℕ} (v : Fin d → ℕ)
    (z x : X d) :
    (∏ i, trigDifference (v i) (fun t => if t = z i then 1 else 0) (x i)) =
      ∑ n ∈ Fintype.piFinset (fun i => trigKernelModes (v i)),
        (∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x := by
  classical
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun i => trigKernelModes (v i)
  have hcoord (i : Fin d) :
      trigDifference (v i) (fun t => if t = z i then 1 else 0) (x i) =
        ∑ n ∈ trigKernelModes (v i),
          trigKernelCoeff (v i) (z i) n * AddCircle.fourier n (x i) := by
    exact congrFun (trigKernelCoeff_repr (v i) (z i)) (x i)
  simp_rw [hcoord]
  rw [Finset.prod_univ_sum]
  simp only [S, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.prod_mul_distrib]

/-- Each tensor hierarchical interpolation difference is a finite trigonometric
polynomial with a rectangular frequency support. -/
theorem trigTensorDifference_torusFinitePolynomial {d : ℕ}
    (v : Fin d → ℕ) (g : X d → ℂ) :
    ∃ S : Finset (Fin d → ℤ), ∃ c : (Fin d → ℤ) → ℂ,
      (∀ n ∈ S, ∀ i, (n i).natAbs ≤ 2 ^ v i) ∧
        trigTensorDifference v g = torusFinitePolynomial S c := by
  classical
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun i => trigKernelModes (v i)
  let c : (Fin d → ℤ) → ℂ := fun n =>
    ∑ z ∈ tensorDyadicGridNodes v,
      g z * ∏ i, trigKernelCoeff (v i) (z i) (n i)
  refine ⟨S, c, ?_, ?_⟩
  · intro n hn i
    exact trigKernelModes_frequency_bound (v i) (n i) ((Fintype.mem_piFinset.mp hn) i)
  · rw [tensorDifference_expansion]
    funext x
    unfold torusFinitePolynomial
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [tensorKernel_polynomial]
    calc
      (∑ z ∈ tensorDyadicGridNodes v,
          g z * ∑ n ∈ S,
            (∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x) =
        ∑ z ∈ tensorDyadicGridNodes v, ∑ n ∈ S,
          g z * ((∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x) := by
            apply Finset.sum_congr rfl
            intro z hz
            rw [Finset.mul_sum]
      _ = ∑ n ∈ S, ∑ z ∈ tensorDyadicGridNodes v,
          g z * ((∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x) :=
            Finset.sum_comm
      _ = ∑ n ∈ S,
          (∑ z ∈ tensorDyadicGridNodes v,
            g z * ∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x := by
            apply Finset.sum_congr rfl
            intro n hn
            calc
              (∑ z ∈ tensorDyadicGridNodes v,
                g z * ((∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x)) =
                  ∑ z ∈ tensorDyadicGridNodes v,
                    (g z * ∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x := by
                      apply Finset.sum_congr rfl
                      intro z hz
                      ring
              _ = _ := by rw [Finset.sum_mul]
      _ = ∑ n ∈ S, c n * UnitAddTorus.mFourier n x := by simp [c]

/-- The tensor difference has the exact half-open interpolation modes in each coordinate. -/
theorem trigTensorDifference_torusFinitePolynomial_exact_modes {d : ℕ}
    (v : Fin d → ℕ) (g : X d → ℂ) :
    ∃ S : Finset (Fin d → ℤ), ∃ c : (Fin d → ℤ) → ℂ,
      (∀ n ∈ S, ∀ i, n i ∈ trigModes (v i) ∨ (v i ≠ 0 ∧ n i ∈ trigModes (v i - 1))) ∧
        trigTensorDifference v g = torusFinitePolynomial S c := by
  classical
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun i => trigKernelModes (v i)
  let c : (Fin d → ℤ) → ℂ := fun n =>
    ∑ z ∈ tensorDyadicGridNodes v,
      g z * ∏ i, trigKernelCoeff (v i) (z i) (n i)
  refine ⟨S, c, ?_, ?_⟩
  · intro n hn i
    have h := (Fintype.mem_piFinset.mp hn) i
    by_cases hv : v i = 0
    · exact Or.inl (by simpa [trigKernelModes, hv] using h)
    · simp only [trigKernelModes, hv, if_false, Finset.mem_union] at h
      exact h.elim Or.inl (fun h => Or.inr ⟨hv, h⟩)
  · rw [tensorDifference_expansion]
    funext x
    unfold torusFinitePolynomial
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [tensorKernel_polynomial]
    calc
      (∑ z ∈ tensorDyadicGridNodes v,
          g z * ∑ n ∈ S,
            (∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x) =
        ∑ z ∈ tensorDyadicGridNodes v, ∑ n ∈ S,
          g z * ((∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x) := by
            apply Finset.sum_congr rfl
            intro z hz
            rw [Finset.mul_sum]
      _ = ∑ n ∈ S, ∑ z ∈ tensorDyadicGridNodes v,
          g z * ((∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x) :=
            Finset.sum_comm
      _ = ∑ n ∈ S,
          (∑ z ∈ tensorDyadicGridNodes v,
            g z * ∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x := by
            apply Finset.sum_congr rfl
            intro n hn
            calc
              (∑ z ∈ tensorDyadicGridNodes v,
                g z * ((∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x)) =
                  ∑ z ∈ tensorDyadicGridNodes v,
                    (g z * ∏ i, trigKernelCoeff (v i) (z i) (n i)) * UnitAddTorus.mFourier n x := by
                      apply Finset.sum_congr rfl
                      intro z hz
                      ring
              _ = _ := by rw [Finset.sum_mul]
      _ = ∑ n ∈ S, c n * UnitAddTorus.mFourier n x := by simp [c]

private theorem continuous_trigTensorDifference_of_polynomial {d : ℕ}
    (v : Fin d → ℕ) (g : X d → ℂ)
    (hg : ∃ S c, trigTensorDifference v g = torusFinitePolynomial S c) :
    Continuous (trigTensorDifference v g) := by
  obtain ⟨S, c, he⟩ := hg
  rw [he]
  exact continuous_torusFinitePolynomial S c

private theorem tensorPointIndicator_eq_prod {d : ℕ} (z : X d) :
    tensorPointIndicator z =
      fun x : X d => ∏ i, (fun t => if t = z i then (1 : ℂ) else 0) (x i) := by
  funext x
  by_cases h : x = z
  · subst x
    simp [tensorPointIndicator]
  · have hne : ∃ i, x i ≠ z i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hne
    simp only [tensorPointIndicator, if_neg h]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

private noncomputable def tensorDifferencePointBasis {d : ℕ}
    (v : Fin d → ℕ) (z : X d) : C(X d, ℂ) := by
  let g : X d → ℂ := tensorPointIndicator z
  have hg : ∃ S c, trigTensorDifference v g = torusFinitePolynomial S c := by
    obtain ⟨S, c, _, he⟩ := trigTensorDifference_torusFinitePolynomial v g
    exact ⟨S, c, he⟩
  exact ⟨trigTensorDifference v g,
    continuous_trigTensorDifference_of_polynomial v g hg⟩

private theorem tensorDifferencePointBasis_apply {d : ℕ}
    (v : Fin d → ℕ) (z x : X d) :
    tensorDifferencePointBasis v z x =
      ∏ i, trigDifference (v i) (fun t => if t = z i then 1 else 0) (x i) := by
  change trigTensorDifference v (tensorPointIndicator z) x = _
  rw [tensorPointIndicator_eq_prod]
  exact congrFun (trigTensorDifference_product d v
    (fun i t => if t = z i then (1 : ℂ) else 0)) x

/-- The fixed tensor difference is a continuous linear operator for the
uniform topology: it depends on only the finitely many tensor grid samples. -/
noncomputable def trigTensorDifferenceCLM {d : ℕ} (v : Fin d → ℕ) :
    C(X d, ℂ) →L[ℂ] C(X d, ℂ) :=
  ∑ z ∈ tensorDyadicGridNodes v,
    (ContinuousLinearMap.toSpanSingleton ℂ (tensorDifferencePointBasis v z)).comp
      (ContinuousMap.evalCLM ℂ z)

@[simp] theorem trigTensorDifferenceCLM_apply {d : ℕ} (v : Fin d → ℕ)
    (g : C(X d, ℂ)) :
    trigTensorDifferenceCLM v g = ⟨trigTensorDifference v g,
      trigTensorDifference_continuous v g g.continuous⟩ := by
  ext x
  simp only [trigTensorDifferenceCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousMap.evalCLM_apply]
  change (∑ z ∈ tensorDyadicGridNodes v,
    g z * tensorDifferencePointBasis v z x) = trigTensorDifference v g x
  rw [tensorDifference_expansion]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro z hz
  rw [tensorDifferencePointBasis_apply]

/-- Tensor differences commute with finite Fourier synthesis because they are
linear in the input data. -/
theorem trigTensorDifference_finset_sum_anyDim {d : ℕ} {ι : Type*} (v : Fin d → ℕ)
    (s : Finset ι) (F : ι → X d → ℂ) :
    trigTensorDifference v (∑ i ∈ s, F i) =
      ∑ i ∈ s, trigTensorDifference v (F i) := by
  classical
  let T := trigTensorDifferenceLinear v
  change T (∑ i ∈ s, F i) = _
  simp [T, trigTensorDifferenceLinear]

/-- On a product Fourier character, the tensor difference separates into the
one dimensional hierarchical differences. -/
theorem trigTensorDifference_mFourier {d : ℕ} (v : Fin d → ℕ) (n : Fin d → ℤ) :
    trigTensorDifference v (UnitAddTorus.mFourier n) =
      fun x => ∏ i, trigDifference (v i) (AddCircle.fourier (n i)) (x i) := by
  apply trigTensorDifference_product

private theorem trigModes_subset_of_le {a b : ℕ} (hab : a ≤ b) :
    trigModes a ⊆ trigModes b := by
  intro n hn
  by_cases ha : a = 0
  · subst a
    have hn0 : n = 0 := by simpa [trigModes] using hn
    subst n
    by_cases hb : b = 0
    · subst b
      simp [trigModes]
    · simp only [trigModes, hb, ↓reduceIte, Finset.mem_Ico]
      constructor
      · have hp : (0 : ℤ) ≤ 2 ^ (b - 1) := by positivity
        omega
      · have hp : (0 : ℤ) < 2 ^ (b - 1) := by positivity
        omega
  · have hb : b ≠ 0 := by omega
    have hnIco : -(2 ^ (a - 1) : ℤ) ≤ n ∧ n < 2 ^ (a - 1) := by
      simpa [trigModes, ha] using hn
    have hpNat : 2 ^ (a - 1) ≤ 2 ^ (b - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp : (2 ^ (a - 1) : ℤ) ≤ 2 ^ (b - 1) := by exact_mod_cast hpNat
    simp only [trigModes, hb, ↓reduceIte, Finset.mem_Ico]
    constructor <;> omega

private theorem trigInterpolant_fourier_of_mode {j : ℕ} {n : ℤ}
    (hn : n ∈ trigModes j) :
    trigInterpolant j (AddCircle.fourier n) = AddCircle.fourier n := by
  have h := trigInterpolant_reproduces_modes j {n}
    (fun m => if m = n then 1 else 0) (by
      intro m hm
      simp only [Finset.mem_singleton] at hm
      subst m
      exact hn)
  simpa using h

private theorem trigDifference_fourier_zero_above {M j : ℕ} {n : ℤ}
    (hMj : M < j) (hn : n ∈ trigModes M) :
    trigDifference j (AddCircle.fourier n) = 0 := by
  have hj : j ≠ 0 := by omega
  have hcurrent : n ∈ trigModes j := trigModes_subset_of_le (Nat.le_of_lt hMj) hn
  have hprevious : n ∈ trigModes (j - 1) :=
    trigModes_subset_of_le (by omega) hn
  funext x
  simp [trigDifference, hj, trigInterpolant_fourier_of_mode hcurrent,
    trigInterpolant_fourier_of_mode hprevious]

private theorem torusFinitePolynomial_eq_sum_smul {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    torusFinitePolynomial S c =
      ∑ n ∈ S, c n • (UnitAddTorus.mFourier n : X d → ℂ) := by
  funext x
  simp [torusFinitePolynomial, Pi.smul_apply, smul_eq_mul]

private theorem tensorDifference_mFourier_rect_sum {d : ℕ} (M : Fin d → ℕ)
    (n : Fin d → ℤ) (hn : ∀ i, n i ∈ trigModes (M i)) :
    ∑ v ∈ Fintype.piFinset (fun i => Finset.range (M i + 1)),
      trigTensorDifference v (UnitAddTorus.mFourier n) = UnitAddTorus.mFourier n := by
  classical
  funext x
  simp only [Finset.sum_apply]
  simp_rw [trigTensorDifference_mFourier]
  calc
    (∑ v ∈ Fintype.piFinset (fun i => Finset.range (M i + 1)),
        ∏ i, trigDifference (v i) (AddCircle.fourier (n i)) (x i)) =
      ∏ i, ∑ j ∈ Finset.range (M i + 1),
        trigDifference j (AddCircle.fourier (n i)) (x i) := by
          exact (Finset.prod_univ_sum
            (fun i => Finset.range (M i + 1))
            (fun i j => trigDifference j (AddCircle.fourier (n i)) (x i))).symm
    _ = ∏ i, trigInterpolant (M i) (AddCircle.fourier (n i)) (x i) := by
          apply Finset.prod_congr rfl
          intro i hi
          exact trigDifference_telescope (M i) (AddCircle.fourier (n i)) (x i)
    _ = ∏ i, AddCircle.fourier (n i) (x i) := by
          apply Finset.prod_congr rfl
          intro i hi
          exact congrFun (trigInterpolant_fourier_of_mode (hn i)) (x i)
    _ = UnitAddTorus.mFourier n x := by simp [UnitAddTorus.mFourier]

private theorem tensorDifference_mFourier_zero_of_not_rect {d : ℕ}
    (M v : Fin d → ℕ) (n : Fin d → ℤ)
    (hn : ∀ i, n i ∈ trigModes (M i))
    (hv : v ∉ Fintype.piFinset (fun i => Finset.range (M i + 1))) :
    trigTensorDifference v (UnitAddTorus.mFourier n) = 0 := by
  have hbad : ∃ i, M i < v i := by
    by_contra h
    have hle : ∀ i, v i ≤ M i := by
      intro i
      by_contra hnot
      exact h ⟨i, Nat.lt_of_not_ge hnot⟩
    apply hv
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i))
  obtain ⟨i, hi⟩ := hbad
  rw [trigTensorDifference_mFourier]
  funext x
  have hz : trigDifference (v i) (AddCircle.fourier (n i)) = 0 :=
    trigDifference_fourier_zero_above hi (hn i)
  simpa using Finset.prod_eq_zero (Finset.mem_univ i) (congrFun hz (x i))

private theorem torusFinitePolynomial_rect_sum {d : ℕ}
    (M : Fin d → ℕ) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ)
    (hmode : ∀ n ∈ S, ∀ i, n i ∈ trigModes (M i)) :
    ∑ v ∈ Fintype.piFinset (fun i => Finset.range (M i + 1)),
      trigTensorDifference v (torusFinitePolynomial S c) = torusFinitePolynomial S c := by
  classical
  funext x
  simp only [Finset.sum_apply]
  have hpiece (v : Fin d → ℕ) :
      trigTensorDifference v (torusFinitePolynomial S c) x =
        ∑ n ∈ S, c n * trigTensorDifference v (UnitAddTorus.mFourier n) x := by
    rw [torusFinitePolynomial_eq_sum_smul]
    rw [trigTensorDifference_finset_sum_anyDim]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      trigTensorDifference_smul]
  calc
    (∑ v ∈ Fintype.piFinset (fun i => Finset.range (M i + 1)),
        trigTensorDifference v (torusFinitePolynomial S c) x) =
      ∑ v ∈ Fintype.piFinset (fun i => Finset.range (M i + 1)),
        ∑ n ∈ S, c n * trigTensorDifference v (UnitAddTorus.mFourier n) x := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hpiece v
    _ = ∑ n ∈ S, ∑ v ∈ Fintype.piFinset (fun i => Finset.range (M i + 1)),
        c n * trigTensorDifference v (UnitAddTorus.mFourier n) x := Finset.sum_comm
    _ = ∑ n ∈ S, c n * UnitAddTorus.mFourier n x := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [← Finset.mul_sum]
          have hrect := tensorDifference_mFourier_rect_sum M n (hmode n hn)
          have hrectx := congrFun hrect x
          have hrectx' :
              (∑ v ∈ Fintype.piFinset (fun i => Finset.range (M i + 1)),
                trigTensorDifference v (UnitAddTorus.mFourier n) x) =
                  UnitAddTorus.mFourier n x := by
            simpa only [Finset.sum_apply] using hrectx
          rw [hrectx']
    _ = torusFinitePolynomial S c x := by simp [torusFinitePolynomial]

private theorem torusFinitePolynomial_difference_zero_of_not_rect {d : ℕ}
    (M v : Fin d → ℕ) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ)
    (hmode : ∀ n ∈ S, ∀ i, n i ∈ trigModes (M i))
    (hv : v ∉ Fintype.piFinset (fun i => Finset.range (M i + 1))) :
    trigTensorDifference v (torusFinitePolynomial S c) = 0 := by
  classical
  rw [torusFinitePolynomial_eq_sum_smul]
  rw [trigTensorDifference_finset_sum_anyDim]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    trigTensorDifference_smul]
  apply Finset.sum_eq_zero
  intro n hn
  rw [tensorDifference_mFourier_zero_of_not_rect M v n (hmode n hn) hv]
  simp

private theorem fourierLevelPolynomial_eq_torusFinitePolynomial {d : ℕ}
    (K : Finset (Fin d → ℕ)) (f : C(UnitAddTorus (Fin d), ℂ)) :
    (fourierLevelPolynomial K f : X d → ℂ) =
      torusFinitePolynomial (trigBandUnion K) (UnitAddTorus.mFourierCoeff f) := by
  funext x
  rw [fourierLevelPolynomial, trigBandPolynomial, synthesizeFourier_apply]
  change (∑ n : trigBandUnion K,
      UnitAddTorus.mFourierCoeff f n.val * UnitAddTorus.mFourier n.val x) =
    ∑ n ∈ trigBandUnion K, UnitAddTorus.mFourierCoeff f n * UnitAddTorus.mFourier n x
  exact (Finset.sum_coe_sort (trigBandUnion K)
    (fun n : Fin d → ℤ => UnitAddTorus.mFourierCoeff f n * UnitAddTorus.mFourier n x))

private theorem trigBandUnion_modes {d : ℕ} (K : Finset (Fin d → ℕ))
    (n : Fin d → ℤ) (hn : n ∈ trigBandUnion K) (i : Fin d) :
    n i ∈ trigModes (K.sup (fun k => k i) + 1) := by
  obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
  have hki : k i ≤ K.sup (fun k => k i) := Finset.le_sup (f := fun k => k i) hk
  have hband := (mem_frequencyBox k n).1 hnk i
  have hp : (2 : ℕ) ^ (k i) ≤ 2 ^ K.sup (fun k => k i) :=
    Nat.pow_le_pow_right (by omega) hki
  have hlt : (n i).natAbs < 2 ^ K.sup (fun k => k i) := hband.2.trans_le hp
  have hltZ : ((n i).natAbs : ℤ) < (2 ^ K.sup (fun k => k i) : ℤ) := by
    exact_mod_cast hlt
  have habs : |(n i : ℤ)| < (2 ^ K.sup (fun k => k i) : ℤ) := by
    simpa only [Int.abs_eq_natAbs] using hltZ
  have hbounds := abs_lt.mp habs
  have hM : 0 < K.sup (fun k => k i) + 1 := by omega
  simpa [trigModes, hM.ne] using And.intro (by omega) (by omega)

/-- Exact finite residual decomposition for every finite project Fourier
polynomial. The residual contains precisely its tensor differences above the
sparse-grid total-level cutoff. -/
theorem fourierLevelPolynomial_sparseGrid_residual {d : ℕ} (N : ℕ)
    (K : Finset (Fin d → ℕ)) (f : C(UnitAddTorus (Fin d), ℂ)) :
    let g := fourierLevelPolynomial K f
    ∃ t : Finset (Fin d → ℕ),
      (∀ v ∈ t, N ≤ ∑ i, v i) ∧
        (⇑g - trigSparseGrid N ⇑g = ∑ v ∈ t, trigTensorDifference v ⇑g) := by
  classical
  dsimp
  let M : Fin d → ℕ := fun i => K.sup (fun k => k i) + 1
  let S : Finset (Fin d → ℤ) := trigBandUnion K
  let c : (Fin d → ℤ) → ℂ := UnitAddTorus.mFourierCoeff f
  let R : Finset (Fin d → ℕ) := Fintype.piFinset (fun i => Finset.range (M i + 1))
  let low : Finset (Fin d → ℕ) := R.filter (fun v => (∑ i, v i) ≤ N)
  let t : Finset (Fin d → ℕ) := R.filter (fun v => N < ∑ i, v i)
  have hmode : ∀ n ∈ S, ∀ i, n i ∈ trigModes (M i) := by
    intro n hn i
    exact trigBandUnion_modes K n hn i
  have hg : (fourierLevelPolynomial K f : X d → ℂ) = torusFinitePolynomial S c := by
    simpa [S, c] using fourierLevelPolynomial_eq_torusFinitePolynomial K f
  have hrect : ∑ v ∈ R, trigTensorDifference v (fourierLevelPolynomial K f) =
      (fourierLevelPolynomial K f : X d → ℂ) := by
    rw [hg]
    exact torusFinitePolynomial_rect_sum M S c hmode
  have hout (v : Fin d → ℕ) (hv : v ∉ R) :
      trigTensorDifference v (fourierLevelPolynomial K f) = 0 := by
    rw [hg]
    exact torusFinitePolynomial_difference_zero_of_not_rect M v S c hmode hv
  have hlow_sub : low ⊆ trigIndexSet d N := by
    intro v hv
    have hvr : v ∈ R := (Finset.mem_filter.mp hv).1
    have hvn : (∑ i, v i) ≤ N := (Finset.mem_filter.mp hv).2
    exact (mem_trigIndexSet v).2 hvn
  have hsparse (x : X d) :
      (∑ v ∈ trigIndexSet d N, trigTensorDifference v (fourierLevelPolynomial K f) x) =
        ∑ v ∈ low, trigTensorDifference v (fourierLevelPolynomial K f) x := by
    symm
    apply Finset.sum_subset hlow_sub
    intro v hv hnot
    have hvN : (∑ i, v i) ≤ N := (mem_trigIndexSet v).1 hv
    have hvR : v ∉ R := by
      intro hmem
      apply hnot
      exact Finset.mem_filter.mpr ⟨hmem, hvN⟩
    exact congrFun (hout v hvR) x
  have hpart (x : X d) :
      (∑ v ∈ R, trigTensorDifference v (fourierLevelPolynomial K f) x) =
        (∑ v ∈ low, trigTensorDifference v (fourierLevelPolynomial K f) x) +
          ∑ v ∈ t, trigTensorDifference v (fourierLevelPolynomial K f) x := by
    rw [← Finset.sum_filter_add_sum_filter_not R
      (fun v => (∑ i, v i) ≤ N)
      (fun v => trigTensorDifference v (fourierLevelPolynomial K f) x)]
    simp [low, t, not_le]
  refine ⟨t, ?_, ?_⟩
  · intro v hv
    exact le_of_lt (Finset.mem_filter.mp hv).2
  · funext x
    change (fourierLevelPolynomial K f : X d → ℂ) x -
      trigSparseGrid N (fourierLevelPolynomial K f) x = _
    rw [trigSparseGrid]
    have hrectx := congrFun hrect x
    have hrectx' :
        (∑ v ∈ R, trigTensorDifference v (fourierLevelPolynomial K f) x) =
          (fourierLevelPolynomial K f : X d → ℂ) x := by
      simpa only [Finset.sum_apply] using hrectx
    rw [← hrectx', hsparse x, hpart x]
    abel
    simp only [Finset.sum_apply]

/-- Every finite sharp Fourier polynomial is exactly the sum of its tensor
hierarchical differences over one sufficiently large coordinate rectangle. -/
theorem trigTensorDifference_rect_sum_fourierLevelPolynomial {d : ℕ}
    (K : Finset (Fin d → ℕ)) (f : C(UnitAddTorus (Fin d), ℂ)) :
    ∑ v ∈ Fintype.piFinset (fun i => Finset.range (K.sup (fun k => k i) + 2)),
      trigTensorDifference v (fourierLevelPolynomial K f) = fourierLevelPolynomial K f := by
  let M : Fin d → ℕ := fun i => K.sup (fun k => k i) + 1
  have hg := fourierLevelPolynomial_eq_torusFinitePolynomial K f
  rw [hg]
  apply torusFinitePolynomial_rect_sum M (trigBandUnion K) (UnitAddTorus.mFourierCoeff f)
  intro n hn i
  exact trigBandUnion_modes K n hn i

/-- A tensor difference above the coordinate rectangle supporting a finite
Fourier-level polynomial vanishes. -/
theorem trigTensorDifference_fourierLevelPolynomial_eq_zero_of_outside {d : ℕ}
    (K : Finset (Fin d → ℕ)) (f : C(UnitAddTorus (Fin d), ℂ))
    (v : Fin d → ℕ) (hv : ∃ i, K.sup (fun k => k i) + 1 < v i) :
    trigTensorDifference v (fourierLevelPolynomial K f) = 0 := by
  let M : Fin d → ℕ := fun i => K.sup (fun k => k i) + 1
  have hnot : v ∉ Fintype.piFinset (fun i => Finset.range (M i + 1)) := by
    obtain ⟨i, hi⟩ := hv
    intro hmem
    have hvi := (Fintype.mem_piFinset.mp hmem) i
    simp only [Finset.mem_range] at hvi
    dsimp [M] at hvi
    omega
  rw [fourierLevelPolynomial_eq_torusFinitePolynomial K f]
  exact torusFinitePolynomial_difference_zero_of_not_rect M v (trigBandUnion K)
    (UnitAddTorus.mFourierCoeff f) (fun n hn i => trigBandUnion_modes K n hn i) hnot

/-- Any finite index set containing the support rectangle sums all tensor
differences of a finite Fourier-level polynomial to that polynomial. -/
theorem trigTensorDifference_finset_sum_fourierLevelPolynomial {d : ℕ}
    (K J : Finset (Fin d → ℕ)) (f : C(UnitAddTorus (Fin d), ℂ))
    (hJ : Fintype.piFinset (fun i => Finset.range (K.sup (fun k => k i) + 2)) ⊆ J) :
    ∑ v ∈ J, trigTensorDifference v (fourierLevelPolynomial K f) = fourierLevelPolynomial K f := by
  let R := Fintype.piFinset (fun i => Finset.range (K.sup (fun k => k i) + 2))
  have hzero (v : Fin d → ℕ) (hv : v ∉ R) :
      trigTensorDifference v (fourierLevelPolynomial K f) = 0 := by
    have hbad : ∃ i, K.sup (fun k => k i) + 1 < v i := by
      by_contra hn
      push_neg at hn
      apply hv
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_range.mpr
      have hi := hn i
      omega
    exact trigTensorDifference_fourierLevelPolynomial_eq_zero_of_outside K f v hbad
  calc
    _ = ∑ v ∈ R, trigTensorDifference v (fourierLevelPolynomial K f) := by
      symm
      apply Finset.sum_subset hJ
      intro v hv hnot
      rw [hzero v hnot]
    _ = fourierLevelPolynomial K f := by
      simpa only [R] using trigTensorDifference_rect_sum_fourierLevelPolynomial K f

end SparseGridCertificate
