import SparseGridCertificate.TensorHaarTables
import SparseGridCertificate.TensorCellTower

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private noncomputable abbrev H (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (X d))

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem sum_Icc_torusAxisHaarProjection (hp : p ≠ ∞) (i : Fin (d + 1))
    {l u : ℕ} (h : l ≤ u) :
    (∑ k ∈ Finset.Icc l u, torusAxisHaarProjection hp i k) =
      torusAxisDyadicAverage hp i u - if 0 < l then torusAxisDyadicAverage hp i (l - 1) else 0 := by
  have he : Finset.Icc l u = Finset.Ico l (u + 1) := by ext k; simp [Nat.lt_succ_iff]
  rw [he, Finset.sum_Ico_eq_sub _ (Nat.le_succ_of_le h), sum_range_torusAxisHaarProjection]
  cases l with
  | zero => simp
  | succ l => simp [sum_range_torusAxisHaarProjection]

private def haarBoxEndpoints (N : ℕ) (b : WhitneyBlock (d + 1))
    (mask : Fin (d + 1) → Bool) (i : Fin (d + 1)) : ℕ :=
  if mask i then b.haarLower N i - 1 else b.haarUpper N i

private noncomputable def axisHaarEndpoint (hp : p ≠ ∞) (N : ℕ) (b : WhitneyBlock (d + 1))
    (i : Fin (d + 1)) (side : Bool) : H d p →L[ℂ] H d p :=
  if side then
    if 0 < b.haarLower N i then -torusAxisDyadicAverage hp i (b.haarLower N i - 1) else 0
  else torusAxisDyadicAverage hp i (b.haarUpper N i)

set_option maxHeartbeats 750000 in
private theorem axisHaarEndpoint_sum (hp : p ≠ ∞) {N : ℕ} {b : WhitneyBlock (d + 1)}
    (hb : b.Valid N) (i : Fin (d + 1)) :
    (∑ k ∈ Finset.Icc (b.haarLower N i) (b.haarUpper N i), torusAxisHaarProjection hp i k) =
      ∑ side : Bool, axisHaarEndpoint hp N b i side := by
  rw [sum_Icc_torusAxisHaarProjection hp i (b.haarEnd_bounds hb i).1, Fintype.sum_bool]
  simp only [axisHaarEndpoint, Bool.false_eq_true, if_false, if_true]
  split_ifs <;> abel

private theorem stencilSign_eq_listProd (mask : Fin (d + 1) → Bool) :
    stencilSign mask = ((List.finRange (d + 1)).map (fun i => if mask i then (-1 : ℂ) else 1)).prod := by
  rw [← List.prod_toFinset _ (List.nodup_finRange _), List.toFinset_finRange, ← Finset.prod_filter]
  simp [stencilSign]

private theorem foldr_axisHaarEndpoint (hp : p ≠ ∞) (N : ℕ) (b : WhitneyBlock (d + 1))
    (is : List (Fin (d + 1))) (mask : Fin (d + 1) → Bool) (x : H d p) :
    is.foldr (fun i z => axisHaarEndpoint hp N b i (mask i) z) x =
      if ∀ i ∈ is, mask i = true → 0 < b.haarLower N i then
        ((is.map (fun i => if mask i then (-1 : ℂ) else 1)).prod) •
          torusTensorAverageProjection hp is (haarBoxEndpoints N b mask) x
      else 0 := by
  induction is with
  | nil => simp [torusTensorAverageProjection]
  | cons i is ih =>
    rw [List.foldr_cons, ih]
    have hgood : (∀ k ∈ i :: is, mask k = true → 0 < b.haarLower N k) ↔
        (mask i = true → 0 < b.haarLower N i) ∧ (∀ k ∈ is, mask k = true → 0 < b.haarLower N k) := by
      simp only [List.mem_cons, forall_eq_or_imp]
    by_cases htail : ∀ k ∈ is, mask k = true → 0 < b.haarLower N k
    · rw [ite_eq_left htail]
      cases hmask : mask i with
      | false =>
        have hall := hgood.mpr ⟨fun h => by simp [hmask] at h, htail⟩
        rw [ite_eq_left hall]
        simp [axisHaarEndpoint, haarBoxEndpoints, torusTensorAverageProjection, hmask]
      | true =>
        by_cases hlow : 0 < b.haarLower N i
        · rw [ite_eq_left (hgood.mpr ⟨fun _ => hlow, htail⟩)]
          simp [axisHaarEndpoint, haarBoxEndpoints, torusTensorAverageProjection, hmask, hlow]
        · rw [ite_eq_right (fun h => hlow ((hgood.mp h).1 hmask))]
          simp [axisHaarEndpoint, hmask, hlow]
    · rw [ite_eq_right htail, ite_eq_right (fun h => htail (hgood.mp h).2), map_zero]

/-- The box of genuine tensor Haar projections is the signed stencil of
rectangular averaging projections, including zero lower endpoints. -/
theorem sum_torusTensorHaarProjection_eq_stencil (hp : p ≠ ∞) {N : ℕ} {b : WhitneyBlock (d + 1)}
    (hb : b.Valid N) (f : H d p) :
    (∑ u ∈ tensorHaarLevelBox N b, torusTensorHaarProjection hp (List.finRange (d + 1)) u f) =
      ∑ mask : Fin (d + 1) → Bool, if ∀ i, mask i = true → 0 < b.haarLower N i then
        stencilSign mask • torusTensorAverageProjection hp (List.finRange (d + 1)) (haarBoxEndpoints N b mask) f
        else 0 := by
  let A (i : Fin (d + 1)) (u : ℕ) : H d p →+ H d p := (torusAxisHaarProjection hp i u).toLinearMap.toAddMonoidHom
  let M (i : Fin (d + 1)) (s : Bool) : H d p →+ H d p := (axisHaarEndpoint hp N b i s).toLinearMap.toAddMonoidHom
  have he : tensorHaarLevelBox N b = Fintype.piFinset (fun i => Finset.Icc (b.haarLower N i) (b.haarUpper N i)) := by
    ext u
    simp only [mem_tensorHaarLevelBox, Fintype.mem_piFinset, Finset.mem_Icc, WhitneyBlock.HaarBoxInterval]
  have hf (u : Fin (d + 1) → ℕ) :
      torusTensorHaarProjection hp (List.finRange (d + 1)) u f = Fin.foldr (d + 1) (fun i z => A i (u i) z) f := by
    rw [Fin.foldr_eq_finRange_foldr]
    generalize List.finRange (d + 1) = is
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [torusTensorHaarProjection, List.foldr_cons, ContinuousLinearMap.comp_apply]
      exact congrArg (A i (u i)) ih
  have hm (i : Fin (d + 1)) (z : H d p) :
      (∑ k ∈ Finset.Icc (b.haarLower N i) (b.haarUpper N i), A i k z) = ∑ s : Bool, M i s z := by
    change (∑ k ∈ Finset.Icc (b.haarLower N i) (b.haarUpper N i), torusAxisHaarProjection hp i k z) =
      ∑ s : Bool, axisHaarEndpoint hp N b i s z
    rw [← sum_apply, axisHaarEndpoint_sum hp hb i, sum_apply]
  simp_rw [he, hf, sum_fin_foldr_addHom, hm]
  have hz := sum_fin_foldr_addHom (fun _ : Fin (d + 1) => (Finset.univ : Finset Bool)) M f
  rw [← hz]
  have hu : Fintype.piFinset (fun _ : Fin (d + 1) => (Finset.univ : Finset Bool)) = Finset.univ := by ext mask; simp
  rw [hu]
  apply Finset.sum_congr rfl
  intro mask _
  rw [Fin.foldr_eq_finRange_foldr]
  change (List.finRange (d + 1)).foldr (fun i z => axisHaarEndpoint hp N b i (mask i) z) f = _
  rw [foldr_axisHaarEndpoint, ← stencilSign_eq_listProd]
  simp only [List.mem_finRange, forall_const]

set_option maxHeartbeats 1500000 in
/-- Pointwise stencil representation for the genuine Haar box of a step
function, whenever its averaging levels fit inside the table's shape. -/
theorem torusTensorHaarProjection_box_table_ae (hp : p ≠ ∞) {N : ℕ} {b : WhitneyBlock (d + 1)}
    (hb : b.Valid N) {v : Fin (d + 1) → ℕ} (hv : ∀ i, b.haarUpper N i ≤ v i) (a : DyadicTable v) :
    (⇑(∑ u ∈ tensorHaarLevelBox N b, torusTensorHaarProjection hp (List.finRange (d + 1)) u (dyadicTableLp a p))) =ᵐ[volume]
      (fun x => ∑ mask : Fin (d + 1) → Bool, if ∀ i, mask i = true → 0 < b.haarLower N i then
        stencilSign mask * tensorCellAverage (haarBoxEndpoints N b mask) (dyadicTableFunction a) x else 0) := by
  rw [sum_torusTensorHaarProjection_eq_stencil hp hb]
  let E (mask : Fin (d + 1) → Bool) (x : X d) := if ∀ i, mask i = true → 0 < b.haarLower N i then
    stencilSign mask * tensorCellAverage (haarBoxEndpoints N b mask) (dyadicTableFunction a) x else 0
  have heq : (fun x => ∑ mask : Fin (d + 1) → Bool, E mask x) = ∑ mask : Fin (d + 1) → Bool, E mask := by
    funext x
    rw [Finset.sum_apply]
  change _ =ᵐ[volume] (fun x => ∑ mask : Fin (d + 1) → Bool, E mask x)
  rw [heq]
  refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun mask _ => ?_)
  unfold E
  by_cases h : ∀ i, mask i = true → 0 < b.haarLower N i
  · have hlevel (i : Fin (d + 1)) : haarBoxEndpoints N b mask i ≤ v i := by
      unfold haarBoxEndpoints
      split_ifs
      · exact (Nat.sub_le _ _).trans ((b.haarEnd_bounds hb i).1.trans (hv i))
      · exact hv i
    have he := torusTensorAverageProjection_table_eq_box hp _ v hlevel a
    rw [ite_eq_left h]
    have hs := Lp.coeFn_smul (stencilSign mask)
      (torusTensorAverageProjection hp (List.finRange (d + 1)) (haarBoxEndpoints N b mask) (dyadicTableLp a p))
    filter_upwards [hs, he] with x hx hx'
    rw [ite_eq_left h]
    change _ = stencilSign mask * tensorCellAverage _ (dyadicTableFunction a) x
    rw [hx]
    change stencilSign mask * _ = _
    rw [hx']
  · simp only [h, ite_false]
    exact Lp.coeFn_zero ℂ p (volume : Measure (X d))

end SparseGridCertificate
