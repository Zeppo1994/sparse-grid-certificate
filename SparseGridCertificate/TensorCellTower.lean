import SparseGridCertificate.TensorCellTables

open MeasureTheory Set
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)

/-- Averaging the exact means on the fine dyadic cells gives the same
average on any containing coarser dyadic cell. -/
theorem tensorCellAverage_exactTensorDyadicTable {d : ℕ} (coarse fine : Fin d → ℕ)
    (hle : ∀ i, coarse i ≤ fine i) (f : X d → ℂ) (hf : Integrable f volume) (x : X d) :
    tensorCellAverage coarse (dyadicTableFunction (exactTensorDyadicTable fine f)) x =
      tensorCellAverage coarse f x := by
  classical
  let C (k : DyadicIndex fine) := Set.pi Set.univ (fun i => torusDyadicCell (fine i) (k i))
  let D := Set.pi Set.univ (fun i => torusDyadicCell (coarse i) (dyadicCellIndex (coarse i) (x i)))
  let S := (Finset.univ : Finset (DyadicIndex fine)).filter (fun k =>
    ∀ i, dyadicCellIndex (coarse i) (tensorDyadicNode fine k i) = dyadicCellIndex (coarse i) (x i))
  have hC (k : DyadicIndex fine) : MeasurableSet (C k) := MeasurableSet.univ_pi (fun i => measurableSet_torusDyadicCell _ _)
  have hcover : D = ⋃ k ∈ S, C k := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      let k : DyadicIndex fine := fun i => dyadicCellIndex (fine i) (y i)
      have hk : y ∈ C k := (mem_cell_iff fine k y).mpr fun _ => rfl
      have he := restriction_of_cell coarse hle x k
      by_cases hw : ∀ i, dyadicCellIndex (coarse i) (tensorDyadicNode fine k i) = dyadicCellIndex (coarse i) (x i)
      · exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hk⟩
      · rw [ite_eq_right hw] at he
        have hy' : y ∈ C k ∩ D := ⟨hk, hy⟩
        have hz : y ∈ (∅ : Set (X d)) := by rw [← he]; exact hy'
        exact (notMem_empty _ hz).elim
    · rintro ⟨k, hk, hy⟩
      have he := restriction_of_cell coarse hle x k
      rw [ite_eq_left (Finset.mem_filter.mp hk).2] at he
      have hy' : y ∈ C k ∩ D := he.symm ▸ hy
      exact hy'.2
  have hdis : Set.Pairwise (↑S : Set (DyadicIndex fine)) (fun a b => Disjoint (C a) (C b)) := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr fun y ha hb => hab ?_
    exact funext fun i => ((mem_cell_iff fine a y).mp ha i).symm.trans ((mem_cell_iff fine b y).mp hb i)
  have hInt : (∫ y in D, f y) = ∑ k ∈ S, ∫ y in C k, f y := by
    rw [hcover]
    exact integral_biUnion_finset S (fun k _ => hC k) hdis (fun _ _ => hf.integrableOn)
  have ht (k : DyadicIndex fine) : exactTensorDyadicTable fine f k =
      ((2 : ℝ≥0∞) ^ (∑ i, fine i)).toReal • ∫ y in C k, f y := by
    unfold exactTensorDyadicTable tensorCellAverage
    simp only [tensorDyadicNode, dyadicCellIndex_node]
    rw [setAverage_eq, measureReal_def, volume_tensorDyadicCell, ENNReal.toReal_inv, inv_inv]
  unfold tensorCellAverage
  rw [setAverage_eq, setAverage_eq]
  change (volume.real D)⁻¹ • (∫ y in D, dyadicTableFunction (exactTensorDyadicTable fine f) y) = _
  congr 1
  rw [integral_cell_dyadicTableFunction coarse hle, hInt]
  change (((2 : ℝ≥0∞) ^ (∑ i, fine i))⁻¹).toReal •
      (∑ k ∈ S, exactTensorDyadicTable fine f k) = _
  simp_rw [ht, ← Finset.smul_sum]
  rw [ENNReal.toReal_inv, smul_smul, inv_mul_cancel₀, one_smul]
  have hp : (0 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ (∑ i, fine i) := pos_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  exact (ENNReal.toReal_pos hp.ne' (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).ne'

end SparseGridCertificate
