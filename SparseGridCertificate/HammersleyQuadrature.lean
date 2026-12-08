import SparseGridCertificate.SamplingHammersleyQuadrature
import SparseGridCertificate.TensorCellTables

open MeasureTheory
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)

/-- The Hammersley average on the dyadic parent of the evaluation point. -/
noncomputable def hammersleyDyadicCellAverage (m : Fin 2 → ℕ) (n : ℕ) (f : X → ℂ) (x : X) : ℂ :=
  (2 : ℂ)⁻¹ ^ n * ∑ word : Fin n → Bool,
    f (parentHammersleyPoint m (fun i => dyadicCellIndex (m i) (x i)) word)

theorem hammersleyDyadicCellAverage_eq_averageTable (N : ℕ) (b : WhitneyBlock 2)
    (f : X → ℂ) (k : DyadicIndex (b.shape N)) :
    hammersleyDyadicCellAverage (b.shape N) (b.refinement N) f (tensorDyadicNode (b.shape N) k) =
      hammersleyAverageTable N b f k := by
  simp only [hammersleyDyadicCellAverage, hammersleyAverageTable, tensorDyadicNode, dyadicCellIndex_node]

private theorem dyadicTableFunction_parentHammersleyPoint {n a b : ℕ} (m : Fin 2 → ℕ)
    (k : DyadicIndex m) (T : DyadicTable (![m 0 + a, m 1 + b])) (word : Fin n → Bool) :
    dyadicTableFunction T (parentHammersleyPoint m k word) =
      T (parentLocalDyadicIndex m k (hammersleyFineCell word a b)) := by
  unfold dyadicTableFunction
  congr 1
  funext i
  have hmem := (parentHammersleyPoint_fineCell_iff word
    (hammersleyFineCell word a b).1 (hammersleyFineCell word a b).2).2 rfl
  fin_cases i
  · apply Fin.ext
    have h := (parentHammersleyPoint_cellNumber_iff_binaryCell
      m k word 0 a (hammersleyFineCell word a b).1).2 hmem.1
    change dyadicCellNumber (m 0 + a) (parentHammersleyPoint m k word 0) = _
    rw [h]
    symm
    exact parentLocalDyadicIndex_zero m k _
  · apply Fin.ext
    have h := (parentHammersleyPoint_cellNumber_iff_binaryCell
      m k word 1 b (hammersleyFineCell word a b).2).2 hmem.2
    change dyadicCellNumber (m 1 + b) (parentHammersleyPoint m k word 1) = _
    rw [h]
    symm
    exact parentLocalDyadicIndex_one m k _

/-- Proposition 8 for every step table and every parent shape. At and below
the available digit budget the means agree exactly. Above it the estimate
includes the endpoint power `σ = 1`. -/
theorem hammersleyDyadicCellAverage_stepTable {n a b : ℕ} (m : Fin 2 → ℕ)
    (T : DyadicTable (![m 0 + a, m 1 + b])) (x : X) :
    let g := dyadicTableFunction T
    ((a + b ≤ n) → hammersleyDyadicCellAverage m n g x = tensorCellAverage m g x) ∧
    (n < a + b → ∀ {σ : ℝ}, 1 ≤ σ →
      ‖hammersleyDyadicCellAverage m n g x - tensorCellAverage m g x‖ ≤
        2 * ((2 : ℝ) ^ (a + b - n)) ^ σ⁻¹ * dyadicCellPowerMean m g σ x) := by
  let k : DyadicIndex m := fun i => dyadicCellIndex (m i) (x i)
  let y := tensorDyadicNode m k
  let g := dyadicTableFunction T
  let F (z : BitIndex a b) := T (parentLocalDyadicIndex m k z)
  have hc (j : ℕ) : (2 : ℂ)⁻¹ ^ j = ((1 / (2 : ℝ) ^ j : ℝ) : ℂ) := by
    push_cast
    rw [one_div, ← inv_pow]
  have hq : hammersleyDyadicCellAverage m n g x =
      (1 / (2 : ℝ) ^ n) • ∑ word : Fin n → Bool, F (hammersleyFineCell word a b) := by
    unfold hammersleyDyadicCellAverage
    rw [hc, Complex.real_smul]
    congr 1
    exact Finset.sum_congr rfl fun word _ => dyadicTableFunction_parentHammersleyPoint m k T word
  have hm : tensorCellAverage m g x = (1 / (2 : ℝ) ^ (a + b)) • ∑ z : BitIndex a b, F z := by
    have hy : tensorCellAverage m g x = tensorCellAverage m g y := by
      unfold tensorCellAverage
      simp only [y, tensorDyadicNode, dyadicCellIndex_node, k]
    rw [hy, tensorCellAverage_stepTable m _ (by intro i; fin_cases i <;> simp) T, averageDyadicTable_eq_parentLocalMean]
    rw [Complex.real_smul, ← hc, inv_pow]
  constructor
  · intro hn
    obtain ⟨c, hc'⟩ : ∃ c : ℕ, n = a + c + b := ⟨n - (a + b), by omega⟩
    rw [hq, hm, hc', sum_hammersleyFineCell_eq_card_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ (2 ^ c) (∑ z : BitIndex a b, F z), smul_smul]
    have hn' : (1 / (2 : ℝ) ^ (a + c + b)) * ((2 ^ c : ℕ) : ℝ) = 1 / (2 : ℝ) ^ (a + b) := by
      rw [show a + c + b = (a + b) + c by omega, pow_add]
      push_cast
      field_simp
    rw [hn']
  · intro hn σ hσ
    rw [hq, hm]
    have ht := hammersley_finer_quadrature_error_bound hn F hσ
    have hp := parentLocalPowerMean_eq_dyadicCellPowerMean m k T (zero_le_one.trans hσ)
    have hxy := dyadicCellPowerMean_eq_of_cellIndices m g σ y x (fun i => by
      simp only [y, tensorDyadicNode, dyadicCellIndex_node, k])
    have hmean :
        ((∑ z : BitIndex a b, ‖F z‖ ^ σ) / (2 : ℝ) ^ (a + b)) ^ σ⁻¹ =
          dyadicCellPowerMean m g σ x :=
      hp.trans hxy
    simpa only [one_div, hmean] using ht

end SparseGridCertificate
