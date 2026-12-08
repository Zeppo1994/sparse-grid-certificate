import SparseGridCertificate.FaurePieceEstimate
import SparseGridCertificate.DigitalCorrectionGlobalNet

open MeasureTheory Polynomial
open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))

noncomputable local instance (a : ℕ) : Fintype (FaureField a) := Fintype.ofFinite _

/-- On a sufficiently fine dyadic table, the global Faure rule conditioned
on the specified parent has the required normalized quadrature error. -/
theorem faureGlobalParentDyadicTable_finer_quadrature_error_bound
    {d a m N n : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (b : WhitneyBlock d) (parent : DyadicIndex (b.shape N)) (ell : Fin d → ℕ)
    (hqn : n < ∑ i, ell i)
    (hbudget : (∑ i, b.shape N i) + n + d * (a - 1) ≤ a * m)
    (T : DyadicTable (fun i => b.shape N i + ell i)) {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖(1 / (Fintype.card (FaureGlobalCellParentFiber (m := m) ha hd (b.shape N) parent) : ℝ)) •
        ∑ p : FaureGlobalCellParentFiber (m := m) ha hd (b.shape N) parent,
          dyadicTableFunction T (faurePivotRound N b n (faureGlobalDigitalPoint ha hd p.1)) -
      averageDyadicTable (b.shape N) T (tensorDyadicNode (b.shape N) parent)‖ ≤
      2 * ((2 : ℝ) ^ ((∑ i, ell i) - n + d)) ^ (1 / σ) *
        dyadicCellPowerMean (b.shape N) (dyadicTableFunction T) σ (tensorDyadicNode (b.shape N) parent) := by
  let level := b.shape N
  let q := ∑ i, ell i
  let I := FaureGlobalCellParentFiber (m := m) ha hd level parent
  let C := LocalDyadicChildren ell
  let rounded (p : I) := faurePivotRound N b n (faureGlobalDigitalPoint ha hd p.1)
  let cell (p : I) := dyadicParentLocalCellIndex level ell parent (rounded p)
  let step (c : C) := T (dyadicParentLocalIndex level ell parent c)
  let coarse := faureCoarseLevels ell n q rfl
  have hcoarse : (∑ i, coarse i) ≤ n := (faureCoarseLevels_sum_bounds ell n q rfl hqn.le (by omega)).2
  change (∑ i, level i) + n + d * (a - 1) ≤ a * m at hbudget
  have hsum : (∑ i, (level i + coarse i)) + d * (a - 1) ≤ a * m := by
    rw [Finset.sum_add_distrib]
    omega
  have hbits (i : Fin d) : level i + coarse i ≤ m * a := by
    calc
      _ ≤ ∑ j, (level j + coarse j) := Finset.single_le_sum (f := fun j => level j + coarse j) (fun _ _ => zero_le) (Finset.mem_univ _)
      _ ≤ a * m := Nat.le_of_add_right_le hsum
      _ = _ := Nat.mul_comm _ _
  have hsamp (p : I) : step (cell p) = dyadicTableFunction T (rounded p) := by
    dsimp [step, cell, rounded, dyadicTableFunction]
    congr 1
    funext i
    apply Fin.ext
    have hp := faureGlobalRounded_parentCell (n := n) ha hd b parent p
    have hloc := (dyadicParentLocalCellIndex_eq_iff level ell parent (rounded p) hp (cell p)).mp rfl
    rw [← congrFun hloc i]
    rfl
  have harray : (∑ p : I, dyadicTableFunction T (rounded p)) = ∑ p : I, step (cell p) :=
    Finset.sum_congr rfl fun p _ => (hsamp p).symm
  have hC : Fintype.card C = 2 ^ q := by
    simp [C, q, LocalDyadicChildren, Fintype.card_pi, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  have hcoeff : (↑(1 / (Fintype.card C : ℝ)) : ℂ) = ((2 : ℂ) ^ q)⁻¹ := by
    rw [show (Fintype.card C : ℝ) = (2 : ℝ) ^ q by exact_mod_cast hC, one_div]
    norm_cast
    simp
  have hmean : (1 / (Fintype.card C : ℝ)) • ∑ c : C, step c =
      averageDyadicTable level T (tensorDyadicNode level parent) := by
    rw [Complex.real_smul, hcoeff]
    exact (averageDyadicTable_eq_dyadicParentLocalMean level ell parent T).symm
  have hmoment : ((∑ c : C, ‖step c‖ ^ σ) / (Fintype.card C : ℝ)) ^ (1 / σ) =
      dyadicCellPowerMean level (dyadicTableFunction T) σ (tensorDyadicNode level parent) := by
    rw [one_div, show (Fintype.card C : ℝ) = (2 : ℝ) ^ q by exact_mod_cast hC]
    exact dyadicParentLocalPowerMean_eq_dyadicCellPowerMean level ell parent T (zero_le_one.trans hσ)
  have hlocal := faureGlobalParentStep_finer_quadrature_error_bound ha hd b parent ell
    (q := q) (n := n) rfl hqn hsum hbits step hσ
  change ‖(1 / (Fintype.card I : ℝ)) • ∑ p : I, dyadicTableFunction T (rounded p) -
        averageDyadicTable level T (tensorDyadicNode level parent)‖ ≤ _
  rw [harray, ← hmean, ← hmoment]
  exact hlocal

/-- The normalized average over the shared global net in one parent cell.
The global polynomial degree depends only on the exactness level. -/
noncomputable def sharedFaureParentMean {d a N : ℕ} (ha : a ≠ 0) (hd : d ≤ 2 ^ a)
    (b : WhitneyBlock d) (f : UnitAddTorus (Fin d) → ℂ) (parent : DyadicIndex (b.shape N)) : ℂ :=
  let m := faurePolynomialDegree d a (b.exactnessLevel N)
  let I := FaureGlobalCellParentFiber (m := m) ha hd (b.shape N) parent
  (1 / (Fintype.card I : ℝ)) •
    ∑ p : I, f (faurePivotRound N b (b.refinement N) (faureGlobalDigitalPoint ha hd p.1))

set_option maxHeartbeats 600000 in
/-- The genuine shared-net rule satisfies the coarser exactness and
the finer-cell error estimate used in the recovery argument. -/
theorem sharedFaurePieceQuadratureAt_of_parentMean {d a : ℕ}
    (ha : 0 < a) (hda : d + 1 ≤ 2 ^ a) (Q : TensorCellQuadrature d)
    (hQ : ∀ N b, b.Valid N → ∀ f parent, Q N b f parent = sharedFaureParentMean ha.ne' hda b f parent)
    {σ : ℝ} (hσ : 1 < σ) :
    TensorPieceQuadratureAt Q σ (((2 : ℝ) ^ (d + 1 : ℕ)) ^ σ⁻¹) := by
  intro N b hb v hv f x
  let shape := b.shape N
  let ell (i : Fin (d + 1)) := v i - shape i
  let n := b.refinement N
  let m := faurePolynomialDegree (d + 1) a (b.exactnessLevel N)
  let parent : DyadicIndex shape := fun i => dyadicCellIndex (shape i) (x i)
  let y := tensorDyadicNode shape parent
  let g := coordinateSamplingPieceList (List.finRange (d + 1)) v f
  have hshape := b.shape_le_of_samplingBoxInterval hb hv
  have hvsum : (∑ i, v i) = (∑ i, shape i) + ∑ i, ell i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Nat.add_sub_of_le (hshape i)).symm
  have hL : (∑ i, shape i) + n = b.exactnessLevel N := by
    have hl := (b.shape_total_le hb).trans (show N ≤ b.exactnessLevel N from Nat.le_add_right _ _)
    unfold n WhitneyBlock.refinement shape
    omega
  have hdegree := (faurePolynomialDegree_budget (d := d + 1) (a := a) (n := b.exactnessLevel N) ha).1
  have hT : ∃ T : DyadicTable (fun i => shape i + ell i), dyadicTableFunction T = g := by
    have he : (fun i => shape i + ell i) = v := funext fun i => Nat.add_sub_of_le (hshape i)
    rw [he, show g = coordinateSamplingPieceList (List.finRange (d + 1)) v f from rfl,
      tensorSamplingPieceList_eq_dyadicTableFunction]
    exact ⟨_, rfl⟩
  obtain ⟨T, hT⟩ := hT
  have hmean : averageDyadicTable shape T y = tensorCellAverage shape g y := by
    rw [← tensorCellAverage_stepTable _ _ (fun i => Nat.le_add_right (shape i) (ell i)), hT]
  have hpower : dyadicCellPowerMean shape g σ y = dyadicCellPowerMean shape g σ x := by
    unfold dyadicCellPowerMean
    simp only [y, tensorDyadicNode, dyadicCellIndex_node, parent]
  have hE : tensorQuadratureErrorFunction Q N b g x =
      sharedFaureParentMean ha.ne' hda b g parent - tensorCellAverage shape g y := by
    change Q N b g parent - tensorCellAverage shape g y = _
    rw [hQ N b hb g parent]
  constructor
  · intro hcoarse
    have hlevel : (∑ i, ell i) ≤ n := by omega
    have hbudget : (∑ i, (shape i + ell i)) + (d + 1) * (a - 1) ≤ a * m := by
      rw [Finset.sum_add_distrib, ← hvsum]
      exact (Nat.add_le_add_right hcoarse _).trans hdegree
    have hbits (i : Fin (d + 1)) : shape i + ell i ≤ m * a := by
      calc
        _ ≤ ∑ j, (shape j + ell j) := Finset.single_le_sum (f := fun j => shape j + ell j)
          (fun _ _ => zero_le) (Finset.mem_univ _)
        _ ≤ a * m := Nat.le_of_add_right_le hbudget
        _ = _ := Nat.mul_comm _ _
    have h := faureGlobalParentDyadicTable_average_exact ha.ne' hda b parent ell hlevel hbudget hbits T
    rw [hT, hmean] at h
    change sharedFaureParentMean ha.ne' hda b g parent = tensorCellAverage shape g y at h
    exact hE.trans (sub_eq_zero.mpr h)
  · intro hfiner
    have hqn : n < ∑ i, ell i := by omega
    have hgap : (∑ i, ell i) - n = (∑ i, v i) - b.exactnessLevel N := by omega
    have hbudget : (∑ i, shape i) + n + (d + 1) * (a - 1) ≤ a * m := by
      rw [hL]
      exact hdegree
    have h := faureGlobalParentDyadicTable_finer_quadrature_error_bound ha.ne' hda b parent ell
      hqn hbudget T hσ.le
    rw [hT, hmean, hpower, hgap] at h
    change ‖tensorQuadratureErrorFunction Q N b g x‖ ≤ _
    rw [hE]
    calc
      _ ≤ 2 * ((2 : ℝ) ^ ((∑ i, v i) - b.exactnessLevel N + (d + 1))) ^ σ⁻¹ *
          dyadicCellPowerMean shape g σ x := by
        unfold sharedFaureParentMean
        simpa only [one_div] using h
      _ = _ := by rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]; ring

end SparseGridCertificate
