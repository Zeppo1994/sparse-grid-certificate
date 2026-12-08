import SparseGridCertificate.HaarAnalysisCells
import SparseGridCertificate.SamplingGeometry
import Mathlib.Algebra.BigOperators.Intervals

open MeasureTheory
open scoped ENNReal TorusHaar unitInterval

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)
private abbrev Sq := I × I
private noncomputable abbrev ν : Measure Sq := (volume : Measure I).prod (volume : Measure I)

/-- The levels retained by the Haar box of the block. The ordered pair is
in the order used by the Haar overlap inequality, second coordinate first. -/
def WhitneyBlock.haarLevelBox (N : ℕ) (block : WhitneyBlock 2) : Finset (ℕ × ℕ) :=
  Finset.Icc (block.haarLower 1) (block.haarUpper N 1) ×ˢ
    Finset.Icc (block.haarLower 0) (block.haarUpper N 0)

/-- All Haar averaging endpoints of the box can be evaluated on its table. -/
theorem WhitneyBlock.haarEnd_bounds {d N : ℕ} {block : WhitneyBlock d} (h : block.Valid N) (i : Fin d) :
    block.haarLower i ≤ block.haarUpper N i ∧ block.haarUpper N i ≤ block.shape N i := by
  by_cases hi : i = block.pivot
  · subst i
    refine ⟨by simp [WhitneyBlock.haarLower], ?_⟩
    have hb := ((WhitneyBlock.le_pivotHaarUpper_iff h (block.pivotHaarUpper N)).mp le_rfl).1
    simpa only [WhitneyBlock.haarUpper, WhitneyBlock.shape, dite_true, eq_self] using hb
  · simp only [WhitneyBlock.haarUpper, WhitneyBlock.haarLower, WhitneyBlock.shape, dif_neg hi, le_refl, and_true]
    unfold WhitneyTile.leftEnd
    rw [Nat.add_mul, one_mul]
    have hp : 0 < (block.tiles ⟨i, hi⟩).length := by simp [WhitneyTile.length]
    omega

theorem memLp_dyadicTableFunction {d : ℕ} {shape : Fin d → ℕ} (a : DyadicTable shape) (p : ℝ≥0∞) :
    MemLp (dyadicTableFunction a) p volume := by
  apply MemLp.of_bound (measurable_dyadicTableFunction a).aestronglyMeasurable
    (∑ k : DyadicIndex shape, ‖a k‖)
  exact Filter.Eventually.of_forall fun x =>
    Finset.single_le_sum (fun k _ => norm_nonneg (a k)) (Finset.mem_univ _)

/-- The Lp class of the step function represented by a finite table. -/
noncomputable def dyadicTableLp {d : ℕ} {shape : Fin d → ℕ} (a : DyadicTable shape) (p : ℝ≥0∞) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) :=
  (memLp_dyadicTableFunction a p).toLp (dyadicTableFunction a)

theorem dyadicTableLp_ae_eq {d : ℕ} {shape : Fin d → ℕ} (a : DyadicTable shape) (p : ℝ≥0∞) :
    dyadicTableLp a p =ᵐ[volume] dyadicTableFunction a := MemLp.coeFn_toLp _

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def rectangleAverage (hp : p ≠ ∞) (j k : ℕ) (f : Lp ℂ p ν) : Lp ℂ p ν :=
  liftFirst hp (dyadicAverage j) (liftSecond hp (dyadicAverage k) f)

theorem sum_tensorHaarBlock_rectangle (hp : p ≠ ∞) (j k : ℕ) (f : Lp ℂ p ν) :
    (∑ b ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (j + 1), tensorHaarBlock hp a b f) =
      rectangleAverage hp j k f := by
  have h₁ := liftFirst_signedHaarLevels hp (fun _ => 1) j (liftSecond hp (dyadicAverage k) f)
  have h₂ := liftSecond_signedHaarLevels hp (fun _ => 1) k f
  simp only [map_one, one_smul, signedHaarLevels_one] at h₁ h₂
  rw [h₂] at h₁
  simp_rw [liftFirst_finset_sum] at h₁
  unfold rectangleAverage
  rw [h₂, liftFirst_finset_sum, Finset.sum_comm]
  simpa only [tensorHaarBlock] using h₁.symm

private theorem sum_range_sub_rectangle (hp : p ≠ ∞) (l u : Fin 2 → ℕ) (hle : ∀ i, l i ≤ u i)
    (f : Lp ℂ p ν) :
    (∑ b ∈ Finset.Icc (l 1) (u 1), ∑ a ∈ Finset.Icc (l 0) (u 0), tensorHaarBlock hp a b f) =
      rectangleAverage hp (u 0) (u 1) f -
      (if 0 < l 0 then rectangleAverage hp (l 0 - 1) (u 1) f else 0) -
      (if 0 < l 1 then rectangleAverage hp (u 0) (l 1 - 1) f else 0) +
      (if 0 < l 0 ∧ 0 < l 1 then rectangleAverage hp (l 0 - 1) (l 1 - 1) f else 0) := by
  simp only [← Finset.Ico_succ_right_eq_Icc, Nat.succ_eq_add_one, Nat.succ_eq_succ]
  change (∑ b ∈ Finset.Ico (l 1) (u 1 + 1), ∑ a ∈ Finset.Ico (l 0) (u 0 + 1), _) = _
  rw [Finset.sum_Ico_eq_sub _ (show l 1 ≤ u 1 + 1 from Nat.le_succ_of_le (hle 1))]
  simp_rw [Finset.sum_Ico_eq_sub _ (show l 0 ≤ u 0 + 1 from Nat.le_succ_of_le (hle 0)), Finset.sum_sub_distrib]
  by_cases h₀ : 0 < l 0 <;> by_cases h₁ : 0 < l 1
  · have e₀ : l 0 = l 0 - 1 + 1 := by omega
    have e₁ : l 1 = l 1 - 1 + 1 := by omega
    conv_lhs => rw [e₀, e₁]
    simp only [h₀, h₁, true_and, ite_true, sum_tensorHaarBlock_rectangle]
    abel
  · have e₀ : l 0 = l 0 - 1 + 1 := by omega
    have e₁ : l 1 = 0 := by omega
    conv_lhs => rw [e₀, e₁]
    simp only [h₀, h₁, and_false, ite_true, ite_false, Finset.range_zero, Finset.sum_empty,
      sub_zero, add_zero, sum_tensorHaarBlock_rectangle]
  · have e₀ : l 0 = 0 := by omega
    have e₁ : l 1 = l 1 - 1 + 1 := by omega
    conv_lhs => rw [e₀, e₁]
    simp only [h₀, h₁, false_and, ite_true, ite_false, Finset.range_zero, Finset.sum_empty,
      sub_zero, add_zero, sum_tensorHaarBlock_rectangle, Finset.sum_const_zero]
  · have e₀ : l 0 = 0 := by omega
    have e₁ : l 1 = 0 := by omega
    conv_lhs => rw [e₀, e₁]
    simp only [h₀, h₁, false_and, and_false, ite_false, Finset.range_zero, Finset.sum_empty,
      sub_zero, add_zero, sum_tensorHaarBlock_rectangle, Finset.sum_const_zero]

private theorem rectangleAverage_table_ae_eq {shape : Fin 2 → ℕ} (hp : p ≠ ∞)
    (j : Fin 2 → ℕ) (hj : ∀ i, j i ≤ shape i) (a : DyadicTable shape) :
    rectangleAverage hp (j 0) (j 1) (torusToSquareLp (dyadicTableLp a p)) =ᵐ[ν]
      (averageDyadicTable j a ∘ squareToTorus) := by
  have he := tensorDyadicAverage_ae_eq_torusCellAverage hp j (dyadicTableLp a p)
  refine he.trans (Filter.Eventually.of_forall fun x => ?_)
  change torusTensorCellAverage j (dyadicTableLp a p) (squareToTorus x) = averageDyadicTable j a (squareToTorus x)
  rw [averageDyadicTable_eq_setAverage j hj]
  exact average_congr (ae_restrict_of_ae (dyadicTableLp_ae_eq a p))

private noncomputable def tensorMaskSum {E : Type*} [AddCommGroup E] [Module ℂ E]
    (l u : Fin 2 → ℕ) (g : (Fin 2 → ℕ) → E) : E :=
  ∑ mask : Fin 2 → Bool,
    if ∀ i, mask i = true → 0 < l i then
      stencilSign mask • g (fun i => if mask i then l i - 1 else u i)
    else 0

private theorem tensorMaskSum_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    (l u : Fin 2 → ℕ) (g : ℕ → ℕ → E) :
    tensorMaskSum l u (fun m => g (m 0) (m 1)) = g (u 0) (u 1) -
      (if 0 < l 0 then g (l 0 - 1) (u 1) else 0) -
      (if 0 < l 1 then g (u 0) (l 1 - 1) else 0) +
      (if 0 < l 0 ∧ 0 < l 1 then g (l 0 - 1) (l 1 - 1) else 0) := by
  have hm : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![true, false], ![false, true], ![true, true]} := by decide
  have hs₀₀ : stencilSign (![false, false] : Fin 2 → Bool) = 1 := by
    unfold stencilSign
    rw [show (Finset.univ.filter (fun i : Fin 2 => ![false, false] i)).card = 0 by decide, pow_zero]
  have hs₁₀ : stencilSign (![true, false] : Fin 2 → Bool) = -1 := by
    unfold stencilSign
    rw [show (Finset.univ.filter (fun i : Fin 2 => ![true, false] i)).card = 1 by decide, pow_one]
  have hs₀₁ : stencilSign (![false, true] : Fin 2 → Bool) = -1 := by
    unfold stencilSign
    rw [show (Finset.univ.filter (fun i : Fin 2 => ![false, true] i)).card = 1 by decide, pow_one]
  have hs₁₁ : stencilSign (![true, true] : Fin 2 → Bool) = 1 := by
    unfold stencilSign
    rw [show (Finset.univ.filter (fun i : Fin 2 => ![true, true] i)).card = 2 by decide]
    norm_num
  unfold tensorMaskSum
  rw [hm, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [hs₀₀, hs₁₀, hs₀₁, hs₁₁, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.false_eq_true, Bool.true_eq, false_implies, true_implies, true_and, and_true, ite_true, ite_false,
      one_smul, neg_smul]
    by_cases h₀ : 0 < l 0 <;> by_cases h₁ : 0 < l 1 <;> simp [h₀, h₁] <;> abel
  · decide
  · decide
  · decide

/-- The box correction evaluated on its finite table agrees almost everywhere
with the actual tensor Haar projections onto the specified level box. -/
theorem haarBoxOfTable_ae_eq_tensorHaar (hp : p ≠ ∞) {N : ℕ} {block : WhitneyBlock 2}
    (hb : block.Valid N) (a : DyadicTable (block.shape N)) :
    (haarBoxOfTable N block a ∘ squareToTorus) =ᵐ[ν]
      (∑ u ∈ block.haarLevelBox N, tensorHaarBlock hp u.2 u.1 (torusToSquareLp (dyadicTableLp a p))) := by
  let l := block.haarLower
  let u := block.haarUpper N
  let A := torusToSquareLp (dyadicTableLp a p)
  have hbox : (∑ v ∈ block.haarLevelBox N, tensorHaarBlock hp v.2 v.1 A) =
      tensorMaskSum l u (fun m => rectangleAverage hp (m 0) (m 1) A) := by
    unfold WhitneyBlock.haarLevelBox
    rw [Finset.sum_product, tensorMaskSum_eq l u (fun j k => rectangleAverage hp j k A)]
    exact sum_range_sub_rectangle hp l u (fun i => (block.haarEnd_bounds hb i).1) A
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_finsetSum _ _)
  change _ =ᵐ[ν] ⇑(∑ v ∈ block.haarLevelBox N, tensorHaarBlock hp v.2 v.1 A)
  rw [hbox, tensorMaskSum]
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_finsetSum _ _).symm
  unfold haarBoxOfTable
  let F (mask : Fin 2 → Bool) (x : Sq) := if ∀ i, mask i = true → 0 < l i then
    stencilSign mask * averageDyadicTable (fun i => if mask i then l i - 1 else u i) a (squareToTorus x)
    else 0
  have hF : (fun x => ∑ mask : Fin 2 → Bool, F mask x) = ∑ mask, F mask := by
    funext x
    rw [Finset.sum_apply]
  change (fun x => ∑ mask, F mask x) =ᵐ[ν] _
  rw [hF]
  apply eventuallyEq_sum
  intro mask _
  by_cases hm : ∀ i, mask i = true → 0 < l i
  · let m (i : Fin 2) := if mask i then l i - 1 else u i
    have hb' (i : Fin 2) : m i ≤ block.shape N i := by
      have hb₀ := block.haarEnd_bounds hb i
      dsimp only [m]
      split_ifs
      · exact (Nat.sub_le _ _).trans (hb₀.1.trans hb₀.2)
      · exact hb₀.2
    have he := rectangleAverage_table_ae_eq hp m hb' a
    have hsmul := Lp.coeFn_smul (stencilSign mask) (rectangleAverage hp (m 0) (m 1) A)
    filter_upwards [he, hsmul] with x hx hs
    dsimp only [F]
    rw [if_pos hm, if_pos hm]
    change stencilSign mask * averageDyadicTable m a (squareToTorus x) =
      (stencilSign mask • rectangleAverage hp (m 0) (m 1) A) x
    change rectangleAverage hp (m 0) (m 1) A x = averageDyadicTable m a (squareToTorus x) at hx
    rw [← hx, hs]
    rfl
  · simp only [F, hm, ite_false]
    exact (Lp.coeFn_zero (E := ℂ) (p := p) (μ := ν)).symm

/-- The table of exact normalized cell averages, indexed by the left
endpoints of the averaging grid. -/
noncomputable def exactDyadicTable (shape : Fin 2 → ℕ) (f : X → ℂ) : DyadicTable shape :=
  fun k => torusTensorCellAverage shape f (tensorDyadicNode shape k)

theorem dyadicTableFunction_exactDyadicTable (shape : Fin 2 → ℕ) (f : X → ℂ) :
    dyadicTableFunction (exactDyadicTable shape f) = torusTensorCellAverage shape f := by
  funext x
  unfold dyadicTableFunction exactDyadicTable torusTensorCellAverage
  simp only [tensorDyadicNode, dyadicCellIndex_node]

private theorem torusToSquareLp_exactDyadicTable (hp : p ≠ ∞) (shape : Fin 2 → ℕ) (f : Lp ℂ p (volume : Measure X)) :
    torusToSquareLp (dyadicTableLp (exactDyadicTable shape f) p) =
      rectangleAverage hp (shape 0) (shape 1) (torusToSquareLp f) := by
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving (dyadicTableLp (exactDyadicTable shape f) p)
    measurePreserving_squareToTorus
  have h₂ := measurePreserving_squareToTorus.quasiMeasurePreserving.ae_eq_comp
    (dyadicTableLp_ae_eq (exactDyadicTable shape f) p)
  rw [dyadicTableFunction_exactDyadicTable] at h₂
  exact h₁.trans (h₂.trans (tensorDyadicAverage_ae_eq_torusCellAverage hp shape f).symm)

/-- Genuine tensor Haar projection commutes with the rectangular average;
it is retained whenever each level is below the corresponding endpoint. -/
theorem tensorHaarBlock_rectangleAverage (hp : p ≠ ∞) (a b j k : ℕ) (f : Lp ℂ p ν) :
    tensorHaarBlock hp a b (rectangleAverage hp j k f) =
      if a ≤ j ∧ b ≤ k then tensorHaarBlock hp a b f else 0 := by
  classical
  rw [← sum_tensorHaarBlock_rectangle]
  change (tensorHaarBlockL hp a b) (∑ k' ∈ Finset.range (k + 1), ∑ j' ∈ Finset.range (j + 1),
    tensorHaarBlock hp j' k' f) = _
  simp only [map_sum, tensorHaarBlockL_apply, tensorHaarBlock_comp]
  by_cases ha : a ≤ j <;> by_cases hb : b ≤ k
  · rw [if_pos ⟨ha, hb⟩]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro j' _ hn
        simp [Ne.symm hn]
      · simp [Nat.lt_succ_of_le ha]
    · intro k' _ hn
      simp [Ne.symm hn]
    · simp [Nat.lt_succ_of_le hb]
  · rw [if_neg (fun h => hb h.2)]
    apply Finset.sum_eq_zero
    intro k' hk'
    have hb' : b ≠ k' := by have := Finset.mem_range.mp hk'; omega
    simp [hb']
  · rw [if_neg (fun h => ha h.1)]
    apply Finset.sum_eq_zero
    intro k' _
    apply Finset.sum_eq_zero
    intro j' hj'
    have ha' : a ≠ j' := by have := Finset.mem_range.mp hj'; omega
    simp [ha']
  · rw [if_neg (fun h => hb h.2)]
    apply Finset.sum_eq_zero
    intro k' hk'
    have hb' : b ≠ k' := by have := Finset.mem_range.mp hk'; omega
    simp [hb']

/-- Applying the Haar box to exact dyadic means is the exact Haar box of the
original function. Every level in the box lies below its averaging shape. -/
theorem haarBoxOfTable_exact_ae_eq_tensorHaar (hp : p ≠ ∞) {N : ℕ} {block : WhitneyBlock 2}
    (hb : block.Valid N) (f : Lp ℂ p (volume : Measure X)) :
    (haarBoxOfTable N block (exactDyadicTable (block.shape N) f) ∘ squareToTorus) =ᵐ[ν]
      (∑ u ∈ block.haarLevelBox N, tensorHaarBlock hp u.2 u.1 (torusToSquareLp f)) := by
  refine (haarBoxOfTable_ae_eq_tensorHaar hp hb _).trans (eventuallyEq_sum fun u hu => ?_)
  rw [torusToSquareLp_exactDyadicTable hp, tensorHaarBlock_rectangleAverage]
  have huv := Finset.mem_product.mp hu
  have hu₀ := (Finset.mem_Icc.mp huv.2).2.trans (block.haarEnd_bounds hb 0).2
  have hu₁ := (Finset.mem_Icc.mp huv.1).2.trans (block.haarEnd_bounds hb 1).2
  rw [if_pos ⟨hu₀, hu₁⟩]

end SparseGridCertificate
