import SparseGridCertificate.BlockCounting
import SparseGridCertificate.BlockStencils
import SparseGridCertificate.Hammersley
import SparseGridCertificate.TrigSampling

namespace SparseGridCertificate

abbrev DyadicIndex {d : ℕ} (shape : Fin d → ℕ) := (i : Fin d) → Fin (2 ^ shape i)

abbrev DyadicTable {d : ℕ} (shape : Fin d → ℕ) := DyadicIndex shape → ℂ

/-- Average a table over all fine cells whose left endpoints belong to the
averaging cell of the prescribed coarser shape. -/
noncomputable def averageDyadicTable {d : ℕ} {shape : Fin d → ℕ}
    (level : Fin d → ℕ) (table : DyadicTable shape) (x : UnitAddTorus (Fin d)) : ℂ :=
  let cells := (Finset.univ : Finset (DyadicIndex shape)).filter fun k =>
    ∀ i, dyadicCellIndex (level i) (tensorDyadicNode shape k i) = dyadicCellIndex (level i) (x i)
  (cells.card : ℂ)⁻¹ * ∑ k ∈ cells, table k

theorem averageDyadicTable_add {d : ℕ} {shape : Fin d → ℕ} (level : Fin d → ℕ)
    (a b : DyadicTable shape) (x : UnitAddTorus (Fin d)) :
    averageDyadicTable level (a + b) x =
      averageDyadicTable level a x + averageDyadicTable level b x := by
  simp [averageDyadicTable, Finset.sum_add_distrib, mul_add]

theorem averageDyadicTable_smul {d : ℕ} {shape : Fin d → ℕ} (level : Fin d → ℕ)
    (c : ℂ) (table : DyadicTable shape) (x : UnitAddTorus (Fin d)) :
    averageDyadicTable level (c • table) x = c * averageDyadicTable level table x := by
  simp [averageDyadicTable, Finset.mul_sum, mul_left_comm]

/-- The Haar levels with the block's first admissible sampling level. -/
def WhitneyBlock.pivotHaarFiber {d : ℕ} (N : ℕ) (block : WhitneyBlock d) : Finset ℕ :=
  (Finset.range (block.cutoff N + 1)).filter
    (fun u => pivotCutoff d (block.cutoff N) block.minimumScale u = block.start)

theorem WhitneyBlock.pivotHaarFiber_nonempty {d N : ℕ} {block : WhitneyBlock d}
    (h : block.Valid N) : (block.pivotHaarFiber N).Nonempty := by
  obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp h.2.2
  exact ⟨a, Finset.mem_filter.mpr ⟨ha, hea⟩⟩

def WhitneyBlock.pivotHaarLower {d : ℕ} (N : ℕ) (block : WhitneyBlock d) : ℕ :=
  if h : (block.pivotHaarFiber N).Nonempty then (block.pivotHaarFiber N).min' h else 0

def WhitneyBlock.pivotHaarUpper {d : ℕ} (N : ℕ) (block : WhitneyBlock d) : ℕ :=
  (block.pivotHaarFiber N).sup id

theorem WhitneyBlock.pivotHaarLower_mem {d N : ℕ} {block : WhitneyBlock d}
    (h : block.Valid N) : block.pivotHaarLower N ∈ block.pivotHaarFiber N := by
  rw [WhitneyBlock.pivotHaarLower, dif_pos (block.pivotHaarFiber_nonempty h)]
  exact Finset.min'_mem _ _

theorem WhitneyBlock.pivotHaarUpper_mem {d N : ℕ} {block : WhitneyBlock d}
    (h : block.Valid N) : block.pivotHaarUpper N ∈ block.pivotHaarFiber N := by
  obtain ⟨a, ha, hea⟩ := Finset.exists_mem_eq_sup
    (block.pivotHaarFiber N) (block.pivotHaarFiber_nonempty h) id
  change (block.pivotHaarFiber N).sup id ∈ block.pivotHaarFiber N
  rw [hea]
  exact ha

/-- Monotonicity of the cutoff makes each nonempty fiber an interval. -/
theorem WhitneyBlock.mem_pivotHaarFiber_iff {d N : ℕ} {block : WhitneyBlock d}
    (h : block.Valid N) (u : ℕ) :
    u ∈ block.pivotHaarFiber N ↔ block.pivotHaarLower N ≤ u ∧ u ≤ block.pivotHaarUpper N := by
  constructor
  · intro hu
    refine ⟨?_, Finset.le_sup (f := id) hu⟩
    rw [WhitneyBlock.pivotHaarLower, dif_pos (block.pivotHaarFiber_nonempty h)]
    exact Finset.min'_le _ _ hu
  · rintro ⟨hl, hh⟩
    have hlo := Finset.mem_filter.mp (block.pivotHaarLower_mem h)
    have hhi := Finset.mem_filter.mp (block.pivotHaarUpper_mem h)
    have hm := pivotCutoff_mono d (block.cutoff N) block.minimumScale
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hh.trans_lt (Finset.mem_range.mp hhi.1)), ?_⟩
    exact le_antisymm ((hm hh).trans_eq hhi.2) (hlo.2.symm.le.trans (hm hl))

theorem WhitneyBlock.pivotHaarUpper_le_cutoff {d N : ℕ} {block : WhitneyBlock d}
    (h : block.Valid N) : block.pivotHaarUpper N ≤ block.cutoff N := by
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (block.pivotHaarUpper_mem h)).1)

def WhitneyBlock.haarUpper {d : ℕ} (N : ℕ) (block : WhitneyBlock d) (i : Fin d) : ℕ :=
  if hi : i = block.pivot then block.pivotHaarUpper N else (block.tiles ⟨i, hi⟩).leftEnd

/-- The first Haar level at each coordinate of the block. -/
def WhitneyBlock.haarLower {d : ℕ} (N : ℕ) (block : WhitneyBlock d) (i : Fin d) : ℕ :=
  if hi : i = block.pivot then block.pivotHaarLower N else
    let tile := block.tiles ⟨i, hi⟩
    tile.leftIndex * tile.length

/-- The box Haar projection of a dyadic table, represented as a tensor
product of differences of finite averages. Masks that select level `-1`
in any coordinate contribute zero. -/
noncomputable def haarBoxOfTable {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (table : DyadicTable (block.shape N)) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ mask : Fin d → Bool,
    if ∀ i, mask i = true → 0 < block.haarLower N i then
      stencilSign mask * averageDyadicTable
        (fun i => if mask i then block.haarLower N i - 1 else block.haarUpper N i) table x
    else 0

theorem haarBoxOfTable_add {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (a b : DyadicTable (block.shape N)) (x : UnitAddTorus (Fin d)) :
    haarBoxOfTable N block (a + b) x =
      haarBoxOfTable N block a x + haarBoxOfTable N block b x := by
  unfold haarBoxOfTable
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro mask _
  split_ifs with h
  · rw [averageDyadicTable_add, mul_add]
  · simp

theorem haarBoxOfTable_smul {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (c : ℂ) (table : DyadicTable (block.shape N)) (x : UnitAddTorus (Fin d)) :
    haarBoxOfTable N block (c • table) x = c * haarBoxOfTable N block table x := by
  unfold haarBoxOfTable
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mask _
  split_ifs with h
  · rw [averageDyadicTable_smul]
    ring
  · simp

/-- The affine placement of a Hammersley point inside a dyadic parent. -/
noncomputable def parentHammersleyPoint {n : ℕ} (shape : Fin 2 → ℕ) (parent : DyadicIndex shape)
    (word : Fin n → Bool) : UnitAddTorus (Fin 2) :=
  fun i =>
    let z := hammersleyPoint word
    (((parent i).val : ℝ) + (if i = 0 then (z.1 : ℝ) else (z.2 : ℝ))) / (2 ^ shape i : ℝ)

/-- The finite Hammersley average on each parent averaging rectangle. -/
noncomputable def hammersleyAverageTable (N : ℕ) (block : WhitneyBlock 2)
    (f : UnitAddTorus (Fin 2) → ℂ) : DyadicTable (block.shape N) :=
  fun k => (2 : ℂ)⁻¹ ^ block.refinement N *
    ∑ word : Fin (block.refinement N) → Bool, f (parentHammersleyPoint (block.shape N) k word)

/-- All blocks in a tile family use the same planar quadrature (Remark 16). -/
theorem hammersleyAverageTable_same_family (N : ℕ) (pivot : Fin 2)
    (tiles : OtherCoordinate pivot → WhitneyTile) (start start' : ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) :
    hammersleyAverageTable N ⟨pivot, tiles, start⟩ f =
      hammersleyAverageTable N ⟨pivot, tiles, start'⟩ f := rfl

theorem hammersleyAverageTable_add (N : ℕ) (block : WhitneyBlock 2)
    (f g : UnitAddTorus (Fin 2) → ℂ) :
    hammersleyAverageTable N block (f + g) =
      hammersleyAverageTable N block f + hammersleyAverageTable N block g := by
  funext k
  simp [hammersleyAverageTable, Finset.sum_add_distrib, mul_add]

theorem hammersleyAverageTable_smul (N : ℕ) (block : WhitneyBlock 2)
    (c : ℂ) (f : UnitAddTorus (Fin 2) → ℂ) :
    hammersleyAverageTable N block (c • f) = c • hammersleyAverageTable N block f := by
  funext k
  simp [hammersleyAverageTable, Finset.mul_sum, mul_left_comm]

/-- The linear correction to the sparse-grid residual. -/
noncomputable def whitneyCorrection2 (N : ℕ) :
    (UnitAddTorus (Fin 2) → ℂ) →ₗ[ℂ] (UnitAddTorus (Fin 2) → ℂ) where
  toFun f x := ∑ block ∈ whitneyBlocks 2 N, haarBoxOfTable N block
    (hammersleyAverageTable N block (samplingBoxFilter N block f)) x
  map_add' f g := by
    funext x
    have h (block : WhitneyBlock 2) : samplingBoxFilter N block (f + g) =
        samplingBoxFilter N block f + samplingBoxFilter N block g :=
      funext (samplingBoxFilter_add N block f g)
    simp only [h, hammersleyAverageTable_add, haarBoxOfTable_add,
      Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    have h (block : WhitneyBlock 2) : samplingBoxFilter N block (c • f) =
        c • samplingBoxFilter N block f :=
      funext (samplingBoxFilter_smul N block c f)
    simp only [RingHom.id_apply, h, hammersleyAverageTable_smul,
      haarBoxOfTable_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The two-dimensional Haar sampling operator in the manuscript, with the
Haar projection of each block average evaluated on its finite table. -/
noncomputable def correctedSparseGrid2 (N : ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) (x : UnitAddTorus (Fin 2)) : ℂ :=
  sparseGridInterpolant2 N f x + whitneyCorrection2 N (f - sparseGridInterpolant2 N f) x

/-- The blended sampling operator uses the same Haar correction on the
trigonometric residual. -/
noncomputable def blendedSparseGrid2 (N : ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) : UnitAddTorus (Fin 2) → ℂ :=
  trigSparseGrid N f + correctedSparseGrid2 N (f - trigSparseGrid N f)

private noncomputable def piecewiseLinearOperator2 (N : ℕ) :
    (UnitAddTorus (Fin 2) → ℂ) →ₗ[ℂ] (UnitAddTorus (Fin 2) → ℂ) where
  toFun := sparseGridInterpolant2 N
  map_add' := sparseGridInterpolant2_add N
  map_smul' := sparseGridInterpolant2_smul N

private noncomputable def trigLinearOperator2 (N : ℕ) :
    (UnitAddTorus (Fin 2) → ℂ) →ₗ[ℂ] (UnitAddTorus (Fin 2) → ℂ) where
  toFun := trigSparseGrid N
  map_add' := trigSparseGrid_add N
  map_smul' := trigSparseGrid_smul N

/-- The corrected algorithm as a linear operator on pointwise functions. -/
noncomputable def correctedSparseGridLinear2 (N : ℕ) :
    (UnitAddTorus (Fin 2) → ℂ) →ₗ[ℂ] (UnitAddTorus (Fin 2) → ℂ) :=
  piecewiseLinearOperator2 N + (whitneyCorrection2 N).comp
    (LinearMap.id - piecewiseLinearOperator2 N)

theorem correctedSparseGridLinear2_apply (N : ℕ) (f : UnitAddTorus (Fin 2) → ℂ) :
    correctedSparseGridLinear2 N f = correctedSparseGrid2 N f := rfl

/-- The blended algorithm as a linear operator on pointwise functions. -/
noncomputable def blendedSparseGridLinear2 (N : ℕ) :
    (UnitAddTorus (Fin 2) → ℂ) →ₗ[ℂ] (UnitAddTorus (Fin 2) → ℂ) :=
  trigLinearOperator2 N + (correctedSparseGridLinear2 N).comp
    (LinearMap.id - trigLinearOperator2 N)

theorem blendedSparseGridLinear2_apply (N : ℕ) (f : UnitAddTorus (Fin 2) → ℂ) :
    blendedSparseGridLinear2 N f = blendedSparseGrid2 N f := rfl

/-- The stencil sites used by a block on all parent cells and net points. -/
noncomputable def blockCorrectionSites2 (N : ℕ) (block : WhitneyBlock 2) :
    Finset (UnitAddTorus (Fin 2)) := by
  classical
  exact (Finset.univ : Finset (DyadicIndex (block.shape N))).biUnion fun parent =>
    (Finset.univ : Finset (Fin (block.refinement N) → Bool)).biUnion fun word =>
      stencilSites N block (parentHammersleyPoint (block.shape N) parent word)

/-- The extra sites in the explicit corrected grid, before optionally
discarding sites on which the sparse-grid residual vanishes. -/
noncomputable def correctionSites2 (N : ℕ) : Finset (UnitAddTorus (Fin 2)) := by
  classical
  exact (whitneyBlocks 2 N).biUnion (blockCorrectionSites2 N)

set_option maxHeartbeats 600000 in
theorem correctedSparseGrid2_eq_of_eqOn_correctionSites {f g : UnitAddTorus (Fin 2) → ℂ}
    (N : ℕ) (hs : sparseGridInterpolant2 N f = sparseGridInterpolant2 N g)
    (h : ∀ x ∈ correctionSites2 N, f x = g x) :
    correctedSparseGrid2 N f = correctedSparseGrid2 N g := by
  classical
  funext x
  unfold correctedSparseGrid2
  rw [hs]
  change sparseGridInterpolant2 N g x +
      (∑ block ∈ whitneyBlocks 2 N, haarBoxOfTable N block
        (hammersleyAverageTable N block
          (samplingBoxFilter N block (f - sparseGridInterpolant2 N g))) x) =
    sparseGridInterpolant2 N g x +
      (∑ block ∈ whitneyBlocks 2 N, haarBoxOfTable N block
        (hammersleyAverageTable N block
          (samplingBoxFilter N block (g - sparseGridInterpolant2 N g))) x)
  apply congrArg (sparseGridInterpolant2 N g x + ·)
  apply Finset.sum_congr rfl
  intro block hb
  apply congrArg (fun table => haarBoxOfTable N block table x)
  funext parent
  unfold hammersleyAverageTable
  apply congrArg ((2 : ℂ)⁻¹ ^ block.refinement N * ·)
  apply Finset.sum_congr rfl
  intro word _
  apply samplingBoxFilter_eq_of_eqOn_stencilSites
  intro y hy
  have hym : y ∈ correctionSites2 N := Finset.mem_biUnion.mpr
    ⟨block, hb, Finset.mem_biUnion.mpr ⟨parent, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨word, Finset.mem_univ _, hy⟩⟩⟩
  simp [h y hym]

/-- The common node set for the corrected and blended operators. -/
noncomputable def correctedNodes2 (N : ℕ) : Finset (UnitAddTorus (Fin 2)) := by
  classical
  exact sparseGridNodes2 N ∪ correctionSites2 N

theorem correctedSparseGrid2_eq_of_eqOn_nodes (N : ℕ)
    (f g : UnitAddTorus (Fin 2) → ℂ) (h : ∀ x ∈ correctedNodes2 N, f x = g x) :
    correctedSparseGrid2 N f = correctedSparseGrid2 N g := by
  classical
  apply correctedSparseGrid2_eq_of_eqOn_correctionSites
  · exact sparseGridInterpolant2_eq_of_eq_on_nodes N f g
      (fun x hx => h x (Finset.mem_union_left _ hx))
  · exact fun x hx => h x (Finset.mem_union_right _ hx)

theorem blendedSparseGrid2_eq_of_eqOn_nodes (N : ℕ)
    (f g : UnitAddTorus (Fin 2) → ℂ) (h : ∀ x ∈ correctedNodes2 N, f x = g x) :
    blendedSparseGrid2 N f = blendedSparseGrid2 N g := by
  classical
  have ht := trigSparseGrid_congr_sparseGridNodes2 N f g
    (fun x hx => h x (Finset.mem_union_left _ hx))
  unfold blendedSparseGrid2
  rw [ht]
  apply congrArg (trigSparseGrid N g + ·)
  exact correctedSparseGrid2_eq_of_eqOn_nodes N _ _
    (fun x hx => by simp only [Pi.sub_apply, h x hx])

/-- Every placed Hammersley coordinate is a dyadic point at the sum of the
parent and refinement levels. -/
theorem parentHammersleyPoint_isDyadic {n : ℕ} (shape : Fin 2 → ℕ)
    (parent : DyadicIndex shape) (word : Fin n → Bool) (i : Fin 2) :
    ∃ k : Fin (2 ^ (shape i + n)), parentHammersleyPoint shape parent word i = dyadicNode _ k := by
  let digits := if i = 0 then List.ofFn word else List.ofFn (fun j => word j.rev)
  have hlen : digits.length = n := by by_cases hi : i = 0 <;> simp [digits, hi]
  let a := (parent i).val
  let b := binaryWordCode digits
  have hb : b < 2 ^ n := by
    simpa [b, hlen] using binaryWordCode_lt digits
  have ha : a + 1 ≤ 2 ^ shape i := Nat.succ_le_of_lt (parent i).isLt
  have hab : a * 2 ^ n + b < 2 ^ (shape i + n) := by
    rw [pow_add]
    calc
      _ < a * 2 ^ n + 2 ^ n := Nat.add_lt_add_left hb _
      _ = (a + 1) * 2 ^ n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ha
  refine ⟨⟨a * 2 ^ n + b, hab⟩, ?_⟩
  have hz : (if i = 0 then ((hammersleyPoint word).1 : ℝ) else ((hammersleyPoint word).2 : ℝ)) =
      (b : ℝ) / 2 ^ n := by
    by_cases hi : i = 0 <;> simp [hi, hammersleyPoint, b, digits, binaryWordPoint]
  unfold parentHammersleyPoint dyadicNode
  dsimp only
  rw [hz]
  congr 1
  change ((a : ℝ) + (b : ℝ) / 2 ^ n) / (2 ^ shape i : ℝ) =
    ((a * 2 ^ n + b : ℕ) : ℝ) / (2 ^ (shape i + n) : ℝ)
  push_cast
  rw [pow_add]
  field_simp

/-- A coarse dyadic node also has a fine-grid integer numerator. -/
theorem dyadicNode_eq_finer {l N : ℕ} (h : l ≤ N) (k : Fin (2 ^ l)) :
    ∃ k' : Fin (2 ^ N), dyadicNode l k = dyadicNode N k' := by
  have hp : (2 : ℕ) ^ l * 2 ^ (N - l) = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le h]
  refine ⟨⟨k.val * 2 ^ (N - l), ?_⟩, ?_⟩
  · rw [← hp]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (by positivity)
  · unfold dyadicNode
    congr 1
    push_cast
    have hr : (2 : ℝ) ^ l * 2 ^ (N - l) = 2 ^ N := by exact_mod_cast hp
    rw [← hr]
    field_simp

theorem dyadicLeftEndpoint_isDyadic (N j : ℕ) (x : UnitAddCircle) (hx : ∃ k, x = dyadicNode N k) :
    ∃ k, dyadicLeftEndpoint j x = dyadicNode N k := by
  by_cases hj : j ≤ N
  · exact dyadicNode_eq_finer hj (dyadicCellIndex j x)
  · obtain ⟨k, rfl⟩ := hx
    refine ⟨k, ?_⟩
    exact dyadicLeftEndpoint_fine_node (le_of_not_ge hj) k

/-- The stencil sites of a local net lie on the level-`N` dyadic grid if
the refinement leaves its pivot coordinate on that grid. -/
theorem stencilSites_parentHammersley_isDyadic {N n : ℕ} {block : WhitneyBlock 2}
    (hvalid : block.Valid N) (hlevel : block.cutoff N + n ≤ N)
    (parent : DyadicIndex (block.shape N)) (word : Fin n → Bool)
    {x : UnitAddTorus (Fin 2)}
    (hx : x ∈ stencilSites N block (parentHammersleyPoint (block.shape N) parent word)) :
    ∀ i, ∃ k, x i = dyadicNode N k := by
  classical
  obtain ⟨mask, _, hmask⟩ := Finset.mem_biUnion.mp hx
  let point := parentHammersleyPoint (block.shape N) parent word
  have heq : block.stencilNode N mask point = some x := Option.mem_toFinset.mp hmask
  unfold WhitneyBlock.stencilNode at heq
  split_ifs at heq with he
  · injection heq with hxe
    intro i
    rw [← hxe]
    have hi := he i
    let endpoint := block.stencilEndpoint N mask i
    by_cases hip : i = block.pivot
    · have hshape : block.shape N i = block.cutoff N := by simp [WhitneyBlock.shape, hip]
      obtain ⟨k, hk⟩ := parentHammersleyPoint_isDyadic (block.shape N) parent word i
      have hbudget : block.shape N i + n ≤ N := by
        rw [hshape]
        exact hlevel
      obtain ⟨k', hk'⟩ := dyadicNode_eq_finer hbudget k
      have hpoint : ∃ k', point i = dyadicNode N k' := ⟨k', hk.trans hk'⟩
      change ∃ k, (endpoint.node (point i)).getD (point i) = dyadicNode N k
      change endpoint.node (point i) ≠ none at hi
      generalize hend : endpoint = ep at hi ⊢
      cases ep with
      | zero => exact (hi rfl).elim
      | level j => exact dyadicLeftEndpoint_isDyadic N j _ hpoint
      | infinity => exact hpoint
    · let j : OtherCoordinate block.pivot := ⟨i, hip⟩
      have hbudget := block.nonpivot_level_le hvalid j
      change (block.tiles j).rightEnd ≤ N at hbudget
      change ∃ k, (endpoint.node (point i)).getD (point i) = dyadicNode N k
      change endpoint.node (point i) ≠ none at hi
      have hend :
          endpoint = .zero ∨ ∃ l, l ≤ N ∧ endpoint = .level l := by
        by_cases hm : mask i = true
        · have hlo : (block.tiles j).rightIndex * (block.tiles j).length ≤
              (block.tiles j).rightEnd := by
            have hp : 0 < (block.tiles j).length := pow_pos (by decide) _
            unfold WhitneyTile.rightEnd
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have he : endpoint = beforeLevel ((block.tiles j).rightIndex * (block.tiles j).length) := by
            simp [endpoint, WhitneyBlock.stencilEndpoint, WhitneyBlock.lowerEndpoint, hm, hip, j]
          rw [he]
          cases hindex : (block.tiles j).rightIndex * (block.tiles j).length with
          | zero => exact Or.inl rfl
          | succ l => exact Or.inr ⟨l, by omega, rfl⟩
        · right
          exact ⟨_, hbudget, by simp [endpoint, WhitneyBlock.stencilEndpoint,
            WhitneyBlock.upperEndpoint, hm, hip, j]⟩
      rcases hend with hzero | ⟨l, hl, hlevel⟩
      · rw [hzero] at hi
        exact (hi rfl).elim
      · rw [hlevel]
        exact dyadicNode_eq_finer hl (dyadicCellIndex l (point i))

/-- All added stencil sites lie on the manuscript's level-`N` dyadic grid. -/
theorem correctionSites2_isDyadic {N : ℕ} {x : UnitAddTorus (Fin 2)}
    (hx : x ∈ correctionSites2 N) : ∀ i, ∃ k, x i = dyadicNode N k := by
  classical
  obtain ⟨block, hb, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨parent, _, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨word, _, hx⟩ := Finset.mem_biUnion.mp hx
  have hv := mem_whitneyBlocks.mp hb
  exact stencilSites_parentHammersley_isDyadic hv (block.pivot_refined_level_le hv) parent word hx

/-- The planar sparse grid consists of level-`N` dyadic sites. -/
theorem sparseGridNodes2_isDyadic {N : ℕ} {x : UnitAddTorus (Fin 2)}
    (hx : x ∈ sparseGridNodes2 N) : ∀ i, ∃ k, x i = dyadicNode N k := by
  classical
  obtain ⟨a, ha, hs⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨b, hb, hs⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨ks, _, rfl⟩ := Finset.mem_image.mp hs
  have haN := Finset.mem_range.mp ha
  have hbN := Finset.mem_range.mp hb
  intro i
  fin_cases i
  · exact dyadicNode_eq_finer (show a ≤ N by omega) (ks 0)
  · exact dyadicNode_eq_finer (show b ≤ N by omega) (ks 1)

/-- The shared planar sampling nodes belong to the level-`N` dyadic grid. -/
theorem correctedNodes2_isDyadic {N : ℕ} {x : UnitAddTorus (Fin 2)}
    (hx : x ∈ correctedNodes2 N) : ∀ i, ∃ k, x i = dyadicNode N k := by
  classical
  rcases Finset.mem_union.mp hx with hs | hc
  · exact sparseGridNodes2_isDyadic hs
  · exact correctionSites2_isDyadic hc

private noncomputable def prolongSamples2 (N : ℕ) :
    (correctedNodes2 N → ℂ) →ₗ[ℂ] (UnitAddTorus (Fin 2) → ℂ) where
  toFun f x := if hx : x ∈ correctedNodes2 N then f ⟨x, hx⟩ else 0
  map_add' _ _ := by funext x; by_cases hx : x ∈ correctedNodes2 N <;> simp [hx]
  map_smul' _ _ := by funext x; by_cases hx : x ∈ correctedNodes2 N <;> simp [hx]

/-- Linear reconstruction of the Haar algorithm from its finite sample data. -/
noncomputable def correctedReconstruction2 (N : ℕ) :
    (correctedNodes2 N → ℂ) →ₗ[ℂ] (UnitAddTorus (Fin 2) → ℂ) :=
  (correctedSparseGridLinear2 N).comp (prolongSamples2 N)

/-- Linear reconstruction of the blended algorithm from the same sample data. -/
noncomputable def blendedReconstruction2 (N : ℕ) :
    (correctedNodes2 N → ℂ) →ₗ[ℂ] (UnitAddTorus (Fin 2) → ℂ) :=
  (blendedSparseGridLinear2 N).comp (prolongSamples2 N)

theorem correctedReconstruction2_samples (N : ℕ) (f : UnitAddTorus (Fin 2) → ℂ) :
    correctedReconstruction2 N (fun x => f x.val) = correctedSparseGrid2 N f := by
  change correctedSparseGrid2 N (prolongSamples2 N (fun x => f x.val)) = correctedSparseGrid2 N f
  exact correctedSparseGrid2_eq_of_eqOn_nodes N _ _ (by intro x hx; simp [prolongSamples2, hx])

theorem blendedReconstruction2_samples (N : ℕ) (f : UnitAddTorus (Fin 2) → ℂ) :
    blendedReconstruction2 N (fun x => f x.val) = blendedSparseGrid2 N f := by
  change blendedSparseGrid2 N (prolongSamples2 N (fun x => f x.val)) = blendedSparseGrid2 N f
  exact blendedSparseGrid2_eq_of_eqOn_nodes N _ _ (by intro x hx; simp [prolongSamples2, hx])

end SparseGridCertificate
