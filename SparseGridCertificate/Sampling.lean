import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

namespace SparseGridCertificate

noncomputable section

/-! ### One-dimensional dyadic sampling on the unit torus

The half-open representative of a point in `UnitAddCircle` selects its dyadic
cell. The interpolant reads the function at the left endpoint of that cell.
-/

/-- The `k`th left endpoint in the level-`j` dyadic grid of the unit circle. -/
def dyadicNode (j : ℕ) (k : Fin (2 ^ j)) : UnitAddCircle :=
  (((k : ℕ) : ℝ) / (2 ^ j : ℝ) : UnitAddCircle)

/-- The canonical half-open representative of a dyadic grid node. -/
theorem dyadicNode_rep (j : ℕ) (k : Fin (2 ^ j)) :
    (AddCircle.equivIco (1 : ℝ) 0 (dyadicNode j k) : ℝ) =
      ((k : ℕ) : ℝ) / (2 ^ j : ℝ) := by
  have hmem : ((k : ℕ) : ℝ) / (2 ^ j : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    constructor
    · positivity
    · simpa using (div_lt_one (by positivity)).2
        (show ((k : ℕ) : ℝ) < (2 ^ j : ℝ) by exact_mod_cast k.isLt)
  simpa [dyadicNode] using
    congrArg Subtype.val
      (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) hmem)

/-- The natural-number index of the dyadic cell containing `x`. -/
def dyadicCellNumber (j : ℕ) (x : UnitAddCircle) : ℕ :=
  ⌊(2 ^ j : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)⌋₊

/-- Coarsening by `j - l` dyadic digits commutes with the cell-index map. -/
theorem dyadicCellNumber_coarsen {l j : ℕ} (hlj : l ≤ j) (x : UnitAddCircle) :
    dyadicCellNumber l x = dyadicCellNumber j x / 2 ^ (j - l) := by
  have hpowN : 2 ^ l * 2 ^ (j - l) = 2 ^ j := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpow : (2 ^ l : ℝ) * (2 ^ (j - l) : ℝ) = 2 ^ j := by exact_mod_cast hpowN
  have hratio (r : ℝ) :
      (2 ^ l : ℝ) * r = ((2 ^ j : ℝ) * r) / (2 ^ (j - l) : ℝ) := by
    calc
      _ = ((2 ^ l : ℝ) * (2 ^ (j - l) : ℝ) * r) / (2 ^ (j - l) : ℝ) := by
        field_simp
      _ = _ := by rw [hpow]
  unfold dyadicCellNumber
  rw [hratio]
  have hcast : (2 ^ (j - l) : ℝ) = ((2 ^ (j - l) : ℕ) : ℝ) := by norm_cast
  rw [hcast, Nat.floor_div_natCast]

/-- Coarsening a dyadic node gives its containing coarser node. -/
theorem dyadicCellNumber_node_coarsen {l j : ℕ} (hlj : l ≤ j)
    (k : Fin (2 ^ j)) :
    dyadicCellNumber l (dyadicNode j k) = k.val / 2 ^ (j - l) := by
  have hpowN : 2 ^ l * 2 ^ (j - l) = 2 ^ j := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpow : (2 ^ l : ℝ) * (2 ^ (j - l) : ℝ) = 2 ^ j := by exact_mod_cast hpowN
  have hratio : (2 ^ l : ℝ) * (((k : ℕ) : ℝ) / (2 ^ j : ℝ)) =
      ((k : ℕ) : ℝ) / (2 ^ (j - l) : ℝ) := by
    rw [← hpow]
    field_simp
  unfold dyadicCellNumber
  rw [dyadicNode_rep, hratio]
  have hcast : (2 ^ (j - l) : ℝ) = ((2 ^ (j - l) : ℕ) : ℝ) := by norm_cast
  rw [hcast, Nat.floor_div_eq_div]

/-- Refining the level of a dyadic node multiplies its index by the refinement factor. -/
theorem dyadicCellNumber_node_refine {l j : ℕ} (hlj : l ≤ j)
    (k : Fin (2 ^ l)) :
    dyadicCellNumber j (dyadicNode l k) = k.val * 2 ^ (j - l) := by
  have hpowN : 2 ^ l * 2 ^ (j - l) = 2 ^ j := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpow : (2 ^ l : ℝ) * (2 ^ (j - l) : ℝ) = 2 ^ j := by exact_mod_cast hpowN
  have hratio : (2 ^ j : ℝ) * (((k : ℕ) : ℝ) / (2 ^ l : ℝ)) =
      ((k.val * 2 ^ (j - l) : ℕ) : ℝ) := by
    calc
      _ = ((2 ^ l : ℝ) * (2 ^ (j - l) : ℝ)) *
            (((k : ℕ) : ℝ) / (2 ^ l : ℝ)) := by rw [hpow]
      _ = _ := by field_simp; norm_cast; ring
  unfold dyadicCellNumber
  rw [dyadicNode_rep, hratio, Nat.floor_natCast]

/-- The half-open representative of `x` determines its left-endpoint cell. -/
def dyadicCellIndex (j : ℕ) (x : UnitAddCircle) : Fin (2 ^ j) := by
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)
  have hr := (AddCircle.equivIco (1 : ℝ) 0 x).property
  have hr0 : 0 ≤ r := by simpa [r] using hr.1
  have hr1 : r < 1 := by simpa [r] using hr.2
  have hscale : 0 ≤ (2 ^ j : ℝ) * r := mul_nonneg (by positivity) hr0
  have hlt : (2 ^ j : ℝ) * r < (2 ^ j : ℝ) := by
    calc
      (2 ^ j : ℝ) * r < (2 ^ j : ℝ) * 1 := mul_lt_mul_of_pos_left hr1 (by positivity)
      _ = (2 ^ j : ℝ) := by ring
  exact ⟨dyadicCellNumber j x, (Nat.floor_lt hscale).2 (by exact_mod_cast hlt)⟩

/-- The left endpoint of the level-`j` cell containing `x`. -/
def dyadicLeftEndpoint (j : ℕ) (x : UnitAddCircle) : UnitAddCircle :=
  dyadicNode j (dyadicCellIndex j x)

/-- The one-dimensional left-endpoint interpolant, viewed as a function on
`UnitAddTorus (Fin 1)`. -/
def leftEndpointInterpolant (j : ℕ)
    (f : UnitAddTorus (Fin 1) → ℂ) : UnitAddTorus (Fin 1) → ℂ :=
  fun x => f (fun _ => dyadicLeftEndpoint j (x 0))

/-- Sampling nodes are fixed by their own left-endpoint map. -/
theorem dyadicLeftEndpoint_node (j : ℕ) (k : Fin (2 ^ j)) :
    dyadicLeftEndpoint j (dyadicNode j k) = dyadicNode j k := by
  unfold dyadicLeftEndpoint dyadicCellIndex dyadicNode
  apply congrArg (fun n : Fin (2 ^ j) =>
    (((n : ℕ) : ℝ) / (2 ^ j : ℝ) : UnitAddCircle))
  apply Fin.ext
  change dyadicCellNumber j (dyadicNode j k) = k.val
  rw [dyadicCellNumber, dyadicNode_rep]
  have hcancel : (2 ^ j : ℝ) * (((k : ℕ) : ℝ) / (2 ^ j : ℝ)) = (k : ℝ) := by
    field_simp
  rw [hcancel, Nat.floor_natCast]

/-- The cell-index map recovers the index of a grid node. -/
theorem dyadicCellIndex_node (j : ℕ) (k : Fin (2 ^ j)) :
    dyadicCellIndex j (dyadicNode j k) = k := by
  apply Fin.ext
  change dyadicCellNumber j (dyadicNode j k) = k.val
  rw [dyadicCellNumber, dyadicNode_rep]
  have hcancel : (2 ^ j : ℝ) * (((k : ℕ) : ℝ) / (2 ^ j : ℝ)) = (k : ℝ) := by
    field_simp
  rw [hcancel, Nat.floor_natCast]

/-- Every coarser grid node is fixed by all finer interpolants. -/
theorem dyadicNode_refine {l j : ℕ} (hlj : l ≤ j) (k : Fin (2 ^ l)) :
    ∃ k' : Fin (2 ^ j), dyadicNode j k' = dyadicNode l k := by
  have hpowN : 2 ^ l * 2 ^ (j - l) = 2 ^ j := by
    rw [← Nat.pow_add]
    congr 1
    omega
  let k' : Fin (2 ^ j) := ⟨k.val * 2 ^ (j - l), by
    calc
      k.val * 2 ^ (j - l) < 2 ^ l * 2 ^ (j - l) :=
        Nat.mul_lt_mul_of_pos_right k.isLt (pow_pos (by decide) _)
      _ = 2 ^ j := hpowN⟩
  have hpow : (2 ^ l : ℝ) * (2 ^ (j - l) : ℝ) = 2 ^ j := by exact_mod_cast hpowN
  have hnode : dyadicNode j k' = dyadicNode l k := by
    apply congrArg (fun y : ℝ => (y : UnitAddCircle))
    change (k'.val : ℝ) / (2 ^ j : ℝ) = (k.val : ℝ) / (2 ^ l : ℝ)
    dsimp [k']
    field_simp
    have hN : k.val * (2 ^ (j - l) : ℕ) * (2 ^ l : ℕ) =
        (2 ^ j : ℕ) * k.val := by
      calc
        _ = k.val * (2 ^ l * 2 ^ (j - l)) := by ac_rfl
        _ = _ := by rw [hpowN]; ring
    exact_mod_cast hN
  exact ⟨k', hnode⟩

/-- Every coarser grid node is fixed by all finer interpolants. -/
theorem dyadicLeftEndpoint_fine_node {l j : ℕ} (hlj : l ≤ j)
    (k : Fin (2 ^ l)) :
    dyadicLeftEndpoint j (dyadicNode l k) = dyadicNode l k := by
  have hpowN : 2 ^ l * 2 ^ (j - l) = 2 ^ j := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpow : (2 ^ l : ℝ) * (2 ^ (j - l) : ℝ) = 2 ^ j := by exact_mod_cast hpowN
  let k' : Fin (2 ^ j) := ⟨k.val * 2 ^ (j - l), by
    calc
      k.val * 2 ^ (j - l) < 2 ^ l * 2 ^ (j - l) :=
        Nat.mul_lt_mul_of_pos_right k.isLt (pow_pos (by decide) _)
      _ = 2 ^ j := hpowN⟩
  have hidx : dyadicCellIndex j (dyadicNode l k) = k' := by
    apply Fin.ext
    change dyadicCellNumber j (dyadicNode l k) = k'.val
    simp [k', dyadicCellNumber_node_refine hlj]
  have hnode : dyadicNode j k' = dyadicNode l k := by
    apply congrArg (fun y : ℝ => (y : UnitAddCircle))
    change (k'.val : ℝ) / (2 ^ j : ℝ) = (k.val : ℝ) / (2 ^ l : ℝ)
    dsimp [k']
    field_simp
    have hN : k.val * (2 ^ (j - l) : ℕ) * (2 ^ l : ℕ) =
        (2 ^ j : ℕ) * k.val := by
      calc
        _ = k.val * (2 ^ l * 2 ^ (j - l)) := by ac_rfl
        _ = _ := by rw [hpowN]; ring
    exact_mod_cast hN
  unfold dyadicLeftEndpoint
  rw [hidx, hnode]

/-- Left-endpoint maps form a nested family of projections. -/
theorem dyadicLeftEndpoint_coarsen {l j : ℕ} (hlj : l ≤ j) (x : UnitAddCircle) :
    dyadicLeftEndpoint l (dyadicLeftEndpoint j x) = dyadicLeftEndpoint l x := by
  unfold dyadicLeftEndpoint
  apply congrArg (dyadicNode l)
  apply Fin.ext
  change dyadicCellNumber l (dyadicNode j (dyadicCellIndex j x)) =
    dyadicCellNumber l x
  rw [dyadicCellNumber_node_coarsen hlj]
  change dyadicCellNumber j x / 2 ^ (j - l) = dyadicCellNumber l x
  exact (dyadicCellNumber_coarsen hlj x).symm

/-- Sampling interpolation is idempotent across nested dyadic levels. -/
theorem leftEndpointInterpolant_comp_coarsen {l j : ℕ} (hlj : l ≤ j)
    (f : UnitAddTorus (Fin 1) → ℂ) :
    leftEndpointInterpolant l (leftEndpointInterpolant j f) =
      leftEndpointInterpolant l f := by
  funext x
  change (f fun i : Fin 1 => dyadicLeftEndpoint j (dyadicLeftEndpoint l (x 0))) =
    (f fun i : Fin 1 => dyadicLeftEndpoint l (x 0))
  apply congrArg f
  funext i
  exact dyadicLeftEndpoint_fine_node hlj (dyadicCellIndex l (x 0))

/-- A finer interpolant leaves every coarser interpolant's nodes unchanged. -/
theorem leftEndpointInterpolant_comp_refine {l j : ℕ} (hlj : l ≤ j)
    (f : UnitAddTorus (Fin 1) → ℂ) :
    leftEndpointInterpolant j (leftEndpointInterpolant l f) =
      leftEndpointInterpolant l f := by
  funext x
  change (f fun i : Fin 1 => dyadicLeftEndpoint l (dyadicLeftEndpoint j (x 0))) =
    (f fun i : Fin 1 => dyadicLeftEndpoint l (x 0))
  apply congrArg f
  funext i
  exact dyadicLeftEndpoint_coarsen hlj (x 0)

/-- The hierarchical difference at a given dyadic level. Level zero is the
constant interpolant, and higher levels are differences of consecutive
left-endpoint interpolants. -/
def samplingPiece : ℕ → (UnitAddTorus (Fin 1) → ℂ) → UnitAddTorus (Fin 1) → ℂ
  | 0, f => leftEndpointInterpolant 0 f
  | j + 1, f => leftEndpointInterpolant (j + 1) f - leftEndpointInterpolant j f

theorem leftEndpointInterpolant_sub (j : ℕ)
    (f g : UnitAddTorus (Fin 1) → ℂ) :
    leftEndpointInterpolant j (f - g) =
      leftEndpointInterpolant j f - leftEndpointInterpolant j g := by
  funext x
  simp [leftEndpointInterpolant]

/-- The dyadic interpolant discards a hierarchical difference above its
cutoff and preserves every piece up through the cutoff. -/
theorem leftEndpointInterpolant_samplingPiece (l j : ℕ)
    (f : UnitAddTorus (Fin 1) → ℂ) :
    leftEndpointInterpolant l (samplingPiece j f) =
      if j ≤ l then samplingPiece j f else 0 := by
  cases j with
  | zero =>
      simp only [samplingPiece]
      rw [leftEndpointInterpolant_comp_refine (Nat.zero_le l)]
      simp
  | succ j =>
      simp only [samplingPiece, leftEndpointInterpolant_sub]
      by_cases h : j + 1 ≤ l
      · rw [leftEndpointInterpolant_comp_refine h,
          leftEndpointInterpolant_comp_refine (by omega)]
        simp [h]
      · have hl : l ≤ j := by omega
        rw [leftEndpointInterpolant_comp_coarsen (by omega),
          leftEndpointInterpolant_comp_coarsen hl]
        simp [h]

/-- The hierarchical differences telescope to the level-`j` interpolant. -/
theorem sum_samplingPiece_eq_leftEndpointInterpolant (j : ℕ)
    (f : UnitAddTorus (Fin 1) → ℂ) :
    ∑ k ∈ Finset.range (j + 1), samplingPiece k f = leftEndpointInterpolant j f := by
  induction j with
  | zero => simp [samplingPiece]
  | succ j ih =>
      rw [Finset.sum_range_succ, ih, samplingPiece]
      abel

/-- A rectangular dyadic grid node in `d` coordinates. -/
def tensorDyadicNode {d : ℕ} (levels : Fin d → ℕ)
    (indices : (i : Fin d) → Fin (2 ^ levels i)) : UnitAddTorus (Fin d) :=
  fun i => dyadicNode (levels i) (indices i)

/-- Rectangular left-endpoint interpolation on a `d`-dimensional torus. -/
def tensorLeftEndpointInterpolant {d : ℕ} (levels : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  fun x => f (fun i => dyadicLeftEndpoint (levels i) (x i))

/-- Tensor interpolation is linear in the sampled function. -/
theorem tensorLeftEndpointInterpolant_add {d : ℕ} (levels : Fin d → ℕ)
    (f g : UnitAddTorus (Fin d) → ℂ) :
    tensorLeftEndpointInterpolant levels (f + g) =
      tensorLeftEndpointInterpolant levels f + tensorLeftEndpointInterpolant levels g := by
  funext x
  simp [tensorLeftEndpointInterpolant]

/-- Tensor interpolation reproduces all samples on its rectangular grid. -/
theorem tensorLeftEndpointInterpolant_apply_node {d : ℕ} (levels : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ)
    (indices : (i : Fin d) → Fin (2 ^ levels i)) :
    tensorLeftEndpointInterpolant levels f (tensorDyadicNode levels indices) =
      f (tensorDyadicNode levels indices) := by
  change f (fun i => dyadicLeftEndpoint (levels i) (dyadicNode (levels i) (indices i))) = _
  apply congrArg f
  funext i
  exact dyadicLeftEndpoint_node (levels i) (indices i)

/-- The finite set of nodes in a rectangular dyadic grid. -/
def tensorDyadicGridNodes {d : ℕ} (levels : Fin d → ℕ) :
    Finset (UnitAddTorus (Fin d)) :=
  Finset.univ.image (tensorDyadicNode levels)

/-- Distinct index vectors give distinct torus nodes. -/
theorem tensorDyadicNode_injective {d : ℕ} (levels : Fin d → ℕ) :
    Function.Injective (tensorDyadicNode levels) := by
  intro a b hab
  funext i
  apply Fin.ext
  have hcoord := congrFun hab i
  have ha := congrArg (dyadicCellIndex (levels i)) hcoord
  have habi : a i = b i := by
    simpa [tensorDyadicNode, dyadicCellIndex_node] using ha
  exact congrArg Fin.val habi

/-- A rectangular grid has exactly the product of its one-dimensional node counts. -/
theorem tensorDyadicGridNodes_card {d : ℕ} (levels : Fin d → ℕ) :
    (tensorDyadicGridNodes levels).card = ∏ i, 2 ^ levels i := by
  rw [tensorDyadicGridNodes, Finset.card_image_of_injective _
    (tensorDyadicNode_injective levels)]
  simp [Fintype.card_pi]

/-- Coordinate levels in the tensor sparse grid of total level at most `N`. -/
def tensorSparseLevels (d N : ℕ) : Finset (Fin d → ℕ) :=
  ((Finset.univ.image fun v : Fin d → Fin (N + 1) => fun i => (v i).val).filter
    (fun levels => ∑ i, levels i ≤ N))

/-- The multidimensional sparse-grid node set, as the union of all admissible
rectangular dyadic grids. -/
def tensorSparseGridNodes (d N : ℕ) : Finset (UnitAddTorus (Fin d)) :=
  (tensorSparseLevels d N).biUnion tensorDyadicGridNodes

/-- The dimension-`d` tensor sparse grid has at most the number of bounded
level vectors times the size `2^N` of each level-`N` rectangle. -/
theorem tensorSparseGridNodes_card_le (d N : ℕ) :
    (tensorSparseGridNodes d N).card ≤ (N + 1) ^ d * 2 ^ N := by
  classical
  have hgrid (levels : Fin d → ℕ) (hlevels : levels ∈ tensorSparseLevels d N) :
      (tensorDyadicGridNodes levels).card ≤ 2 ^ N := by
    rw [tensorDyadicGridNodes_card]
    rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right (by omega)
      (Finset.mem_filter.mp hlevels).2
  have hcover :
      ((tensorSparseLevels d N).biUnion tensorDyadicGridNodes).card ≤
        ∑ levels ∈ tensorSparseLevels d N, (tensorDyadicGridNodes levels).card :=
    Finset.card_biUnion_le
  calc
    (tensorSparseGridNodes d N).card ≤
        ∑ levels ∈ tensorSparseLevels d N, (tensorDyadicGridNodes levels).card := by
          simpa [tensorSparseGridNodes] using hcover
    _ ≤ ∑ _levels ∈ tensorSparseLevels d N, 2 ^ N := by
          apply Finset.sum_le_sum
          intro levels hlevels
          exact hgrid levels hlevels
    _ = (tensorSparseLevels d N).card * 2 ^ N := by simp
    _ ≤ (N + 1) ^ d * 2 ^ N := by
          apply Nat.mul_le_mul_right
          calc
            (tensorSparseLevels d N).card ≤
                (Finset.univ.image fun v : Fin d → Fin (N + 1) =>
                  fun i => (v i).val).card := by
                    simpa [tensorSparseLevels] using
                      (Finset.card_filter_le
                        (Finset.univ.image fun v : Fin d → Fin (N + 1) =>
                          fun i => (v i).val)
                        (fun levels => ∑ i, levels i ≤ N))
            _ ≤ Fintype.card (Fin d → Fin (N + 1)) := Finset.card_image_le
            _ = (N + 1) ^ d := by
                  simp [Fintype.card_fin]

/-- The sparse-grid count from Section 2: the level-zero first-coordinate knot
contributes `2^N` nodes, and each higher level contributes
`2^(j-1) * 2^(N-j)` new knots. -/
theorem sparseGridNodeCountFormula2 (N : ℕ) (hN : 0 < N) :
    2 ^ N + ∑ k ∈ Finset.range N, 2 ^ k * 2 ^ (N - (k + 1)) =
      2 ^ (N - 1) * (N + 2) := by
  have hsum : ∑ k ∈ Finset.range N, 2 ^ k * 2 ^ (N - (k + 1)) =
      N * 2 ^ (N - 1) := by
    calc
      (∑ k ∈ Finset.range N, 2 ^ k * 2 ^ (N - (k + 1))) =
          ∑ _k ∈ Finset.range N, 2 ^ (N - 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        have hexp : k + (N - (k + 1)) = N - 1 := by omega
        rw [← Nat.pow_add, hexp]
      _ = N * 2 ^ (N - 1) := by simp
  rw [hsum]
  have hpow : 2 ^ N = 2 ^ (N - 1) * 2 := by
    calc
      2 ^ N = 2 ^ ((N - 1) + 1) := by congr 1; omega
      _ = 2 ^ (N - 1) * 2 := by rw [Nat.pow_succ]
  rw [hpow]
  ring

/-- Interpolation in one coordinate, leaving all other coordinates fixed. -/
def coordinateInterpolant {d : ℕ} (i : Fin d) (j : ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  fun x => f (Function.update x i (dyadicLeftEndpoint j (x i)))

/-- Coordinate interpolation is linear. -/
theorem coordinateInterpolant_add {d : ℕ} (i : Fin d) (j : ℕ)
    (f g : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolant i j (f + g) = coordinateInterpolant i j f + coordinateInterpolant i j g := by
  funext x
  simp [coordinateInterpolant]

theorem coordinateInterpolant_smul {d : ℕ} (i : Fin d) (j : ℕ)
    (c : ℂ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolant i j (c • f) = c • coordinateInterpolant i j f := by
  funext x
  simp [coordinateInterpolant]

/-- Coordinate interpolants on distinct axes commute. -/
theorem coordinateInterpolant_commute {d : ℕ} (i i' : Fin d) (hii : i ≠ i')
    (j j' : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolant i j (coordinateInterpolant i' j' f) =
      coordinateInterpolant i' j' (coordinateInterpolant i j f) := by
  funext x
  simp only [coordinateInterpolant]
  congr 1
  simp only [Function.update_of_ne (Ne.symm hii), Function.update_of_ne hii]
  exact Function.update_comm hii _ _ x

/-- Coordinate interpolants at nested levels compose to the coarser interpolant. -/
theorem coordinateInterpolant_comp_coarsen {d : ℕ} (i : Fin d) {l j : ℕ}
    (hlj : l ≤ j) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolant i l (coordinateInterpolant i j f) = coordinateInterpolant i l f := by
  funext x
  have hfix : dyadicLeftEndpoint j (dyadicLeftEndpoint l (x i)) =
      dyadicLeftEndpoint l (x i) :=
    dyadicLeftEndpoint_fine_node hlj (dyadicCellIndex l (x i))
  simp only [coordinateInterpolant, Function.update_self]
  rw [hfix, Function.update_idem]

/-- A finer coordinate interpolant reproduces the coarser sampled values. -/
theorem coordinateInterpolant_comp_refine {d : ℕ} (i : Fin d) {l j : ℕ}
    (hlj : l ≤ j) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolant i j (coordinateInterpolant i l f) = coordinateInterpolant i l f := by
  funext x
  simp [coordinateInterpolant, dyadicLeftEndpoint_coarsen hlj]

/-- The hierarchical difference in one coordinate. -/
def coordinateSamplingPiece {d : ℕ} (i : Fin d) :
    ℕ → (UnitAddTorus (Fin d) → ℂ) → UnitAddTorus (Fin d) → ℂ
  | 0, f => coordinateInterpolant i 0 f
  | j + 1, f => coordinateInterpolant i (j + 1) f - coordinateInterpolant i j f

theorem coordinateInterpolant_sub {d : ℕ} (i : Fin d) (j : ℕ)
    (f g : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolant i j (f - g) = coordinateInterpolant i j f - coordinateInterpolant i j g := by
  funext x
  simp [coordinateInterpolant]

/-- Coordinate differences preserve addition. -/
theorem coordinateSamplingPiece_add {d : ℕ} (i : Fin d) (j : ℕ)
    (f g : UnitAddTorus (Fin d) → ℂ) :
    coordinateSamplingPiece i j (f + g) =
      coordinateSamplingPiece i j f + coordinateSamplingPiece i j g := by
  cases j with
  | zero => exact coordinateInterpolant_add i 0 f g
  | succ j => simp [coordinateSamplingPiece, coordinateInterpolant_add]; abel

theorem coordinateSamplingPiece_smul {d : ℕ} (i : Fin d) (j : ℕ)
    (c : ℂ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateSamplingPiece i j (c • f) = c • coordinateSamplingPiece i j f := by
  cases j with
  | zero => exact coordinateInterpolant_smul i 0 c f
  | succ j => simp [coordinateSamplingPiece, coordinateInterpolant_smul, smul_sub]

/-- Hierarchical differences on distinct coordinates commute. -/
theorem coordinateSamplingPiece_commute {d : ℕ} (i i' : Fin d) (hii : i ≠ i')
    (j j' : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateSamplingPiece i j (coordinateSamplingPiece i' j' f) =
      coordinateSamplingPiece i' j' (coordinateSamplingPiece i j f) := by
  funext x
  cases j with
  | zero =>
    cases j' with
    | zero => exact congrFun (coordinateInterpolant_commute i i' hii 0 0 f) x
    | succ j' =>
      simp only [coordinateSamplingPiece, coordinateInterpolant_sub]
      rw [coordinateInterpolant_commute i i' hii 0 (j' + 1) f,
        coordinateInterpolant_commute i i' hii 0 j' f]
  | succ j =>
    cases j' with
    | zero =>
      simp only [coordinateSamplingPiece, coordinateInterpolant_sub]
      rw [coordinateInterpolant_commute i i' hii (j + 1) 0 f,
        coordinateInterpolant_commute i i' hii j 0 f]
    | succ j' =>
      simp only [coordinateSamplingPiece, coordinateInterpolant_sub]
      rw [coordinateInterpolant_commute i i' hii (j + 1) (j' + 1) f,
        coordinateInterpolant_commute i i' hii (j + 1) j' f,
        coordinateInterpolant_commute i i' hii j (j' + 1) f,
        coordinateInterpolant_commute i i' hii j j' f]
      simp only [sub_eq_add_neg]
      simp only [Pi.add_apply, Pi.neg_apply]
      abel_nf

/-- Coordinate interpolation filters hierarchical differences exactly. -/
theorem coordinateInterpolant_samplingPiece {d : ℕ} (i : Fin d)
    (l j : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    coordinateInterpolant i l (coordinateSamplingPiece i j f) =
      if j ≤ l then coordinateSamplingPiece i j f else 0 := by
  cases j with
  | zero =>
      simp only [coordinateSamplingPiece]
      rw [coordinateInterpolant_comp_refine i (Nat.zero_le l)]
      simp
  | succ j =>
      simp only [coordinateSamplingPiece, coordinateInterpolant_sub]
      by_cases h : j + 1 ≤ l
      · rw [coordinateInterpolant_comp_refine i h,
          coordinateInterpolant_comp_refine i (by omega)]
        simp [h]
      · have hl : l ≤ j := by omega
        rw [coordinateInterpolant_comp_coarsen i (by omega),
          coordinateInterpolant_comp_coarsen i hl]
        simp [h]

/-- The coordinate differences telescope to the rectangular interpolant. -/
theorem sum_coordinateSamplingPiece_eq_interpolant {d : ℕ} (i : Fin d)
    (j : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    ∑ k ∈ Finset.range (j + 1), coordinateSamplingPiece i k f =
      coordinateInterpolant i j f := by
  induction j with
  | zero => simp [coordinateSamplingPiece]
  | succ j ih =>
      rw [Finset.sum_range_succ, ih, coordinateSamplingPiece]
      abel

/-- Coordinate differences distribute over finite sums. -/
theorem coordinateSamplingPiece_sum {d : ℕ} (i : Fin d) (j : ℕ)
    {α : Type*} (s : Finset α) (g : α → UnitAddTorus (Fin d) → ℂ) :
    coordinateSamplingPiece i j (∑ a ∈ s, g a) =
      ∑ a ∈ s, coordinateSamplingPiece i j (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      funext x
      cases j <;> simp [coordinateSamplingPiece, coordinateInterpolant]
  | @insert a s ha ih =>
      simp [Finset.sum_insert, ha, coordinateSamplingPiece_add, ih]

/-- Interpolation in a different coordinate is exact on a fixed dyadic node. -/
theorem coordinateInterpolant_eq_on_other_node {d : ℕ} (i i' : Fin d)
    (hii : i ≠ i') {level n : ℕ} (hlevel : level ≤ n)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (k : Fin (2 ^ level)) (v : UnitAddCircle)
    (hx : x i' = dyadicNode level k) :
    coordinateInterpolant i' n f (Function.update x i v) =
      f (Function.update x i v) := by
  have hfix : dyadicLeftEndpoint n ((Function.update x i v) i') =
      (Function.update x i v) i' := by
    simp only [Function.update_of_ne (Ne.symm hii)]
    rw [hx]
    exact dyadicLeftEndpoint_fine_node hlevel k
  simp only [coordinateInterpolant]
  rw [hfix, Function.update_eq_self]

/-- Coordinate interpolation is exact at samples on a coarser dyadic grid. -/
theorem coordinateInterpolant_apply_node {d : ℕ} (i : Fin d)
    {level j : ℕ} (hle : level ≤ j)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (k : Fin (2 ^ level)) (hx : x i = dyadicNode level k) :
    coordinateInterpolant i j f x = f x := by
  have hfix : dyadicLeftEndpoint j (x i) = x i := by
    rw [hx]
    exact dyadicLeftEndpoint_fine_node hle k
  simp [coordinateInterpolant, hfix, Function.update_eq_self]

/-- Above a sampled coordinate level, the corresponding hierarchical
difference vanishes at that node. -/
theorem coordinateSamplingPiece_eq_zero_of_node_lt {d : ℕ} (i : Fin d)
    {level j : ℕ} (hle : level < j)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (k : Fin (2 ^ level)) (hx : x i = dyadicNode level k) :
    coordinateSamplingPiece i j f x = 0 := by
  cases j with
  | zero => omega
  | succ j =>
      have h₁ := coordinateInterpolant_apply_node (i := i) (level := level)
        (j := j + 1) (by omega) f x k hx
      have h₀ := coordinateInterpolant_apply_node (i := i) (level := level)
        (j := j) (by omega) f x k hx
      simp [coordinateSamplingPiece, h₁, h₀]

/-- A tensor piece in the other coordinate does not change interpolation on a
fixed grid node. -/
theorem coordinateSamplingPiece_eq_of_other_node {d : ℕ} (i i' : Fin d)
    (hii : i ≠ i') (j : ℕ) {level n : ℕ} (hlevel : level ≤ n)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d))
    (k : Fin (2 ^ level)) (hx : x i' = dyadicNode level k) :
    coordinateSamplingPiece i j (coordinateInterpolant i' n f) x =
      coordinateSamplingPiece i j f x := by
  cases j with
  | zero =>
      change coordinateInterpolant i' n f
        (Function.update x i (dyadicLeftEndpoint 0 (x i))) = _
      exact coordinateInterpolant_eq_on_other_node i i' hii hlevel f x k _ hx
  | succ j =>
      change (coordinateInterpolant i' n f
          (Function.update x i (dyadicLeftEndpoint (j + 1) (x i))) -
        coordinateInterpolant i' n f (Function.update x i (dyadicLeftEndpoint j (x i)))) = _
      rw [coordinateInterpolant_eq_on_other_node i i' hii hlevel f x k _,
        coordinateInterpolant_eq_on_other_node i i' hii hlevel f x k _] <;> try exact hx
      rfl

/-- A tensor-product hierarchical piece in two dimensions. -/
def tensorSamplingPiece2 (j k : ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) : UnitAddTorus (Fin 2) → ℂ :=
  coordinateSamplingPiece 0 j (coordinateSamplingPiece 1 k f)

/-- Rectangular sums of tensor hierarchical differences equal the tensor
left-endpoint interpolant. These partial sums therefore form the rectangular
expansion from Section 2. -/
theorem sum_tensorSamplingPiece2_eq_tensorInterpolant (m n : ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) :
    (∑ j ∈ Finset.range (m + 1),
      ∑ k ∈ Finset.range (n + 1), tensorSamplingPiece2 j k f) =
      tensorLeftEndpointInterpolant ![m, n] f := by
  classical
  calc
    (∑ j ∈ Finset.range (m + 1),
      ∑ k ∈ Finset.range (n + 1), tensorSamplingPiece2 j k f) =
      ∑ j ∈ Finset.range (m + 1), coordinateSamplingPiece 0 j
        (∑ k ∈ Finset.range (n + 1), coordinateSamplingPiece 1 k f) := by
          apply Finset.sum_congr rfl
          intro j hj
          symm
          exact coordinateSamplingPiece_sum 0 j (Finset.range (n + 1))
            (fun k => coordinateSamplingPiece 1 k f)
    _ = ∑ j ∈ Finset.range (m + 1),
        coordinateSamplingPiece 0 j (coordinateInterpolant 1 n f) := by
          simp only [sum_coordinateSamplingPiece_eq_interpolant]
    _ = coordinateInterpolant 0 m (coordinateInterpolant 1 n f) :=
          sum_coordinateSamplingPiece_eq_interpolant 0 m _
    _ = tensorLeftEndpointInterpolant ![m, n] f := by
          funext x
          change f (Function.update (Function.update x 0
            (dyadicLeftEndpoint m (x 0))) 1 (dyadicLeftEndpoint n (x 1))) = _
          apply congrArg f
          funext i
          fin_cases i <;> simp [Function.update]

/-- The sparse-grid interpolant in two dimensions, assembled by total level. -/
def sparseGridInterpolant2 (N : ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) : UnitAddTorus (Fin 2) → ℂ :=
  ∑ j ∈ Finset.range (N + 1),
    coordinateSamplingPiece 0 j (coordinateInterpolant 1 (N - j) f)

/-- The sparse-grid sample set, as the union of all tensor levels of total degree
at most `N`. This is extensionally the same node set as the complementary-level
enumeration because dyadic grids are nested. -/
def sparseGridNodes2 (N : ℕ) : Finset (UnitAddTorus (Fin 2)) :=
  (Finset.range (N + 1)).biUnion fun a =>
    (Finset.range (N - a + 1)).biUnion fun b => tensorDyadicGridNodes ![a, b]

/-- Complementary-level enumeration of the same sparse grid. -/
def sparseGridComplementNodes2 (N : ℕ) : Finset (UnitAddTorus (Fin 2)) :=
  (Finset.range (N + 1)).biUnion fun a => tensorDyadicGridNodes ![a, N - a]

/-- Nested dyadic grids let every node of total level at most `N` be represented
on the complementary level `N-a`. -/
theorem tensorDyadicNode_mem_complementNodes2 (N a b : ℕ)
    (hab : a + b ≤ N) (indices : (i : Fin 2) → Fin (2 ^ ![a, b] i)) :
    tensorDyadicNode ![a, b] indices ∈ sparseGridComplementNodes2 N := by
  classical
  let x := tensorDyadicNode ![a, b] indices
  have hlevel : b ≤ N - a := by omega
  let indices' : (i : Fin 2) → Fin (2 ^ ![a, N - a] i) :=
    fun i => dyadicCellIndex (![a, N - a] i) (x i)
  have hnode : x = tensorDyadicNode ![a, N - a] indices' := by
    funext i
    fin_cases i
    · change dyadicNode a (indices 0) =
        dyadicNode a (dyadicCellIndex a (dyadicNode a (indices 0)))
      exact (dyadicLeftEndpoint_node a (indices 0)).symm
    · change dyadicNode b (indices 1) =
        dyadicNode (N - a) (dyadicCellIndex (N - a) (dyadicNode b (indices 1)))
      exact (dyadicLeftEndpoint_fine_node hlevel (indices 1)).symm
  have ha : a ∈ Finset.range (N + 1) := by simp; omega
  apply Finset.mem_biUnion.mpr
  refine ⟨a, ha, ?_⟩
  rw [tensorDyadicGridNodes]
  exact Finset.mem_image.mpr ⟨indices', Finset.mem_univ _, hnode.symm⟩

/-- Every tensor node whose total level is at most `N` is a sparse-grid node.
The second coordinate is refined to the complementary level. -/
theorem tensorDyadicNode_mem_sparseGridNodes2 (N a b : ℕ)
    (hab : a + b ≤ N) (indices : (i : Fin 2) → Fin (2 ^ ![a, b] i)) :
    tensorDyadicNode ![a, b] indices ∈ sparseGridNodes2 N := by
  classical
  have ha : a ∈ Finset.range (N + 1) := by simp; omega
  have hb : b ∈ Finset.range (N - a + 1) := by simp; omega
  apply Finset.mem_biUnion.mpr
  refine ⟨a, ha, Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩⟩
  rw [tensorDyadicGridNodes]
  exact Finset.mem_image.mpr ⟨indices, Finset.mem_univ _, rfl⟩

/-- A direct sample-budget bound obtained by covering the sparse grid with its
`N+1` complementary rectangular grids. -/
theorem sparseGridNodes2_card_le (N : ℕ) :
    (sparseGridNodes2 N).card ≤ (N + 1) * 2 ^ N := by
  classical
  have hsubset : sparseGridNodes2 N ⊆ sparseGridComplementNodes2 N := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨a, ha, hza⟩
    rcases Finset.mem_biUnion.mp hza with ⟨b, hb, hzb⟩
    rw [tensorDyadicGridNodes] at hzb
    rcases Finset.mem_image.mp hzb with ⟨indices, -, hindices⟩
    have hab : a + b ≤ N := by
      have haN := Finset.mem_range.mp ha
      simp only [Finset.mem_range] at hb
      omega
    rw [← hindices]
    exact tensorDyadicNode_mem_complementNodes2 N a b hab indices
  have hcover :
      ((Finset.range (N + 1)).biUnion fun a => tensorDyadicGridNodes ![a, N - a]).card ≤
        ∑ a ∈ Finset.range (N + 1), (tensorDyadicGridNodes ![a, N - a]).card :=
    Finset.card_biUnion_le
  have hrect : ∀ a ∈ Finset.range (N + 1),
      (tensorDyadicGridNodes ![a, N - a]).card = 2 ^ N := by
    intro a ha
    rw [tensorDyadicGridNodes_card]
    have hexp : a + (N - a) = N := by
      have haN := Finset.mem_range.mp ha
      omega
    rw [Fin.prod_univ_two]
    simp
    rw [← Nat.pow_add, hexp]
  calc
    (sparseGridNodes2 N).card ≤ (sparseGridComplementNodes2 N).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ a ∈ Finset.range (N + 1),
          (tensorDyadicGridNodes ![a, N - a]).card := by
            simpa [sparseGridComplementNodes2] using hcover
    _ = ∑ a ∈ Finset.range (N + 1), 2 ^ N := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hrect a ha
    _ = (N + 1) * 2 ^ N := by
      calc
        (∑ a ∈ Finset.range (N + 1), 2 ^ N) = (N + 1) * 2 ^ N := by simp
        _ = (N + 1) * 2 ^ N := rfl

/-- The two-coordinate left-endpoint sample used by a sparse-grid summand is
always one of the recorded sparse-grid nodes. -/
theorem sparseGridNodes2_endpoint_update (N p q : ℕ) (hpq : p + q ≤ N)
    (x : UnitAddTorus (Fin 2)) :
    Function.update (Function.update x 0 (dyadicLeftEndpoint p (x 0))) 1
      (dyadicLeftEndpoint q (x 1)) ∈ sparseGridNodes2 N := by
  let z := Function.update (Function.update x 0 (dyadicLeftEndpoint p (x 0))) 1
    (dyadicLeftEndpoint q (x 1))
  have hz : z = tensorDyadicNode ![p, q]
      (fun i => dyadicCellIndex (![p, q] i) (x i)) := by
    funext i
    fin_cases i <;> simp [z, tensorDyadicNode, dyadicLeftEndpoint]
  change z ∈ sparseGridNodes2 N
  rw [hz]
  exact tensorDyadicNode_mem_sparseGridNodes2 N p q hpq _

/-- A coordinate interpolant on a sparse rectangle depends only on the samples
from that rectangle. -/
theorem coordinateInterpolant1_eq_of_eq_on_sparseGridNodes2
    (N p q : ℕ) (hpq : p + q ≤ N)
    (f g : UnitAddTorus (Fin 2) → ℂ)
    (heq : ∀ z ∈ sparseGridNodes2 N, f z = g z)
    (x : UnitAddTorus (Fin 2)) :
    coordinateInterpolant 1 q f (Function.update x 0 (dyadicLeftEndpoint p (x 0))) =
      coordinateInterpolant 1 q g (Function.update x 0 (dyadicLeftEndpoint p (x 0))) := by
  have h := heq _ (sparseGridNodes2_endpoint_update N p q hpq x)
  simpa [coordinateInterpolant, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using h

/-- The sparse-grid interpolant depends only on the values of the input on its
sparse-grid node set. -/
theorem sparseGridInterpolant2_eq_of_eq_on_nodes (N : ℕ)
    (f g : UnitAddTorus (Fin 2) → ℂ)
    (heq : ∀ z ∈ sparseGridNodes2 N, f z = g z) :
    sparseGridInterpolant2 N f = sparseGridInterpolant2 N g := by
  classical
  funext x
  unfold sparseGridInterpolant2
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := by
    have := Finset.mem_range.mp hj
    omega
  cases j with
  | zero =>
      change coordinateInterpolant 1 N f
        (Function.update x 0 (dyadicLeftEndpoint 0 (x 0))) = _
      exact coordinateInterpolant1_eq_of_eq_on_sparseGridNodes2 N 0 N (by omega)
        f g heq x
  | succ j =>
      change coordinateInterpolant 1 (N - (j + 1)) f
          (Function.update x 0 (dyadicLeftEndpoint (j + 1) (x 0))) -
          coordinateInterpolant 1 (N - (j + 1)) f
            (Function.update x 0 (dyadicLeftEndpoint j (x 0))) =
        coordinateInterpolant 0 (j + 1) (coordinateInterpolant 1 (N - (j + 1)) g) x -
          coordinateInterpolant 0 j (coordinateInterpolant 1 (N - (j + 1)) g) x
      have hnew := coordinateInterpolant1_eq_of_eq_on_sparseGridNodes2
        N (j + 1) (N - (j + 1)) (by omega) f g heq x
      have hold := coordinateInterpolant1_eq_of_eq_on_sparseGridNodes2
        N j (N - (j + 1)) (by omega) f g heq x
      rw [hnew, hold]
      rfl

/-- The sparse-grid interpolant is linear in the sampled function. -/
theorem sparseGridInterpolant2_add (N : ℕ)
    (f g : UnitAddTorus (Fin 2) → ℂ) :
    sparseGridInterpolant2 N (f + g) =
      sparseGridInterpolant2 N f + sparseGridInterpolant2 N g := by
  classical
  unfold sparseGridInterpolant2
  simp only [coordinateSamplingPiece_add, coordinateInterpolant_add]
  simp_rw [Finset.sum_add_distrib]

theorem sparseGridInterpolant2_smul (N : ℕ) (c : ℂ)
    (f : UnitAddTorus (Fin 2) → ℂ) :
    sparseGridInterpolant2 N (c • f) = c • sparseGridInterpolant2 N f := by
  classical
  unfold sparseGridInterpolant2
  calc
    (∑ j ∈ Finset.range (N + 1),
        coordinateSamplingPiece 0 j (coordinateInterpolant 1 (N - j) (c • f))) =
      ∑ j ∈ Finset.range (N + 1), c •
        coordinateSamplingPiece 0 j (coordinateInterpolant 1 (N - j) f) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [coordinateInterpolant_smul, coordinateSamplingPiece_smul]
    _ = c • ∑ j ∈ Finset.range (N + 1),
        coordinateSamplingPiece 0 j (coordinateInterpolant 1 (N - j) f) := by
          symm
          exact Finset.smul_sum

/-- The two-dimensional sparse-grid interpolant is exact at every node of its
level-`N` sparse grid. -/
theorem sparseGridInterpolant2_apply_node (N a b : ℕ)
    (hab : a + b = N) (f : UnitAddTorus (Fin 2) → ℂ)
    (indices : (i : Fin 2) → Fin (2 ^ ![a, b] i)) :
    sparseGridInterpolant2 N f (tensorDyadicNode ![a, b] indices) =
      f (tensorDyadicNode ![a, b] indices) := by
  let x := tensorDyadicNode ![a, b] indices
  have hx0 : x 0 = dyadicNode a (indices 0) := by simp [x, tensorDyadicNode]
  have hx1 : x 1 = dyadicNode b (indices 1) := by simp [x, tensorDyadicNode]
  let term := fun j =>
    coordinateSamplingPiece 0 j (coordinateInterpolant 1 (N - j) f) x
  have hzero (j : ℕ) (haj : a < j) : term j = 0 := by
    exact coordinateSamplingPiece_eq_zero_of_node_lt 0 haj
      (coordinateInterpolant 1 (N - j) f) x (indices 0) hx0
  have hreplace (j : ℕ) (hja : j ≤ a) :
      term j = coordinateSamplingPiece 0 j f x := by
    apply coordinateSamplingPiece_eq_of_other_node 0 1 (by decide) j
      (by omega : b ≤ N - j) f x (indices 1) hx1
  have hsubset : Finset.range (a + 1) ⊆ Finset.range (N + 1) := by
    exact Finset.range_subset_range.mpr (by omega)
  have hsum :
      (∑ j ∈ Finset.range (a + 1), term j) =
        ∑ j ∈ Finset.range (N + 1), term j := by
    apply Finset.sum_subset hsubset
    intro j hj hnot
    apply hzero j
    have hnot' : ¬ j < a + 1 := by simpa [Finset.mem_range] using hnot
    omega
  have hreplace_sum :
      (∑ j ∈ Finset.range (a + 1), term j) =
        ∑ j ∈ Finset.range (a + 1), coordinateSamplingPiece 0 j f x := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hreplace j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  simp only [sparseGridInterpolant2, Finset.sum_apply]
  change (∑ j ∈ Finset.range (N + 1), term j) = f x
  rw [← hsum, hreplace_sum]
  calc
    (∑ j ∈ Finset.range (a + 1), coordinateSamplingPiece 0 j f x) =
        coordinateInterpolant 0 a f x := by
          simpa using congrFun (sum_coordinateSamplingPiece_eq_interpolant 0 a f) x
    _ = f x := coordinateInterpolant_apply_node 0 (by simp) f x (indices 0) hx0

/-- The one-sum sparse-grid formula is the triangular sum of tensor sampling
pieces from the manuscript. -/
theorem sparseGridInterpolant2_eq_triangular_sum (N : ℕ)
    (f : UnitAddTorus (Fin 2) → ℂ) :
    sparseGridInterpolant2 N f =
      ∑ j ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (N - j + 1), tensorSamplingPiece2 j k f := by
  classical
  unfold sparseGridInterpolant2 tensorSamplingPiece2
  apply Finset.sum_congr rfl
  intro j hj
  have htel := sum_coordinateSamplingPiece_eq_interpolant (1 : Fin 2) (N - j) f
  rw [← htel]
  exact coordinateSamplingPiece_sum (0 : Fin 2) j
    (Finset.range (N - j + 1)) (fun k => coordinateSamplingPiece (1 : Fin 2) k f)

/-- Interpolation recovers the input at every level-`j` grid node. -/
theorem leftEndpointInterpolant_apply_node (j : ℕ)
    (f : UnitAddTorus (Fin 1) → ℂ) (k : Fin (2 ^ j)) :
    leftEndpointInterpolant j f (fun _ => dyadicNode j k) = f (fun _ => dyadicNode j k) := by
  simp [leftEndpointInterpolant, dyadicLeftEndpoint_node]

end

end SparseGridCertificate
