import SparseGridCertificate.CorrectedSampling
import SparseGridCertificate.DigitalNetsFaure
import SparseGridCertificate.PlacedDigitalNets
import SparseGridCertificate.SamplingTensor
import Mathlib.Algebra.Order.Floor.Div

namespace SparseGridCertificate

open Polynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
noncomputable local instance digitalCorrectionFaureFintype (a : ℕ) :
    Fintype (FaureField a) := Fintype.ofFinite (FaureField a)

/-- Choose the smallest Faure polynomial degree whose binary net has enough
bits to resolve all descendants of total level at most `n`. -/
def faurePolynomialDegree (d a n : ℕ) : ℕ :=
  (n + d * (a - 1)) ⌈/⌉ a

/-- Binary overhead of the Faure net over the requested resolution. -/
def faureNetOverhead (d a n : ℕ) : ℕ := a * faurePolynomialDegree d a n - n

theorem faurePolynomialDegree_budget {d a n : ℕ} (ha : 0 < a) :
    n + d * (a - 1) ≤ a * faurePolynomialDegree d a n ∧
      a * faurePolynomialDegree d a n ≤ n + (d + 1) * (a - 1) := by
  let budget := n + d * (a - 1)
  have hlo : budget ≤ a * (budget ⌈/⌉ a) := by
    simpa [nsmul_eq_mul, budget] using le_smul_ceilDiv (a := a) (b := budget) ha
  have hhi : a * (budget ⌈/⌉ a) ≤ budget + (a - 1) := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    calc
      _ = ((budget + a - 1) / a) * a := by rw [Nat.mul_comm]
      _ ≤ budget + a - 1 := Nat.div_mul_le_self _ _
      _ = budget + (a - 1) := by omega
  constructor
  · simpa [faurePolynomialDegree, budget] using hlo
  · calc
      a * faurePolynomialDegree d a n = a * (budget ⌈/⌉ a) := by rfl
      _ ≤ budget + (a - 1) := hhi
      _ = n + (d + 1) * (a - 1) := by dsimp [budget]; ring

theorem faureNetOverhead_bounds {d a n : ℕ} (ha : 0 < a) :
    d * (a - 1) ≤ faureNetOverhead d a n ∧
      faureNetOverhead d a n ≤ (d + 1) * (a - 1) := by
  have h := faurePolynomialDegree_budget (d := d) (a := a) (n := n) ha
  unfold faureNetOverhead
  constructor <;> omega

theorem nat_mul_ceilDiv_le_add_pred {a b : ℕ} (ha : 0 < a) :
    a * (b ⌈/⌉ a) ≤ b + (a - 1) := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  calc
    _ = ((b + a - 1) / a) * a := by rw [Nat.mul_comm]
    _ ≤ b + a - 1 := Nat.div_mul_le_self _ _
    _ = b + (a - 1) := by omega

/-- Coarse left-endpoint rounding leaves every cell at a descendant level
unchanged. -/
theorem dyadicCellNumber_leftEndpoint_coarsen {l j : ℕ} (hlj : l ≤ j)
    (x : UnitAddCircle) :
    dyadicCellNumber l (dyadicLeftEndpoint j x) = dyadicCellNumber l x := by
  rw [dyadicLeftEndpoint, dyadicCellNumber_node_coarsen hlj,
    dyadicCellNumber_coarsen hlj]
  rfl

/-- Round only the distinguished Whitney pivot, at the requested additional
binary resolution. -/
noncomputable def faurePivotRound {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (n : ℕ) (x : UnitAddTorus (Fin d)) : UnitAddTorus (Fin d) :=
  Function.update x block.pivot
    (dyadicLeftEndpoint (block.shape N block.pivot + n) (x block.pivot))

/-- A pivot rounded at `shape pivot + n` preserves every descendant cell whose
total additional level is at most `n`. -/
theorem faurePivotRound_cellNumbers_eq {d N : ℕ} (block : WhitneyBlock d)
    (n : ℕ) (x : UnitAddTorus (Fin d)) (extra : Fin d → ℕ)
    (hextra : (∑ i, extra i) ≤ n) :
    ∀ i, dyadicCellNumber (block.shape N i + extra i)
        (faurePivotRound N block n x i) =
      dyadicCellNumber (block.shape N i + extra i) (x i) := by
  intro i
  by_cases hi : i = block.pivot
  · subst i
    have hsingle : extra block.pivot ≤ ∑ j, extra j :=
      Finset.single_le_sum (f := fun j => extra j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hlevel : block.shape N block.pivot + extra block.pivot ≤
        block.shape N block.pivot + n := Nat.add_le_add_left (hsingle.trans hextra) _
    simpa [faurePivotRound] using
      dyadicCellNumber_leftEndpoint_coarsen hlevel (x block.pivot)
  · simp [faurePivotRound, Function.update_of_ne hi]

/-- The rounded and unrounded point lists have the same multiplicity in every
descendant cell pattern of total additional level at most `n`. -/
theorem faurePivotRound_fiber_card_eq {K : Type*} [Field K] [Fintype K]
    {d : ℕ} (block : WhitneyBlock d) (N a m n : ℕ)
    (node : Fin d → K) (encode : K ≃ (Fin a → Bool))
    (parent : DyadicIndex (block.shape N)) (extra : Fin d → ℕ)
    (hextra : (∑ i, extra i) ≤ n) (target : Fin d → ℕ) :
    Fintype.card {p : Polynomial.degreeLT K m //
      (fun i => dyadicCellNumber (block.shape N i + extra i)
        (faurePivotRound N block n
          (fun i => placedPolynomialDigitalPoint node a m encode p
            (block.shape N) parent i) i)) = target} =
    Fintype.card {p : Polynomial.degreeLT K m //
      (fun i => dyadicCellNumber (block.shape N i + extra i)
        (placedPolynomialDigitalPoint node a m encode p
          (block.shape N) parent i)) = target} := by
  classical
  apply Fintype.card_congr
  apply subtypeIffEquiv
  intro p
  constructor
  · intro hp
    funext i
    exact (faurePivotRound_cellNumbers_eq block n
      (fun i => placedPolynomialDigitalPoint node a m encode p
        (block.shape N) parent i) extra hextra i).symm.trans (congrFun hp i)
  · intro hp
    funext i
    exact (faurePivotRound_cellNumbers_eq block n
      (fun i => placedPolynomialDigitalPoint node a m encode p
        (block.shape N) parent i) extra hextra i).trans (congrFun hp i)

/-- Exact descendant-cell multiplicity for the budgeted Faure degree. The
pivot-rounded point has the same fibers as the original point at all levels
whose total additional resolution is at most the block refinement. -/
theorem faureBudgetedDescendantCell_fiber_card {d a N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (parent : DyadicIndex (block.shape N)) (extra : Fin d → ℕ)
    (hextra : (∑ i, extra i) ≤ block.refinement N)
    (head : (i : Fin d) → Fin (extra i) → Bool) :
    let m := faurePolynomialDegree d a (block.refinement N)
    Nat.card {p : Polynomial.degreeLT (FaureField a) m //
      (fun i => dyadicCellNumber (block.shape N i + extra i)
        (faurePivotRound N block (block.refinement N)
          (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
            (faureFieldEncoding ha) p (block.shape N) parent i) i)) =
        placedBinaryCellNumber extra (block.shape N) parent head} =
      2 ^ (a * m - ∑ i, extra i) := by
  classical
  let m := faurePolynomialDegree d a (block.refinement N)
  have haPos : 0 < a := Nat.pos_of_ne_zero ha
  have hdegree := faurePolynomialDegree_budget (d := d) (a := a)
    (n := block.refinement N) haPos
  let h : Fin d → ℕ := fun i => extra i ⌈/⌉ a
  let split : Fin d → ℕ := fun i => a * h i - extra i
  have hlo : ∀ i, extra i ≤ a * h i := by
    intro i
    simpa [h, nsmul_eq_mul] using
      le_smul_ceilDiv (a := a) (b := extra i) haPos
  have hhi : ∀ i, a * h i ≤ extra i + (a - 1) := by
    intro i
    exact nat_mul_ceilDiv_le_add_pred haPos
  have hsplit : ∀ i, extra i + split i = h i * a := by
    intro i
    simp only [split]
    rw [Nat.add_sub_of_le (hlo i), Nat.mul_comm]
  have hbudget : (∑ i, extra i) + d * (a - 1) ≤ a * m := by
    calc
      _ ≤ block.refinement N + d * (a - 1) := Nat.add_le_add_right hextra _
      _ ≤ a * m := hdegree.1
  have hsum : (∑ i, h i) ≤ m :=
    roundedSymbolLevels_budget haPos extra h hlo hhi hbudget
  have hbound : ∀ i, h i ≤ m := by
    intro i
    calc
      h i ≤ ∑ j, h j := Finset.single_le_sum
        (f := fun j => h j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      _ ≤ m := hsum
  have hbits : ∀ i, extra i ≤ m * a := by
    intro i
    calc
      extra i ≤ a * h i := hlo i
      _ ≤ a * m := Nat.mul_le_mul_left a (hbound i)
      _ = m * a := Nat.mul_comm _ _
  have hunrounded := faurePlacedPolynomialDigitalCell_fiber_card
    (a := a) (m := m) ha hd (block.shape N) parent h extra split hsplit hsum hbound hbits head
  have hiff : ∀ p : Polynomial.degreeLT (FaureField a) m,
      (fun i => dyadicCellNumber (block.shape N i + extra i)
        (faurePivotRound N block (block.refinement N)
          (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
            (faureFieldEncoding ha) p (block.shape N) parent i) i)) =
          placedBinaryCellNumber extra (block.shape N) parent head ↔
      placedPolynomialDigitalCellNumbers (faureNodes ha hd) a m
        (faureFieldEncoding ha) p (block.shape N) parent extra =
          placedBinaryCellNumber extra (block.shape N) parent head := by
    intro p
    constructor
    · intro hp
      funext i
      have hround := faurePivotRound_cellNumbers_eq (N := N) block (block.refinement N)
        (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
          (faureFieldEncoding ha) p (block.shape N) parent i) extra hextra i
      exact hround.symm.trans (congrFun hp i)
    · intro hp
      funext i
      have hround := faurePivotRound_cellNumbers_eq (N := N) block (block.refinement N)
        (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
          (faureFieldEncoding ha) p (block.shape N) parent i) extra hextra i
      exact hround.trans (congrFun hp i)
  change Nat.card {p : Polynomial.degreeLT (FaureField a) m //
    (fun i => dyadicCellNumber (block.shape N i + extra i)
      (faurePivotRound N block (block.refinement N)
        (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
          (faureFieldEncoding ha) p (block.shape N) parent i) i)) =
      placedBinaryCellNumber extra (block.shape N) parent head} = _
  rw [Nat.card_congr (subtypeIffEquiv hiff)]
  exact hunrounded

theorem faurePolynomialPointCount {a m : ℕ} (ha : a ≠ 0) :
    Fintype.card (Polynomial.degreeLT (FaureField a) m) = 2 ^ (a * m) := by
  calc
    Fintype.card (Polynomial.degreeLT (FaureField a) m) =
        Fintype.card (Fin m → FaureField a) :=
      Fintype.card_congr (Polynomial.degreeLTEquiv (FaureField a) m)
    _ = (Fintype.card (FaureField a)) ^ m := by simp
    _ = 2 ^ (a * m) := by rw [faureField_card ha, ← pow_mul]

/-- The chosen Faure net has `2^(n+t)` samples, with `t` bounded only by the
dimension and the fixed field exponent. -/
theorem faureBudgetedPointCount {d a n : ℕ} (ha : 0 < a) :
    Fintype.card (Polynomial.degreeLT (FaureField a)
      (faurePolynomialDegree d a n)) =
      2 ^ (n + faureNetOverhead d a n) := by
  rw [faurePolynomialPointCount (Nat.ne_of_gt ha)]
  congr 1
  unfold faureNetOverhead
  have hbudget := (faurePolynomialDegree_budget (d := d) (a := a) (n := n) ha).1
  omega

/-- Average over a Faure net with dimension-only bit overhead, rounding only
the pivot coordinate to `shape pivot + refinement`. -/
noncomputable def faureAverageTable {d : ℕ} (a : ℕ)
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ) (block : WhitneyBlock d)
    (f : UnitAddTorus (Fin d) → ℂ) : DyadicTable (block.shape N) :=
  let n := block.refinement N
  let m := faurePolynomialDegree d a n
  fun parent =>
    (Fintype.card (Polynomial.degreeLT (FaureField a) m) : ℂ)⁻¹ *
      ∑ p : Polynomial.degreeLT (FaureField a) m,
        f (faurePivotRound N block n
          (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
            (faureFieldEncoding ha) p (block.shape N) parent i))

/-- The finite Faure correction applied to the tensor sparse-grid residual. -/
noncomputable def faureWhitneyCorrection {d : ℕ} (a : ℕ)
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) : UnitAddTorus (Fin d) → ℂ := fun x =>
  ∑ block ∈ whitneyBlocks d N,
    haarBoxOfTable N block
      (faureAverageTable a ha hd N block (samplingBoxFilter N block f)) x

/-- The corrected sparse-grid reconstruction using Faure averages. -/
noncomputable def faureCorrectedSparseInterpolant {d : ℕ} (a : ℕ)
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  tensorSparseInterpolant d N f +
    faureWhitneyCorrection a ha hd N (f - tensorSparseInterpolant d N f)

/-- Correction stencil sites for one block, over all parent rectangles and all
polynomial points in the finite Faure net. -/
noncomputable def faureBlockCorrectionSites {d : ℕ} (a : ℕ)
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ) (block : WhitneyBlock d) :
    Finset (UnitAddTorus (Fin d)) := by
  classical
  let m := faurePolynomialDegree d a (block.refinement N)
  exact (Finset.univ : Finset (DyadicIndex (block.shape N))).biUnion fun parent =>
    (Finset.univ : Finset (Polynomial.degreeLT (FaureField a) m)).biUnion
      fun p => stencilSites N block
        (faurePivotRound N block (block.refinement N)
          (fun i => placedPolynomialDigitalPoint (faureNodes ha hd) a m
            (faureFieldEncoding ha) p (block.shape N) parent i))

/-- The finite sites needed by the Faure correction across all Whitney blocks. -/
noncomputable def faureCorrectionSites {d : ℕ} (a : ℕ)
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ) : Finset (UnitAddTorus (Fin d)) := by
  classical
  exact (whitneyBlocks d N).biUnion (faureBlockCorrectionSites a ha hd N)

/-- The corrected-grid site set, including both the sparse-grid and Faure
correction samples. -/
noncomputable def faureCorrectedGridSites {d : ℕ} (a : ℕ)
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (N : ℕ) : Finset (UnitAddTorus (Fin d)) :=
  tensorSparseGridNodes d N ∪ faureCorrectionSites a ha hd N

/-- Every stencil site in a valid block lies on the manuscript's final
level-`N` dyadic grid, even though its unrounded Faure point can be finer. -/
theorem faureBlockCorrectionSites_isDyadic {d : ℕ} {a N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) (block : WhitneyBlock d)
    (hvalid : block.Valid N) {x : UnitAddTorus (Fin d)}
    (hx : x ∈ faureBlockCorrectionSites a ha hd N block) :
    ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k := by
  classical
  obtain ⟨parent, _, hx⟩ := Finset.mem_biUnion.mp hx
  let m := faurePolynomialDegree d a (block.refinement N)
  obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨mask, _, hmask⟩ := Finset.mem_biUnion.mp hx
  let base : UnitAddTorus (Fin d) := fun i => placedPolynomialDigitalPoint
    (faureNodes ha hd) a m (faureFieldEncoding ha) p (block.shape N) parent i
  let point := faurePivotRound N block (block.refinement N) base
  have heq : block.stencilNode N mask point = some x := Option.mem_toFinset.mp hmask
  have hpointPivot : ∃ k : Fin (2 ^ N), point block.pivot = dyadicNode N k := by
    have hshape : block.shape N block.pivot = block.cutoff N := by
      simp [WhitneyBlock.shape]
    have hbudget : block.shape N block.pivot + block.refinement N ≤ N := by
      rw [hshape]
      exact block.pivot_refined_level_le hvalid
    obtain ⟨k, hk⟩ := dyadicNode_eq_finer hbudget
      (dyadicCellIndex (block.shape N block.pivot + block.refinement N)
        (base block.pivot))
    exact ⟨k, by simpa [point, faurePivotRound, hshape, dyadicLeftEndpoint] using hk⟩
  unfold WhitneyBlock.stencilNode at heq
  split_ifs at heq with he
  · injection heq with hxe
    intro i
    rw [← hxe]
    have hi := he i
    let endpoint := block.stencilEndpoint N mask i
    by_cases hip : i = block.pivot
    · have hpoint : ∃ k : Fin (2 ^ N), point i = dyadicNode N k := by
        simpa [hip] using hpointPivot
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
      have hend : endpoint = .zero ∨ ∃ l, l ≤ N ∧ endpoint = .level l := by
        by_cases hm : mask i = true
        · have hlo : (block.tiles j).rightIndex * (block.tiles j).length ≤
              (block.tiles j).rightEnd := by
            have hp : 0 < (block.tiles j).length := pow_pos (by decide) _
            unfold WhitneyTile.rightEnd
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have he : endpoint = beforeLevel
              ((block.tiles j).rightIndex * (block.tiles j).length) := by
            simp [endpoint, WhitneyBlock.stencilEndpoint,
              WhitneyBlock.lowerEndpoint, hm, hip, j]
          rw [he]
          cases hindex : (block.tiles j).rightIndex * (block.tiles j).length with
          | zero => exact Or.inl rfl
          | succ l => exact Or.inr ⟨l, by omega, rfl⟩
        · exact Or.inr ⟨(block.tiles j).rightEnd, hbudget, by
            simp [endpoint, WhitneyBlock.stencilEndpoint,
              WhitneyBlock.upperEndpoint, hm, hip, j]⟩
      rcases hend with hzero | ⟨l, hl, hlevel⟩
      · rw [hzero] at hi
        exact (hi rfl).elim
      · rw [hlevel]
        exact dyadicNode_eq_finer hl (dyadicCellIndex l (point i))

/-- Every site in the full Faure correction stencil set is on the dyadic
level-`N` grid. -/
theorem faureCorrectionSites_isDyadic {d : ℕ} {a N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) {x : UnitAddTorus (Fin d)}
    (hx : x ∈ faureCorrectionSites a ha hd N) :
    ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k := by
  classical
  obtain ⟨block, hb, hx⟩ := Finset.mem_biUnion.mp hx
  exact faureBlockCorrectionSites_isDyadic ha hd block
    (mem_whitneyBlocks.mp hb) hx

theorem tensorSparseGridNodes_isDyadic {d N : ℕ} {x : UnitAddTorus (Fin d)}
    (hx : x ∈ tensorSparseGridNodes d N) :
    ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k := by
  classical
  obtain ⟨levels, hlevels, hx⟩ := Finset.mem_biUnion.mp hx
  have hsum : (∑ i, levels i) ≤ N := by
    have hm := by simpa [tensorSparseLevels] using hlevels
    exact hm.2
  obtain ⟨indices, _, hnode⟩ := Finset.mem_image.mp hx
  intro i
  have hlevel : levels i ≤ N := by
    calc
      levels i ≤ ∑ j, levels j := Finset.single_le_sum
        (f := fun j => levels j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      _ ≤ N := hsum
  rw [← hnode]
  exact dyadicNode_eq_finer hlevel (indices i)

/-- Every point of the complete corrected Faure grid has level-`N`
coordinates. -/
theorem faureCorrectedGridSites_isDyadic {d : ℕ} {a N : ℕ}
    (ha : a ≠ 0) (hd : d ≤ 2 ^ a) {x : UnitAddTorus (Fin d)}
    (hx : x ∈ faureCorrectedGridSites a ha hd N) :
    ∀ i, ∃ k : Fin (2 ^ N), x i = dyadicNode N k := by
  rcases Finset.mem_union.mp hx with hs | hc
  · exact tensorSparseGridNodes_isDyadic hs
  · exact faureCorrectionSites_isDyadic ha hd hc

end SparseGridCertificate
