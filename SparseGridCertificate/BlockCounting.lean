import SparseGridCertificate.WhitneyBlocks

namespace SparseGridCertificate

/-- An assigned tile is recognized by the pair at its two lower endpoints. -/
theorem WhitneyTile.assigned_iff_lower_endpoints (d : ℕ) (tile : WhitneyTile) :
    tile.Assigned d ↔ tile.leftIndex ≤ tile.rightIndex ∧
      tile = tileOf d (tile.leftIndex * tile.length) (tile.rightIndex * tile.length) := by
  constructor
  · intro h
    obtain ⟨x, y, hxy, ht⟩ := h
    have hab : tile.leftIndex ≤ tile.rightIndex := by
      rw [ht]
      exact Nat.div_le_div_right hxy
    have hG : 0 < tile.length := pow_pos (by decide) _
    have hc : tile.Contains (tile.leftIndex * tile.length) (tile.rightIndex * tile.length) :=
      ⟨Nat.mul_div_cancel _ hG, Nat.mul_div_cancel _ hG⟩
    exact ⟨hab, tile.eq_tileOf_of_contains ⟨x, y, hxy, ht⟩
      (Nat.mul_le_mul_right _ hab) hc⟩
  · rintro ⟨hab, ht⟩
    exact ⟨_, _, Nat.mul_le_mul_right _ hab, ht⟩

private theorem WhitneyTile.index_gap {d : ℕ} {tile : WhitneyTile} (h : tile.Assigned d) :
    tile.rightIndex ≤ tile.leftIndex + (2 * d + 1) := by
  obtain ⟨x, y, _, rfl⟩ := h
  exact whitney_index_gap d x y

/-- All assigned tiles at one scale whose sampling interval lies below the
level budget. Enumeration uses a bounded interval of possible left indices
for each right index and a decidable lower-endpoint test. -/
def tilesAtScale (d N j : ℕ) : Finset WhitneyTile :=
  let W := (2 : ℕ) ^ j
  (Finset.range ((N + 1) / W)).biUnion fun right =>
    ((Finset.Icc (right - (2 * d + 1)) right).filter
      (fun left => (⟨j, left, right⟩ : WhitneyTile) = tileOf d (left * W) (right * W))).image
      (fun left => ⟨j, left, right⟩)

theorem mem_tilesAtScale {d N j : ℕ} {tile : WhitneyTile} :
    tile ∈ tilesAtScale d N j ↔ tile.Assigned d ∧ tile.scale = j ∧ tile.rightEnd ≤ N := by
  let W := (2 : ℕ) ^ j
  have hW : 0 < W := pow_pos (by decide) _
  constructor
  · intro h
    obtain ⟨right, hright, himage⟩ := Finset.mem_biUnion.mp h
    obtain ⟨left, hfiltered, rfl⟩ := Finset.mem_image.mp himage
    obtain ⟨hleft, ht⟩ := Finset.mem_filter.mp hfiltered
    have hmul := (Nat.le_div_iff_mul_le hW).mp
      (Nat.succ_le_of_lt (Finset.mem_range.mp hright))
    refine ⟨⟨left * W, right * W, Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hleft).2, ht⟩, rfl, ?_⟩
    change (right + 1) * W ≤ N + 1 at hmul
    change (right + 1) * W - 1 ≤ N
    omega
  · rintro ⟨hAssigned, hj, hN⟩
    obtain ⟨j', left, right⟩ := tile
    change j' = j at hj
    subst j'
    have hmul : (right + 1) * W ≤ N + 1 := by
      change (right + 1) * W - 1 ≤ N at hN
      omega
    apply Finset.mem_biUnion.mpr
    refine ⟨right, Finset.mem_range.mpr (Nat.lt_of_succ_le
      ((Nat.le_div_iff_mul_le hW).mpr hmul)), ?_⟩
    have hcorner := (WhitneyTile.assigned_iff_lower_endpoints d ⟨j, left, right⟩).mp hAssigned
    have hgap := WhitneyTile.index_gap hAssigned
    change right ≤ left + (2 * d + 1) at hgap
    exact Finset.mem_image.mpr ⟨left, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hcorner.1⟩, hcorner.2⟩, rfl⟩

/-- The factor from one nonpivot coordinate in the block count. -/
theorem tilesAtScale_card_le (d N j : ℕ) :
    (tilesAtScale d N j).card ≤ ((N + 1) / 2 ^ j) * (2 * d + 2) := by
  let W := (2 : ℕ) ^ j
  let s := Finset.range ((N + 1) / W)
  let candidates (right : ℕ) :=
    ((Finset.Icc (right - (2 * d + 1)) right).filter
      (fun left => (⟨j, left, right⟩ : WhitneyTile) = tileOf d (left * W) (right * W))).image
      (fun left => (⟨j, left, right⟩ : WhitneyTile))
  change (s.biUnion candidates).card ≤ ((N + 1) / W) * (2 * d + 2)
  calc
    _ ≤ ∑ right ∈ s, (candidates right).card := Finset.card_biUnion_le
    _ ≤ ∑ _right ∈ s, (2 * d + 2) := by
      apply Finset.sum_le_sum
      intro right _
      apply (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans
      rw [Nat.card_Icc]
      omega
    _ = _ := by simp [s]

/-- A tuple of assigned tiles that fits the nonpivot part of the level budget. -/
def tileFamiliesAtScales {d : ℕ} (N : ℕ) (pivot : Fin d) (scales : OtherCoordinate pivot → ℕ) :
    Finset (OtherCoordinate pivot → WhitneyTile) :=
  (Fintype.piFinset (fun i => tilesAtScale d N (scales i))).filter
    (fun tiles => (∑ i, (tiles i).rightEnd) ≤ N)

/-- The finite set of blocks of one pivot and one nonpivot scale tuple. -/
def blocksAtScales {d : ℕ} (N : ℕ) (pivot : Fin d) (scales : OtherCoordinate pivot → ℕ) :
    Finset (WhitneyBlock d) :=
  (tileFamiliesAtScales N pivot scales).biUnion fun tiles =>
    (pivotCutoffs d (N - ∑ i, (tiles i).rightEnd) (minimumPivotScale pivot tiles)).image
      (WhitneyBlock.mk pivot tiles)

theorem mem_blocksAtScales {d N : ℕ} {pivot : Fin d} {scales : OtherCoordinate pivot → ℕ}
    {tiles : OtherCoordinate pivot → WhitneyTile} {start : ℕ} :
    (⟨pivot, tiles, start⟩ : WhitneyBlock d) ∈ blocksAtScales N pivot scales ↔
      (⟨pivot, tiles, start⟩ : WhitneyBlock d).Valid N ∧ ∀ i, (tiles i).scale = scales i := by
  constructor
  · intro hm
    obtain ⟨ts, hts, himg⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp himg
    cases heq
    have ⟨hmem, hsum⟩ := Finset.mem_filter.mp hts
    have ht (i : OtherCoordinate pivot) := mem_tilesAtScale.mp (Fintype.mem_piFinset.mp hmem i)
    exact ⟨⟨fun i => (ht i).1, hsum, hs⟩, fun i => (ht i).2.1⟩
  · rintro ⟨⟨hassigned, hsum, hstart⟩, hscales⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨tiles, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hsum⟩,
      Finset.mem_image.mpr ⟨start, hstart, rfl⟩⟩
    have hright : (tiles i).rightEnd ≤ N := by
      exact (Finset.single_le_sum (f := fun i => (tiles i).rightEnd)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum
    exact mem_tilesAtScale.mpr ⟨hassigned i, hscales i, hright⟩

private theorem card_blocksFromFamilies_le {d : ℕ} (N : ℕ) (pivot : Fin d)
    (families : Finset (OtherCoordinate pivot → WhitneyTile)) :
    (families.biUnion fun tiles =>
      (pivotCutoffs d (N - ∑ i, (tiles i).rightEnd) (minimumPivotScale pivot tiles)).image
        (WhitneyBlock.mk pivot tiles)).card ≤ families.card * (d + 2) := by
  calc
    _ ≤ ∑ tiles ∈ families,
      ((pivotCutoffs d (N - ∑ i, (tiles i).rightEnd) (minimumPivotScale pivot tiles)).image
        (WhitneyBlock.mk pivot tiles)).card := Finset.card_biUnion_le
    _ ≤ ∑ _tiles ∈ families, (d + 2) := by
      exact Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans (pivotCutoffs_card_le _ _ _))
    _ = _ := by simp

/-- Lemma 23(c)'s block count in product form. For a fixed pivot and scale
tuple, the factor for coordinate `i` is bounded by the number of partners
times the number of intervals of length `2 ^ scales i` in the level range. -/
theorem blocksAtScales_card_le {d : ℕ} (N : ℕ) (pivot : Fin d)
    (scales : OtherCoordinate pivot → ℕ) :
    (blocksAtScales N pivot scales).card ≤
      (∏ i, ((N + 1) / 2 ^ scales i) * (2 * d + 2)) * (d + 2) := by
  apply (card_blocksFromFamilies_le N pivot _).trans
  apply Nat.mul_le_mul_right
  calc
    _ ≤ (Fintype.piFinset (fun i => tilesAtScale d N (scales i))).card :=
      Finset.card_filter_le _ _
    _ = ∏ i, (tilesAtScale d N (scales i)).card := Fintype.card_piFinset _
    _ ≤ _ := Finset.prod_le_prod' (fun i _ => tilesAtScale_card_le d N (scales i))

/-- The nonpivot scales of a valid block are bounded by the level budget. -/
theorem WhitneyBlock.scale_le_level {d N : ℕ} {block : WhitneyBlock d} (h : block.Valid N)
    (i : OtherCoordinate block.pivot) : (block.tiles i).scale ≤ N := by
  let tile := block.tiles i
  have hright : tile.rightEnd ≤ N :=
    (Finset.single_le_sum (f := fun j => (block.tiles j).rightEnd)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans h.2.1
  have hwidth : tile.length ≤ N + 1 := by
    have hmul : tile.length ≤ (tile.rightIndex + 1) * tile.length := by
      simpa only [one_mul] using Nat.mul_le_mul_right tile.length
        (show 1 ≤ tile.rightIndex + 1 by omega)
    unfold WhitneyTile.rightEnd at hright
    omega
  have hexp : ∀ j : ℕ, j + 1 ≤ 2 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      omega
  exact Nat.le_of_succ_le_succ ((hexp tile.scale).trans hwidth)

/-- The explicitly enumerated finite Whitney blocks. -/
def whitneyBlocks (d N : ℕ) : Finset (WhitneyBlock d) :=
  Finset.univ.biUnion fun pivot : Fin d =>
    (Fintype.piFinset (fun _ : OtherCoordinate pivot => Finset.range (N + 1))).biUnion
      (blocksAtScales N pivot)

theorem mem_whitneyBlocks {d N : ℕ} {block : WhitneyBlock d} :
    block ∈ whitneyBlocks d N ↔ block.Valid N := by
  constructor
  · intro hm
    obtain ⟨pivot, _, hm⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨scales, _, hm⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨tiles, _, hm⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨start, _, rfl⟩ := Finset.mem_image.mp hm
    exact (mem_blocksAtScales.mp (show WhitneyBlock.mk pivot tiles start ∈
      blocksAtScales N pivot scales from Finset.mem_biUnion.mpr ⟨tiles, by assumption,
        Finset.mem_image.mpr ⟨start, by assumption, rfl⟩⟩)).1
  · intro hv
    obtain ⟨pivot, tiles, start⟩ := block
    apply Finset.mem_biUnion.mpr
    refine ⟨pivot, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨fun i => (tiles i).scale, Fintype.mem_piFinset.mpr (fun i =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (WhitneyBlock.scale_le_level hv i))), ?_⟩⟩
    exact mem_blocksAtScales.mpr ⟨hv, fun _ => rfl⟩

/-- A side of a Whitney block, selecting its Haar or sampling interval. -/
inductive WhitneySide
  | haar
  | sampling

def WhitneySide.tileIndex : WhitneySide → WhitneyTile → ℕ
  | .haar, tile => tile.leftIndex
  | .sampling, tile => tile.rightIndex

def tilesAtCoordinate (d N j index : ℕ) (side : WhitneySide) : Finset WhitneyTile :=
  (tilesAtScale d N j).filter (fun tile => side.tileIndex tile = index)

/-- At a prescribed coordinate level, the fixed index on either side and the
index gap determine the tile. -/
theorem tilesAtCoordinate_card_le (d N j index : ℕ) (side : WhitneySide) :
    (tilesAtCoordinate d N j index side).card ≤ 2 * d + 2 := by
  let s := tilesAtCoordinate d N j index side
  let gap (tile : WhitneyTile) := tile.rightIndex - tile.leftIndex
  have hcard : (Finset.range (2 * d + 2)).card = 2 * d + 2 := Finset.card_range _
  rw [← hcard]
  apply Finset.card_le_card_of_injOn gap
  · intro tile hm
    have ha := (mem_tilesAtScale.mp (Finset.mem_filter.mp hm).1).1
    have hg := WhitneyTile.index_gap ha
    exact Finset.mem_range.mpr (by unfold gap; omega)
  · intro a ha b hb heq
    have hfa := Finset.mem_filter.mp ha
    have hfb := Finset.mem_filter.mp hb
    have hta := mem_tilesAtScale.mp hfa.1
    have htb := mem_tilesAtScale.mp hfb.1
    have hao := ((WhitneyTile.assigned_iff_lower_endpoints d a).mp hta.1).1
    have hbo := ((WhitneyTile.assigned_iff_lower_endpoints d b).mp htb.1).1
    have hab : a.scale = b.scale := hta.2.1.trans htb.2.1.symm
    change a.rightIndex - a.leftIndex = b.rightIndex - b.leftIndex at heq
    have hind : side.tileIndex a = side.tileIndex b := hfa.2.trans hfb.2.symm
    obtain ⟨ja, la, ra⟩ := a
    obtain ⟨jb, lb, rb⟩ := b
    change ja = jb at hab
    change la ≤ ra at hao
    change lb ≤ rb at hbo
    change ra - la = rb - lb at heq
    cases side
    · change la = lb at hind
      simp only [WhitneyTile.mk.injEq]
      exact ⟨hab, hind, by omega⟩
    · change ra = rb at hind
      simp only [WhitneyTile.mk.injEq]
      exact ⟨hab, by omega, hind⟩

private theorem card_otherCoordinate {d : ℕ} (pivot : Fin d) :
    Fintype.card (OtherCoordinate pivot) = d - 1 := by
  unfold OtherCoordinate
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
  have hs : ({x : Fin d | x = pivot} : Finset (Fin d)) = {pivot} := by
    ext x
    simp
  rw [hs, Finset.card_singleton]

/-- Restrict blocks to prescribed nonpivot intervals on one side. This contains
every block whose corresponding left or right box contains the given level. -/
def blocksMatchingLevel {d : ℕ} (N : ℕ) (pivot : Fin d)
    (scales : OtherCoordinate pivot → ℕ) (level : Fin d → ℕ) (side : WhitneySide) :
    Finset (WhitneyBlock d) :=
  let families := (tileFamiliesAtScales N pivot scales).filter
    (fun tiles => ∀ i : OtherCoordinate pivot, side.tileIndex (tiles i) = level i / 2 ^ scales i)
  families.biUnion fun tiles =>
    (pivotCutoffs d (N - ∑ i, (tiles i).rightEnd) (minimumPivotScale pivot tiles)).image
      (WhitneyBlock.mk pivot tiles)

/-- The overlap part of Lemma 23(c). Conditioning on the full box membership
can only reduce this number, since the nonpivot memberships already fix the
indices on that side. -/
theorem blocksMatchingLevel_card_le {d : ℕ} (N : ℕ) (pivot : Fin d)
    (scales : OtherCoordinate pivot → ℕ) (level : Fin d → ℕ) (side : WhitneySide) :
    (blocksMatchingLevel N pivot scales level side).card ≤ (2 * d + 2) ^ (d - 1) * (d + 2) := by
  apply (card_blocksFromFamilies_le N pivot _).trans
  apply Nat.mul_le_mul_right
  have hs : (tileFamiliesAtScales N pivot scales).filter
        (fun tiles => ∀ i : OtherCoordinate pivot, side.tileIndex (tiles i) = level i / 2 ^ scales i) ⊆
      Fintype.piFinset
        (fun i : OtherCoordinate pivot => tilesAtCoordinate d N (scales i)
          (level i / 2 ^ scales i) side) := by
    intro tiles hm
    obtain ⟨ht, hi⟩ := Finset.mem_filter.mp hm
    have hpi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨hpi i, hi i⟩
  calc
    _ ≤ _ := Finset.card_le_card hs
    _ = ∏ i : OtherCoordinate pivot,
        (tilesAtCoordinate d N (scales i) (level i / 2 ^ scales i) side).card :=
      Fintype.card_piFinset _
    _ ≤ ∏ _i : OtherCoordinate pivot, (2 * d + 2) :=
      Finset.prod_le_prod' (fun i _ => tilesAtCoordinate_card_le d N _ _ side)
    _ = _ := by simp [card_otherCoordinate pivot]

end SparseGridCertificate
