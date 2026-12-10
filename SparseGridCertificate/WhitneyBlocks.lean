import SparseGridCertificate.BlockGeometry
import SparseGridCertificate.PivotCutoffs

namespace SparseGridCertificate

abbrev OtherCoordinate {d : ℕ} (pivot : Fin d) := {i : Fin d // i ≠ pivot}

/-- A tile arising from an ordered pair of levels. -/
def WhitneyTile.Assigned (d : ℕ) (tile : WhitneyTile) : Prop :=
  ∃ x y : ℕ, x ≤ y ∧ tile = tileOf d x y

def WhitneyTile.length (tile : WhitneyTile) : ℕ := 2 ^ tile.scale

def WhitneyTile.leftEnd (tile : WhitneyTile) : ℕ :=
  (tile.leftIndex + 1) * tile.length - 1

def WhitneyTile.rightEnd (tile : WhitneyTile) : ℕ :=
  (tile.rightIndex + 1) * tile.length - 1

private theorem dyadic_index_bounds {x a G : ℕ} (hG : 0 < G) (h : x / G = a) :
    a * G ≤ x ∧ x ≤ (a + 1) * G - 1 := by
  have hd := Nat.div_add_mod x G
  rw [Nat.mul_comm G, h] at hd
  have hm := Nat.mod_lt x hG
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem WhitneyTile.contains_endpoints {tile : WhitneyTile} {u v : ℕ}
    (h : tile.Contains u v) :
    u ≤ tile.leftEnd ∧ tile.rightIndex * tile.length ≤ v ∧ v ≤ tile.rightEnd := by
  have hG : 0 < tile.length := pow_pos (by decide) _
  exact ⟨(dyadic_index_bounds hG h.1).2, dyadic_index_bounds hG h.2⟩

theorem WhitneyTile.leftEnd_le_rightStart {d : ℕ} {tile : WhitneyTile}
    (h : tile.Assigned d) : tile.leftEnd ≤ tile.rightIndex * tile.length := by
  obtain ⟨x, y, hxy, rfl⟩ := h
  exact (whitney_tile_bounds d x y hxy).2.2

theorem WhitneyTile.eq_tileOf_of_contains {d u v : ℕ} {tile : WhitneyTile}
    (h : tile.Assigned d) (huv : u ≤ v) (hc : tile.Contains u v) : tile = tileOf d u v := by
  rcases whitney_tile_partition d u v huv with ⟨chosen, _, huniq⟩
  have ht := huniq tile ⟨h, hc⟩
  have hs := huniq (tileOf d u v) ⟨⟨u, v, huv, rfl⟩, rfl, rfl⟩
  exact ht.trans hs.symm

/-- This coordinate is the first coordinate that maximizes the Whitney scale. -/
def IsWhitneyPivot {d : ℕ} (u v : Fin d → ℕ) (pivot : Fin d) : Prop :=
  ∀ i : Fin d, whitneyScale d (u i) (v i) + (if i < pivot then 1 else 0) ≤
    whitneyScale d (u pivot) (v pivot)

theorem whitneyPivot_unique {d : ℕ} {u v : Fin d → ℕ} {a b : Fin d}
    (ha : IsWhitneyPivot u v a) (hb : IsWhitneyPivot u v b) : a = b := by
  rcases lt_trichotomy a b with hab | h | hba
  · have h₁ := ha b
    have h₂ := hb a
    simp [hab, not_lt_of_ge hab.le] at h₁ h₂
    omega
  · exact h
  · have h₁ := ha b
    have h₂ := hb a
    simp [hba, not_lt_of_ge hba.le] at h₁ h₂
    omega

/-- The nonpivot scales, advanced by one before the pivot to enforce the
tie-breaking convention. -/
def minimumPivotScale {d : ℕ} (pivot : Fin d) (tiles : OtherCoordinate pivot → WhitneyTile) : ℕ :=
  Finset.univ.sup (fun i : OtherCoordinate pivot =>
    (tiles i).scale + (if i.val < pivot then 1 else 0))

theorem minimumPivotScale_le_iff {d : ℕ} {pivot : Fin d}
    {tiles : OtherCoordinate pivot → WhitneyTile} {u v : Fin d → ℕ}
    (h : ∀ i, tiles i = tileOf d (u i) (v i)) :
    minimumPivotScale pivot tiles ≤ whitneyScale d (u pivot) (v pivot) ↔
      IsWhitneyPivot u v pivot := by
  rw [minimumPivotScale, Finset.sup_le_iff]
  constructor
  · intro hm i
    by_cases hi : i = pivot
    · simp [hi]
    · simpa only [h, tileOf] using hm ⟨i, hi⟩ (Finset.mem_univ _)
  · intro hp i _
    simpa only [h, tileOf] using hp i.val

structure WhitneyBlock (d : ℕ) where
  pivot : Fin d
  tiles : OtherCoordinate pivot → WhitneyTile
  start : ℕ
  deriving DecidableEq

def WhitneyBlock.endSum {d : ℕ} (block : WhitneyBlock d) : ℕ :=
  ∑ i, (block.tiles i).rightEnd

def WhitneyBlock.cutoff {d : ℕ} (N : ℕ) (block : WhitneyBlock d) : ℕ :=
  N - block.endSum

def WhitneyBlock.minimumScale {d : ℕ} (block : WhitneyBlock d) : ℕ :=
  minimumPivotScale block.pivot block.tiles

/-- The block families in the manuscript retain only nonnegative signed
cutoffs and enumerate the distinct starts associated to each such family. -/
def WhitneyBlock.Valid {d : ℕ} (N : ℕ) (block : WhitneyBlock d) : Prop :=
  (∀ i, (block.tiles i).Assigned d) ∧ block.endSum ≤ N ∧
    block.start ∈ pivotCutoffs d (block.cutoff N) block.minimumScale

def WhitneyBlock.Contains {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (u v : Fin d → ℕ) : Prop :=
  (∀ i : OtherCoordinate block.pivot, (block.tiles i).Contains (u i) (v i)) ∧
  u block.pivot ≤ block.cutoff N ∧
  pivotCutoff d (block.cutoff N) block.minimumScale (u block.pivot) = block.start ∧
  block.start ≤ v block.pivot

/-- The signed condition `u_k ≤ b` expressed without natural subtraction. -/
def IsFarPair {d : ℕ} (N : ℕ) (u v : Fin d → ℕ) : Prop :=
  ∃ pivot : Fin d, IsWhitneyPivot u v pivot ∧
    u pivot + (∑ i : OtherCoordinate pivot, (tileOf d (u i) (v i)).rightEnd) ≤ N

private theorem sum_other_add {d : ℕ} (pivot : Fin d) (f : Fin d → ℕ) :
    (∑ i : OtherCoordinate pivot, f i) + f pivot = ∑ i, f i := by
  classical
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ pivot)]
  congr 1
  symm
  apply Finset.sum_subtype
  intro i
  simp

/-- Every block contains only far pairs, provided the levels are ordered as in
the ambient set of pairs `Π_N`. -/
theorem WhitneyBlock.far_of_contains {d N : ℕ} {block : WhitneyBlock d} {u v : Fin d → ℕ}
    (huv : ∀ i, u i ≤ v i) (hv : block.Valid N) (hc : block.Contains N u v) :
    IsFarPair N u v := by
  have htiles (i : OtherCoordinate block.pivot) :
      block.tiles i = tileOf d (u i) (v i) :=
    WhitneyTile.eq_tileOf_of_contains (hv.1 i) (huv i) (hc.1 i)
  have hc' := (pivotCutoff_le_iff _ _ _ _ _).mp (hc.2.2.1.le.trans hc.2.2.2)
  have hcut : u block.pivot + block.endSum ≤ N := by
    have h1 := hv.2.1
    have h2 := hc.2.1
    unfold WhitneyBlock.cutoff at h2
    omega
  refine ⟨block.pivot, (minimumPivotScale_le_iff htiles).mp hc'.2, ?_⟩
  simpa only [WhitneyBlock.endSum, htiles] using hcut

/-- The far-pair portion of Lemma 23(a), stated for the precise indexed block
families. The sampling levels lie beyond the hyperbolic cross. -/
theorem farPair_block_partition {d N : ℕ} {u v : Fin d → ℕ}
    (huv : ∀ i, u i ≤ v i) (hN : N < ∑ i, v i) :
    IsFarPair N u v ↔ ∃! block : WhitneyBlock d, block.Valid N ∧ block.Contains N u v := by
  constructor
  · rintro ⟨pivot, hpivot, hfar⟩
    let tiles (i : OtherCoordinate pivot) := tileOf d (u i) (v i)
    let e := ∑ i : OtherCoordinate pivot, (tiles i).rightEnd
    let b := N - e
    let j := minimumPivotScale pivot tiles
    change u pivot + e ≤ N at hfar
    have he : e ≤ N := by omega
    have hu : u pivot ≤ b := by dsimp [b]; omega
    have hends : (∑ i : OtherCoordinate pivot, v i) ≤ e :=
      Finset.sum_le_sum (fun i _ =>
        ((tiles i).contains_endpoints ⟨rfl, rfl⟩).2.2)
    have ht := sum_other_add pivot v
    have hbv : b < v pivot := by dsimp [b]; omega
    have hj : j ≤ whitneyScale d (u pivot) (v pivot) :=
      (minimumPivotScale_le_iff (fun _ => rfl)).mpr hpivot
    obtain ⟨start, hs, huniq⟩ :=
      (pivotBlock_partition d b j (u pivot) (v pivot) hu).mp ⟨hbv, hj⟩
    let block : WhitneyBlock d := ⟨pivot, tiles, start⟩
    refine ⟨block, ⟨⟨fun i => ⟨u i, v i, huv i, rfl⟩, he, hs.1⟩,
      ⟨fun _ => ⟨rfl, rfl⟩, hu, hs.2.1, hs.2.2⟩⟩, ?_⟩
    rintro ⟨otherPivot, otherTiles, otherStart⟩ ⟨hvalid, hcont⟩
    have hotherPivot : IsWhitneyPivot u v otherPivot := by
      have htiles (i : OtherCoordinate otherPivot) : otherTiles i = tileOf d (u i) (v i) :=
        WhitneyTile.eq_tileOf_of_contains (hvalid.1 i) (huv i) (hcont.1 i)
      exact (minimumPivotScale_le_iff htiles).mp
        ((pivotCutoff_le_iff _ _ _ _ _).mp (hcont.2.2.1.le.trans hcont.2.2.2)).2
    have hpe := whitneyPivot_unique hotherPivot hpivot
    subst otherPivot
    have hte : otherTiles = tiles := by
      funext i
      exact WhitneyTile.eq_tileOf_of_contains (hvalid.1 i) (huv i) (hcont.1 i)
    subst otherTiles
    have hse : otherStart = start := huniq otherStart ⟨hvalid.2.2, hcont.2.2.1, hcont.2.2.2⟩
    subst otherStart
    rfl
  · rintro ⟨block, ⟨hvalid, hcont⟩, _⟩
    exact block.far_of_contains huv hvalid hcont

/-- The pivot exists in positive dimension, including when all scales tie. -/
theorem exists_whitneyPivot {d : ℕ} (hd : 0 < d) (u v : Fin d → ℕ) :
    ∃ pivot : Fin d, IsWhitneyPivot u v pivot := by
  let scale (i : Fin d) := whitneyScale d (u i) (v i)
  let top := Finset.univ.sup scale
  let maximal := Finset.univ.filter (fun i => scale i = top)
  have hn : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, hi, htop⟩ := Finset.exists_mem_eq_sup _ hn scale
  have hm : maximal.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, htop.symm⟩⟩
  let pivot := maximal.min' hm
  have hpm : pivot ∈ maximal := Finset.min'_mem maximal hm
  have hp : scale pivot = top := (Finset.mem_filter.mp hpm).2
  refine ⟨pivot, fun i => ?_⟩
  have hle : scale i ≤ scale pivot := by
    rw [hp]
    exact Finset.le_sup (Finset.mem_univ i)
  change scale i + (if i < pivot then 1 else 0) ≤ scale pivot
  by_cases hi' : i < pivot
  · have hlt : scale i < scale pivot := lt_of_le_of_ne hle (by
      intro heq
      have him : i ∈ maximal := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hp⟩
      exact hi'.not_ge (Finset.min'_le _ _ him))
    simpa [hi'] using hlt
  · simpa [hi'] using hle

/-- The common averaging shape of a block. -/
def WhitneyBlock.shape {d : ℕ} (N : ℕ) (block : WhitneyBlock d) (i : Fin d) : ℕ :=
  if hi : i = block.pivot then block.cutoff N else (block.tiles ⟨i, hi⟩).leftEnd

/-- The nonpivot portion of the common averaging shape. -/
def WhitneyBlock.leftEndSum {d : ℕ} (block : WhitneyBlock d) : ℕ :=
  ∑ i, (block.tiles i).leftEnd

theorem WhitneyBlock.shape_total {d : ℕ} (N : ℕ) (block : WhitneyBlock d) :
    (∑ i, block.shape N i) = block.leftEndSum + block.cutoff N := by
  rw [← sum_other_add block.pivot (block.shape N)]
  have hs : (∑ i : OtherCoordinate block.pivot, block.shape N i) = block.leftEndSum := by
    exact Finset.sum_congr rfl fun i _ => by simp [WhitneyBlock.shape, i.property]
  rw [hs]
  simp [WhitneyBlock.shape]

theorem WhitneyBlock.leftEndSum_le_endSum {d N : ℕ} {block : WhitneyBlock d}
    (h : block.Valid N) : block.leftEndSum ≤ block.endSum := by
  apply Finset.sum_le_sum
  intro i _
  have hleft := WhitneyTile.leftEnd_le_rightStart (h.1 i)
  have hright : (block.tiles i).rightIndex * (block.tiles i).length ≤ (block.tiles i).rightEnd :=
    (dyadic_index_bounds (pow_pos (by decide) _)
      (Nat.mul_div_cancel _ (pow_pos (by decide) _))).2
  exact hleft.trans hright

theorem WhitneyBlock.shape_total_le {d N : ℕ} {block : WhitneyBlock d}
    (h : block.Valid N) : (∑ i, block.shape N i) ≤ N := by
  rw [block.shape_total]
  have hsum := block.leftEndSum_le_endSum h
  have he := h.2.1
  unfold WhitneyBlock.cutoff
  omega

/-- The shape assertions of Lemma 23(a), for the same blocks as the far-pair
partition. The upper endpoint for the pivot is strictly below the sampling level. -/
theorem WhitneyBlock.shape_bounds {d N : ℕ} {block : WhitneyBlock d} {u v : Fin d → ℕ}
    (hv : block.Valid N) (hc : block.Contains N u v) :
    (∀ i, u i ≤ block.shape N i ∧ block.shape N i ≤ v i) ∧ (∑ i, block.shape N i) ≤ N := by
  constructor
  · intro i
    by_cases hi : i = block.pivot
    · subst i
      have hb := ((pivotCutoff_le_iff _ _ _ _ _).mp
        (hc.2.2.1.le.trans hc.2.2.2)).1
      simpa [WhitneyBlock.shape] using And.intro hc.2.1 hb.le
    · have hends := (block.tiles ⟨i, hi⟩).contains_endpoints (hc.1 ⟨i, hi⟩)
      have hleft := WhitneyTile.leftEnd_le_rightStart (hv.1 ⟨i, hi⟩)
      simpa [WhitneyBlock.shape, hi] using And.intro hends.1 (hleft.trans hends.2.1)
  · exact block.shape_total_le hv

/-- Every far pair has its Haar levels on the hyperbolic cross
as in Lemmas 10 and 21. -/
theorem IsFarPair.haar_sum_le {d N : ℕ} {u v : Fin d → ℕ}
    (huv : ∀ i, u i ≤ v i) (hfar : IsFarPair N u v) : (∑ i, u i) ≤ N := by
  obtain ⟨pivot, _, hcut⟩ := hfar
  rw [← sum_other_add pivot u]
  have hsum : (∑ i : OtherCoordinate pivot, u i) ≤
      ∑ i : OtherCoordinate pivot, (tileOf d (u i) (v i)).rightEnd := by
    apply Finset.sum_le_sum
    intro i _
    have hl := (WhitneyTile.contains_endpoints
      (tile := tileOf d (u i) (v i)) (u := u i) (v := v i) ⟨rfl, rfl⟩).2.2
    exact (huv i).trans hl
  exact (Nat.add_le_add_right hsum _).trans (by simpa only [add_comm] using hcut)

/-- For ordered pairs the complement of the far pairs obeys the signed
near-pair gap estimate of Lemma 21. -/
theorem nearPair_gap_of_not_far {d N : ℕ} (hd : 0 < d) {u v : Fin d → ℕ}
    (huv : ∀ i, u i ≤ v i) (hnear : ¬ IsFarPair N u v) :
    (∑ i, (v i - u i)) < 2 * d * (d + 1) * ((∑ i, v i) - N) := by
  obtain ⟨pivot, hpivot⟩ := exists_whitneyPivot hd u v
  have hp (i : Fin d) : tileLength d (u i) (v i) ≤ tileLength d (u pivot) (v pivot) := by
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_right _ _).trans (hpivot i))
  have hs : (∑ i ∈ Finset.univ.erase pivot, samplingLevelEnd d (u i) (v i)) =
      ∑ i : OtherCoordinate pivot, (tileOf d (u i) (v i)).rightEnd := by
    exact Finset.sum_subtype (Finset.univ.erase pivot) (fun _ => by simp)
      (fun i => samplingLevelEnd d (u i) (v i))
  apply nearPair_gap u v pivot huv hp
  rw [hs]
  exact Nat.lt_of_not_ge (fun h => hnear ⟨pivot, hpivot, h⟩)

end SparseGridCertificate
