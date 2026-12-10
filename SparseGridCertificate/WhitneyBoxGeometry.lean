import SparseGridCertificate.HaarTableBox
import SparseGridCertificate.BlockOverlap
import SparseGridCertificate.SamplingBlockFilter

namespace SparseGridCertificate

/-- The box of Haar levels used by the exact and sampled block corrections. -/
def WhitneyBlock.HaarBoxInterval {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (u : Fin d → ℕ) : Prop :=
  ∀ i, block.haarLower N i ≤ u i ∧ u i ≤ block.haarUpper N i

theorem WhitneyBlock.mem_haarLevelBox_iff {N : ℕ} {block : WhitneyBlock 2} (u : Fin 2 → ℕ) :
    (u 1, u 0) ∈ block.haarLevelBox N ↔ block.HaarBoxInterval N u := by
  simp [WhitneyBlock.haarLevelBox, WhitneyBlock.HaarBoxInterval, Fin.forall_fin_two, and_comm]

private theorem index_eq_div_iff {G m a : ℕ} (hG : 0 < G) :
    a = m / G ↔ a * G ≤ m ∧ m ≤ (a + 1) * G - 1 := by
  have hp : 0 < (a + 1) * G := Nat.mul_pos (Nat.succ_pos a) hG
  constructor
  · intro h
    subst a
    refine ⟨Nat.div_mul_le_self _ _, ?_⟩
    have hb : m < (m / G + 1) * G := (Nat.div_lt_iff_lt_mul hG).mp (Nat.lt_succ_self _)
    omega
  · intro h
    apply le_antisymm
    · exact (Nat.le_div_iff_mul_le hG).mpr h.1
    · have hc : m < (a + 1) * G := by omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hG).mpr hc)

/-- Membership among the paired levels of a Whitney block factors into
its actual Haar and sampling intervals. -/
theorem WhitneyBlock.contains_iff_boxIntervals {d N : ℕ} {block : WhitneyBlock d}
    (hb : block.Valid N) (u v : Fin d → ℕ) :
    block.Contains N u v ↔ block.HaarBoxInterval N u ∧ block.SamplingBoxInterval N v := by
  constructor
  · intro h
    refine ⟨?_, h.2.2.2, ?_⟩
    · intro i
      by_cases hi : i = block.pivot
      · subst i
        have hm : u block.pivot ∈ block.pivotHaarFiber N := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1), h.2.2.1⟩
        simpa [WhitneyBlock.haarLower, WhitneyBlock.haarUpper] using
          (block.mem_pivotHaarFiber_iff hb _).mp hm
      · let tile := block.tiles ⟨i, hi⟩
        have hp : 0 < tile.length := by simp [WhitneyTile.length]
        exact (index_eq_div_iff hp).mp (h.1 ⟨i, hi⟩).1.symm |> fun hh => by
          simpa only [WhitneyBlock.haarLower, WhitneyBlock.haarUpper, dif_neg hi, WhitneyTile.leftEnd] using hh
    · intro i
      exact ((block.tiles i).contains_endpoints (h.1 i)).2
  · rintro ⟨hU, hV⟩
    have hP := hU block.pivot
    simp only [WhitneyBlock.haarLower, WhitneyBlock.haarUpper, dif_pos rfl] at hP
    have hm := Finset.mem_filter.mp ((block.mem_pivotHaarFiber_iff hb _).mpr hP)
    refine ⟨?_, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1), hm.2, hV.1⟩
    intro i
    let tile := block.tiles i
    have hp : 0 < tile.length := by simp [WhitneyTile.length]
    have hl := hU i
    simp only [WhitneyBlock.haarLower, WhitneyBlock.haarUpper, dif_neg i.property, WhitneyTile.leftEnd] at hl
    exact ⟨((index_eq_div_iff hp).mpr hl).symm, ((index_eq_div_iff hp).mpr (hV.2 i)).symm⟩

/-- Every level in the Haar box passes the nonpivot index check for overlap. -/
theorem WhitneyBlock.haarBoxInterval_matchesLevel {d N : ℕ} {block : WhitneyBlock d}
    {u : Fin d → ℕ} (h : block.HaarBoxInterval N u) : block.MatchesLevel u .haar := by
  intro i
  let tile := block.tiles i
  have hp : 0 < tile.length := by simp [WhitneyTile.length]
  have hl := h i
  simp only [WhitneyBlock.haarLower, WhitneyBlock.haarUpper, dif_neg i.property, WhitneyTile.leftEnd] at hl
  exact (index_eq_div_iff hp).mpr hl

/-- Every level in the sampling box passes the nonpivot index check for overlap. -/
theorem WhitneyBlock.samplingBoxInterval_matchesLevel {d N : ℕ} {block : WhitneyBlock d}
    {v : Fin d → ℕ} (h : block.SamplingBoxInterval N v) : block.MatchesLevel v .sampling := by
  intro i
  let tile := block.tiles i
  have hp : 0 < tile.length := by simp [WhitneyTile.length]
  exact (index_eq_div_iff hp).mpr (h.2 i)

/-- An eligible pair is far exactly when it belongs to a unique product
of the implemented Haar and sampling boxes. -/
theorem farPair_iff_existsUnique_haar_sampling_boxes {d N : ℕ} {u v : Fin d → ℕ}
    (horder : ∀ i, u i ≤ v i) (hN : N < ∑ i, v i) :
    IsFarPair N u v ↔ ∃! block : WhitneyBlock d,
      block ∈ whitneyBlocks d N ∧ block.HaarBoxInterval N u ∧ block.SamplingBoxInterval N v := by
  rw [farPair_block_partition horder hN]
  apply existsUnique_congr
  intro block
  constructor
  · rintro ⟨hb, hp⟩
    exact ⟨mem_whitneyBlocks.mpr hb, (WhitneyBlock.contains_iff_boxIntervals hb u v).mp hp⟩
  · rintro ⟨hb, hp⟩
    have hvalid := mem_whitneyBlocks.mp hb
    exact ⟨hvalid, (WhitneyBlock.contains_iff_boxIntervals hvalid u v).mpr hp⟩

/-- The nonpivot and pivot sampling intervals are at least as fine as the
parent shape used by their block quadrature. -/
theorem WhitneyBlock.shape_le_of_samplingBoxInterval {d N : ℕ} {b : WhitneyBlock d}
    (hb : b.Valid N) {v : Fin d → ℕ} (h : b.SamplingBoxInterval N v) : ∀ i, b.shape N i ≤ v i := by
  have hU : b.HaarBoxInterval N (b.haarLower N) := fun i => ⟨le_rfl, (b.haarEnd_bounds hb i).1⟩
  have hc := (b.contains_iff_boxIntervals hb (b.haarLower N) v).mpr ⟨hU, h⟩
  exact fun i => (b.shape_bounds hb hc).1 i |>.2

end SparseGridCertificate
