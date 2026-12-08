import SparseGridCertificate.HaarSamplingExpansion

open MeasureTheory
open scoped ENNReal TorusHaar unitInterval Classical

namespace SparseGridCertificate

private abbrev X := UnitAddTorus (Fin 2)
private noncomputable abbrev ν : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)

/-- The order on pairs is the square-function order, with the second
coordinate written first. -/
def haarLevelsBelow (v : Fin 2 → ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (v 1 + 1) ×ˢ Finset.range (v 0 + 1)

private theorem mem_haarLevelsBelow (v : Fin 2 → ℕ) (u : ℕ × ℕ) :
    u ∈ haarLevelsBelow v ↔ ∀ i, (![u.2, u.1] : Fin 2 → ℕ) i ≤ v i := by
  simp [haarLevelsBelow, Fin.forall_fin_two, Nat.lt_succ_iff, and_comm]

/-- Near Haar levels for a fixed sampled piece. -/
noncomputable def nearHaarLevels (N : ℕ) (v : Fin 2 → ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (haarLevelsBelow v).filter (fun u => ¬ IsFarPair N ![u.2, u.1] v)

/-- Far Haar levels for a fixed sampled piece. -/
noncomputable def farHaarLevels (N : ℕ) (v : Fin 2 → ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (haarLevelsBelow v).filter (fun u => IsFarPair N ![u.2, u.1] v)

theorem mem_nearHaarLevels {N : ℕ} {v : Fin 2 → ℕ} {u : ℕ × ℕ} :
    u ∈ nearHaarLevels N v ↔ (∀ i, (![u.2, u.1] : Fin 2 → ℕ) i ≤ v i) ∧ ¬ IsFarPair N ![u.2, u.1] v := by
  classical
  simp only [nearHaarLevels, Finset.mem_filter, mem_haarLevelsBelow]

private theorem haarLevelBox_subset_haarLevelsBelow {N : ℕ} {b : WhitneyBlock 2} {v : Fin 2 → ℕ}
    (hb : b ∈ whitneyBlocks 2 N) (hv : b.SamplingBoxInterval N v) : b.haarLevelBox N ⊆ haarLevelsBelow v := by
  intro u hu
  let w : Fin 2 → ℕ := ![u.2, u.1]
  have he : u = (w 1, w 0) := by cases u; rfl
  rw [he, WhitneyBlock.mem_haarLevelBox_iff] at hu
  have hvalid := mem_whitneyBlocks.mp hb
  have hc := (WhitneyBlock.contains_iff_boxIntervals hvalid w v).mpr ⟨hu, hv⟩
  exact (mem_haarLevelsBelow v u).mpr (fun i =>
    ((b.shape_bounds hvalid hc).1 i).1.trans ((b.shape_bounds hvalid hc).1 i).2)

/-- For eligible sampling levels each far pair is counted exactly once by
the implemented product boxes. This identity holds for any assigned values. -/
theorem sum_haarBoxes_eq_farHaarLevels {E : Type*} [AddCommMonoid E] (N : ℕ) (v : Fin 2 → ℕ)
    (hN : N < ∑ i, v i) (T : ℕ × ℕ → E) :
    (∑ b ∈ (whitneyBlocks 2 N).filter (fun b => b.SamplingBoxInterval N v), ∑ u ∈ b.haarLevelBox N, T u) =
      ∑ u ∈ farHaarLevels N v, T u := by
  classical
  let W := (whitneyBlocks 2 N).filter (fun b => b.SamplingBoxInterval N v)
  let U := haarLevelsBelow v
  have hfilter (b : WhitneyBlock 2) (hb : b ∈ W) :
      ∑ u ∈ b.haarLevelBox N, T u = ∑ u ∈ U, if u ∈ b.haarLevelBox N then T u else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    have hb' := Finset.mem_filter.mp hb
    rw [Finset.inter_eq_right.mpr (haarLevelBox_subset_haarLevelsBelow hb'.1 hb'.2)]
  calc
    _ = ∑ b ∈ W, ∑ u ∈ U, if u ∈ b.haarLevelBox N then T u else 0 := Finset.sum_congr rfl hfilter
    _ = ∑ u ∈ U, ∑ b ∈ W, if u ∈ b.haarLevelBox N then T u else 0 := Finset.sum_comm
    _ = _ := by
      rw [farHaarLevels, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      let a : Fin 2 → ℕ := ![u.2, u.1]
      have hua : (a 1, a 0) = u := by cases u; rfl
      have he (b : WhitneyBlock 2) : u ∈ b.haarLevelBox N ↔ b.HaarBoxInterval N a := by
        rw [← hua, WhitneyBlock.mem_haarLevelBox_iff]
      have horder := (mem_haarLevelsBelow v u).1 hu
      have huniq := farPair_iff_existsUnique_haar_sampling_boxes horder hN
      by_cases h : IsFarPair N a v
      · obtain ⟨b, hb, hunique⟩ := huniq.mp h
        have hbW : b ∈ W := Finset.mem_filter.mpr ⟨hb.1, hb.2.2⟩
        rw [if_pos h]
        rw [Finset.sum_eq_single b]
        · exact if_pos ((he b).2 hb.2.1)
        · intro c hc hne
          have hc₁ := Finset.mem_filter.mp hc
          refine if_neg fun hcu => hne (hunique c ⟨hc₁.1, (he c).1 hcu, hc₁.2⟩)
        · intro hnot; exact (hnot hbW).elim
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro b hb
        have hb' := Finset.mem_filter.mp hb
        refine if_neg fun hbu => h (WhitneyBlock.far_of_contains horder (mem_whitneyBlocks.mp hb'.1) ?_)
        exact (WhitneyBlock.contains_iff_boxIntervals (mem_whitneyBlocks.mp hb'.1) a v).mpr ⟨(he b).1 hbu, hb'.2⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Exact finite partition of the lifted sampling residual into near
projections and the implemented far Haar boxes. -/
theorem finite_sampling_residual_partition (hp : p ≠ ∞) (N : ℕ) (s : Finset (Fin 2 → ℕ)) (f : X → ℂ)
    (hN : ∀ v ∈ s, N < ∑ i, v i) :
    (∑ v ∈ s, tensorSamplingPieceOnSquare p v f) =
      (∑ v ∈ s, ∑ u ∈ nearHaarLevels N v, tensorHaarBlock hp u.2 u.1 (tensorSamplingPieceOnSquare p v f)) +
        ∑ b ∈ whitneyBlocks 2 N, ∑ v ∈ s.filter (b.SamplingBoxInterval N),
          ∑ u ∈ b.haarLevelBox N, tensorHaarBlock hp u.2 u.1 (tensorSamplingPieceOnSquare p v f) := by
  classical
  let A (v : Fin 2 → ℕ) (u : ℕ × ℕ) := tensorHaarBlock hp u.2 u.1 (tensorSamplingPieceOnSquare p v f)
  have hA (v : Fin 2 → ℕ) : ∑ u ∈ haarLevelsBelow v, A v u = tensorSamplingPieceOnSquare p v f := by
    rw [haarLevelsBelow, Finset.sum_product]
    exact sum_tensorHaarBlock_samplingPiece hp v f
  have hFB : (∑ b ∈ whitneyBlocks 2 N, ∑ v ∈ s.filter (b.SamplingBoxInterval N), ∑ u ∈ b.haarLevelBox N, A v u) =
      ∑ v ∈ s, ∑ u ∈ farHaarLevels N v, A v u := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    have he := Finset.sum_filter (s := whitneyBlocks 2 N) (p := fun b : WhitneyBlock 2 => b.SamplingBoxInterval N v)
      (f := fun b => ∑ u ∈ b.haarLevelBox N, A v u)
    exact he.symm.trans (sum_haarBoxes_eq_farHaarLevels N v (hN v hv) (A v))
  rw [hFB, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  change tensorSamplingPieceOnSquare p v f = (∑ u ∈ nearHaarLevels N v, A v u) + ∑ u ∈ farHaarLevels N v, A v u
  conv_lhs => rw [← hA v]
  unfold nearHaarLevels farHaarLevels
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]

end SparseGridCertificate
