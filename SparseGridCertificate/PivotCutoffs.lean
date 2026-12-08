import SparseGridCertificate.WhitneyTiles

namespace SparseGridCertificate

private theorem separation_refines {m n s : ℕ} (hs : 0 < s) :
    ∀ offset j : ℕ, m / 2 ^ (j + offset) + s ≤ n / 2 ^ (j + offset) →
      m / 2 ^ j + s ≤ n / 2 ^ j := by
  intro offset
  induction offset with
  | zero => simp
  | succ offset ih =>
    intro j h
    rw [Nat.add_succ, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
    exact ih j (by omega)

/-- A positive exponent qualifies exactly when the Whitney scale reaches it. -/
theorem le_whitneyScale_iff {d m n j : ℕ} (hj : 0 < j) :
    j ≤ whitneyScale d m n ↔ m / 2 ^ j + (d + 1) ≤ n / 2 ^ j := by
  constructor
  · intro h
    have hscale : whitneyScale d m n ≠ 0 := by omega
    have hsep := Nat.findGreatest_of_ne_zero
      (P := fun k => m / 2 ^ k + (d + 1) ≤ n / 2 ^ k) rfl hscale
    change m / 2 ^ whitneyScale d m n + (d + 1) ≤ n / 2 ^ whitneyScale d m n at hsep
    obtain ⟨offset, heq⟩ := Nat.exists_eq_add_of_le h
    rw [heq] at hsep
    exact separation_refines (Nat.succ_pos d) offset j hsep
  · intro h
    have hpow : (2 : ℕ) ^ j ≤ n := by
      by_contra!
      rw [Nat.div_eq_of_lt this] at h
      exact Nat.not_succ_le_zero _ h
    exact Nat.le_findGreatest (P := fun k => m / 2 ^ k + (d + 1) ≤ n / 2 ^ k)
      ((index_le_two_pow j).trans hpow) h

/-- The first qualifying pivot sampling level above `b`, where
`2 ^ j` is the minimum tile length. -/
def pivotCutoff (d b j u : ℕ) : ℕ :=
  if j = 0 then b + 1 else max (b + 1) ((u / 2 ^ j + (d + 1)) * 2 ^ j)

theorem pivotCutoff_le_iff (d b j u v : ℕ) :
    pivotCutoff d b j u ≤ v ↔ b < v ∧ j ≤ whitneyScale d u v := by
  by_cases hj : j = 0
  · subst j
    simp [pivotCutoff]
  · have hpow : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
    rw [pivotCutoff, ite_eq_right hj, max_le_iff, Nat.succ_le_iff,
      le_whitneyScale_iff (Nat.pos_of_ne_zero hj), Nat.le_div_iff_mul_le hpow]

theorem pivotCutoff_mono (d b j : ℕ) : Monotone (pivotCutoff d b j) := by
  intro u v huv
  by_cases hj : j = 0
  · simp [pivotCutoff, hj]
  · simp only [pivotCutoff, ite_eq_right hj]
    exact max_le_max le_rfl
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right huv) _))

/-- The distinct pivot cutoffs in the manuscript's family indexed by a fixed
pivot and tuple of nonpivot Whitney tiles. -/
def pivotCutoffs (d b j : ℕ) : Finset ℕ :=
  (Finset.range (b + 1)).image (pivotCutoff d b j)

/-- A sampling level lies in the interval starting at the greatest cutoff
which it reaches. This includes the unbounded final interval. -/
def InPivotInterval (d b j start v : ℕ) : Prop :=
  start ∈ pivotCutoffs d b j ∧ start ≤ v ∧
    ∀ s ∈ pivotCutoffs d b j, s ≤ v → s ≤ start

/-- The disjoint pivot intervals group exactly the qualifying pairs. The
condition on the Haar level is the membership rule for the block's left box. -/
theorem pivotBlock_partition (d b j u v : ℕ) (hu : u ≤ b) :
    (b < v ∧ j ≤ whitneyScale d u v) ↔
      ∃! start : ℕ, InPivotInterval d b j start v ∧ pivotCutoff d b j u ≤ start := by
  rw [← pivotCutoff_le_iff]
  constructor
  · intro h
    let s := (pivotCutoffs d b j).filter (· ≤ v)
    have hmem : pivotCutoff d b j u ∈ s := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)), h⟩
    let start := s.max' ⟨_, hmem⟩
    have hstart : start ∈ s := Finset.max'_mem _ _
    have hmax : ∀ t ∈ s, t ≤ start := by
      intro t ht
      exact Finset.le_max' _ t ht
    have hv := Finset.mem_filter.mp hstart
    refine ⟨start, ⟨⟨hv.1, hv.2, fun t ht htv => hmax t (Finset.mem_filter.mpr ⟨ht, htv⟩)⟩,
      hmax _ hmem⟩, ?_⟩
    rintro other ⟨⟨ho, hov, homax⟩, _⟩
    exact le_antisymm (hmax _ (Finset.mem_filter.mpr ⟨ho, hov⟩)) (homax _ hv.1 hv.2)
  · rintro ⟨_, ⟨⟨_, hv, _⟩, hu'⟩, _⟩
    exact hu'.trans hv

/-- Lemma 20(c)'s bound on the number of blocks in a fixed pivot family. -/
theorem pivotCutoffs_card_le (d b j : ℕ) : (pivotCutoffs d b j).card ≤ d + 2 := by
  let W := (2 : ℕ) ^ j
  let q := b / W
  let possible := insert (b + 1) ((Finset.Ioc q (q + (d + 1))).image (· * W))
  have hs : pivotCutoffs d b j ⊆ possible := by
    intro start hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    have hub : u ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    by_cases hj : j = 0
    · simp [pivotCutoff, hj, possible]
    · rw [pivotCutoff, ite_eq_right hj]
      change max (b + 1) ((u / W + (d + 1)) * W) ∈ possible
      by_cases hl : (u / W + (d + 1)) * W ≤ b + 1
      · rw [max_eq_left hl]
        exact Finset.mem_insert_self _ _
      · rw [max_eq_right (le_of_not_ge hl)]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image_of_mem
        apply Finset.mem_Ioc.mpr
        refine ⟨?_, Nat.add_le_add_right (Nat.div_le_div_right hub) _⟩
        by_contra!
        apply hl
        have hmul := Nat.mul_le_mul_right W this
        exact hmul.trans ((Nat.div_mul_le_self b W).trans (Nat.le_succ b))
  calc
    _ ≤ possible.card := Finset.card_le_card hs
    _ ≤ ((Finset.Ioc q (q + (d + 1))).image (· * W)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (Finset.Ioc q (q + (d + 1))).card + 1 :=
      Nat.add_le_add_right Finset.card_image_le _
    _ = _ := by simp

end SparseGridCertificate
