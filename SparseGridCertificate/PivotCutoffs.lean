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

/-- The tile length is antitone in its Haar level and monotone in its
sampling level, as in Lemmas 9(d) and 20(d). -/
theorem tileLength_mono {d m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    tileLength d m' n ≤ tileLength d m n' := by
  apply Nat.pow_le_pow_right (by decide)
  by_cases hz : whitneyScale d m' n = 0
  · simp [hz]
  · have h := (le_whitneyScale_iff (d := d) (m := m') (n := n) (Nat.pos_of_ne_zero hz)).mp le_rfl
    apply (le_whitneyScale_iff (Nat.pos_of_ne_zero hz)).mpr
    exact ((Nat.add_le_add_right (Nat.div_le_div_right hm) _).trans h).trans
      (Nat.div_le_div_right hn)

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

/-- The unique cutoff fiber of an admissible Haar level has a sampling tail
starting at that cutoff. -/
theorem pivotBlock_partition (d b j u v : ℕ) (hu : u ≤ b) :
    (b < v ∧ j ≤ whitneyScale d u v) ↔
      ∃! start : ℕ, start ∈ pivotCutoffs d b j ∧
        pivotCutoff d b j u = start ∧ start ≤ v := by
  rw [← pivotCutoff_le_iff]
  constructor
  · intro h
    exact ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hu)),
      rfl, h⟩, fun _ h' => h'.2.1.symm⟩
  · rintro ⟨_, ⟨_, rfl, h⟩, _⟩
    exact h

/-- Lemma 23(c)'s bound on the number of blocks in a fixed pivot family. -/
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
