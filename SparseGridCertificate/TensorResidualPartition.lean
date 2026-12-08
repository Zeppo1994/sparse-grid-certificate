import SparseGridCertificate.WhitneyBoxGeometry

open scoped Classical

namespace SparseGridCertificate

/-- The levels of all Haar components of a step function at level `v`. -/
def tensorHaarLevelsBelow {d : ℕ} (v : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (v i + 1))

theorem mem_tensorHaarLevelsBelow {d : ℕ} {u v : Fin d → ℕ} :
    u ∈ tensorHaarLevelsBelow v ↔ ∀ i, u i ≤ v i := by
  simp [tensorHaarLevelsBelow, Fintype.mem_piFinset]

/-- The finite set of Haar levels for a Whitney block. -/
noncomputable def tensorHaarLevelBox {d : ℕ} (N : ℕ) (b : WhitneyBlock d) : Finset (Fin d → ℕ) :=
  (tensorHaarLevelsBelow (b.haarUpper N)).filter (b.HaarBoxInterval N)

theorem mem_tensorHaarLevelBox {d N : ℕ} {b : WhitneyBlock d} {u : Fin d → ℕ} :
    u ∈ tensorHaarLevelBox N b ↔ b.HaarBoxInterval N u := by
  simp only [tensorHaarLevelBox, Finset.mem_filter, mem_tensorHaarLevelsBelow]
  exact ⟨And.right, fun h => ⟨fun i => (h i).2, h⟩⟩

/-- The remaining Haar levels of a step function after the far corrections. -/
noncomputable def tensorNearHaarLevels {d : ℕ} (N : ℕ) (v : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  (tensorHaarLevelsBelow v).filter (fun u => ¬ IsFarPair N u v)

/-- Summing the Whitney product boxes counts each far pair exactly once. -/
theorem sum_tensorHaarLevelBox_eq_far {d N : ℕ} {E : Type*} [AddCommMonoid E]
    (v : Fin d → ℕ) (hN : N < ∑ i, v i) (T : (Fin d → ℕ) → E) :
    (∑ b ∈ (whitneyBlocks d N).filter (fun b => b.SamplingBoxInterval N v), ∑ u ∈ tensorHaarLevelBox N b, T u) =
      ∑ u ∈ (tensorHaarLevelsBelow v).filter (fun u => IsFarPair N u v), T u := by
  classical
  let W := (whitneyBlocks d N).filter (fun b => b.SamplingBoxInterval N v)
  let U := tensorHaarLevelsBelow v
  have hsubset (b : WhitneyBlock d) (hb : b ∈ W) : tensorHaarLevelBox N b ⊆ U := by
    obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hb
    intro u hu
    have hb' := mem_whitneyBlocks.mp hb
    have h := (WhitneyBlock.contains_iff_boxIntervals hb' u v).mpr ⟨mem_tensorHaarLevelBox.mp hu, hv⟩
    exact mem_tensorHaarLevelsBelow.mpr (fun i =>
      ((b.shape_bounds hb' h).1 i).1.trans ((b.shape_bounds hb' h).1 i).2)
  have hfilter (b : WhitneyBlock d) (hb : b ∈ W) :
      ∑ u ∈ tensorHaarLevelBox N b, T u = ∑ u ∈ U, if u ∈ tensorHaarLevelBox N b then T u else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsubset b hb)]
  calc
    _ = ∑ b ∈ W, ∑ u ∈ U, if u ∈ tensorHaarLevelBox N b then T u else 0 := Finset.sum_congr rfl hfilter
    _ = ∑ u ∈ U, ∑ b ∈ W, if u ∈ tensorHaarLevelBox N b then T u else 0 := Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      have horder := mem_tensorHaarLevelsBelow.mp hu
      by_cases h : IsFarPair N u v
      · obtain ⟨b, hb, hunique⟩ := (farPair_iff_existsUnique_haar_sampling_boxes horder hN).mp h
        have hbW : b ∈ W := Finset.mem_filter.mpr ⟨hb.1, hb.2.2⟩
        rw [ite_eq_left h, Finset.sum_eq_single b]
        · exact ite_eq_left (mem_tensorHaarLevelBox.mpr hb.2.1)
        · intro c hc hne
          have hc₁ := Finset.mem_filter.mp hc
          exact ite_eq_right fun hcu => hne (hunique c ⟨hc₁.1, mem_tensorHaarLevelBox.mp hcu, hc₁.2⟩)
        · intro hnot
          exact (hnot hbW).elim
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero
        intro b hb
        obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hb
        have hvalid := mem_whitneyBlocks.mp hb
        exact ite_eq_right fun hbu => h (b.far_of_contains horder hvalid
          ((b.contains_iff_boxIntervals hvalid u v).mpr ⟨mem_tensorHaarLevelBox.mp hbu, hv⟩))

/-- The near and far decomposition applies to finite sums of arbitrary
Haar coefficients in any dimension. -/
theorem tensor_residual_partition {d N : ℕ} {E : Type*} [AddCommMonoid E]
    (s : Finset (Fin d → ℕ)) (hN : ∀ v ∈ s, N < ∑ i, v i)
    (A : (Fin d → ℕ) → (Fin d → ℕ) → E) :
    (∑ v ∈ s, ∑ u ∈ tensorHaarLevelsBelow v, A v u) =
      (∑ v ∈ s, ∑ u ∈ tensorNearHaarLevels N v, A v u) +
        ∑ b ∈ whitneyBlocks d N, ∑ v ∈ s.filter (b.SamplingBoxInterval N),
          ∑ u ∈ tensorHaarLevelBox N b, A v u := by
  classical
  have hFB : (∑ b ∈ whitneyBlocks d N, ∑ v ∈ s.filter (b.SamplingBoxInterval N),
      ∑ u ∈ tensorHaarLevelBox N b, A v u) =
      ∑ v ∈ s, ∑ u ∈ (tensorHaarLevelsBelow v).filter (fun u => IsFarPair N u v), A v u := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    have he := Finset.sum_filter (s := whitneyBlocks d N) (p := fun b : WhitneyBlock d => b.SamplingBoxInterval N v)
      (f := fun b => ∑ u ∈ tensorHaarLevelBox N b, A v u)
    exact he.symm.trans ((sum_tensorHaarLevelBox_eq_far v (hN v hv) (A v)).trans (Finset.sum_filter _ _))
  rw [hFB, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  unfold tensorNearHaarLevels
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]

end SparseGridCertificate
