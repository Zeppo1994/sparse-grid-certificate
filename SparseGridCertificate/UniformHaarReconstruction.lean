import SparseGridCertificate.UniformHaarExpansion

open scoped Classical
open scoped ENNReal

namespace SparseGridCertificate

private def allowedHaarMask {d : ℕ} (w v : Fin d → ℕ) (i : Fin d) : Finset Bool :=
  if w i < v i then Finset.univ else {false}

private def haarTableEndpoint {d : ℕ} (u : Fin d → ℕ) (mask : Fin d → Bool) : Fin d → ℕ :=
  fun i => if mask i then u i - 1 else u i

private def haarMaskShift {d : ℕ} (w : Fin d → ℕ) (mask : Fin d → Bool) : Fin d → ℕ :=
  fun i => w i + if mask i then 1 else 0

private abbrev validHaarMask {d : ℕ} (u : Fin d → ℕ) (mask : Fin d → Bool) : Prop :=
  ∀ i, mask i = true → 0 < u i

/-- The signed sum of masks whose one-step upper endpoints remain below v
cancels unless w is the top corner. -/
theorem signedAllowedHaarMasks_eq {d : ℕ} {w v : Fin d → ℕ}
    (hwv : ∀ i, w i ≤ v i) :
    (∑ mask ∈ Fintype.piFinset (allowedHaarMask w v), stencilSign mask) =
      if w = v then 1 else 0 := by
  classical
  have hsign (mask : Fin d → Bool) :
      stencilSign mask = ∏ i, if mask i then (-1 : ℂ) else 1 := by
    unfold stencilSign
    calc
      (-1 : ℂ) ^ (Finset.univ.filter (fun i => mask i)).card =
          ∏ i ∈ Finset.univ with mask i, (-1 : ℂ) := by simp
      _ = ∏ i, if mask i then (-1 : ℂ) else 1 := by rw [Finset.prod_filter]
  have hcoord (i : Fin d) :
      (∑ b ∈ allowedHaarMask w v i, (if b = true then (-1 : ℂ) else 1)) =
        (if w i < v i then 0 else 1) := by
    by_cases hi : w i < v i
    · simp [allowedHaarMask, hi, Fintype.sum_bool]
    · have hev : w i = v i := le_antisymm (hwv i) (Nat.le_of_not_gt hi)
      simp [allowedHaarMask, hi, hev]
  calc
    _ = ∑ mask ∈ Fintype.piFinset (allowedHaarMask w v), ∏ i, if mask i then (-1 : ℂ) else 1 := by
      apply Finset.sum_congr rfl
      intro mask hm
      exact hsign mask
    _ = ∏ i, ∑ b ∈ allowedHaarMask w v i, if b = true then (-1 : ℂ) else 1 := by
      exact (Finset.prod_univ_sum (allowedHaarMask w v)
        (fun _ (b : Bool) => if b = true then (-1 : ℂ) else 1)).symm
    _ = if w = v then 1 else 0 := by
      by_cases h : w = v
      · subst v
        simp [hcoord]
      · have hlt : ∃ i, w i < v i := by
          by_contra hn
          push_neg at hn
          exact h (funext fun i => le_antisymm (hwv i) (hn i))
        obtain ⟨i, hi⟩ := hlt
        rw [if_neg h]
        rw [Finset.prod_eq_zero (Finset.mem_univ i)]
        · simp [hcoord, hi]

/-- Finite Haar stencils of a table telescope exactly to the table's finest
cell average. This is the finite-difference identity underlying the full
sampling/Haar pair expansion. -/
theorem sum_tensorHaarTableComponent_eq_average {d : ℕ} {v : Fin d → ℕ}
    (a : DyadicTable v) (x : UnitAddTorus (Fin d)) :
    (∑ u ∈ tensorHaarLevelsBelow v,
      tensorHaarTableComponent u v a x) = averageDyadicTable v a x := by
  classical
  let U := tensorHaarLevelsBelow v
  let M := (Finset.univ : Finset (Fin d → Bool))
  let S := (U ×ˢ M).filter fun z => validHaarMask z.1 z.2
  let T := (U ×ˢ M).filter fun z => haarMaskShift z.1 z.2 ∈ U
  let e (z : (Fin d → ℕ) × (Fin d → Bool)) := (haarTableEndpoint z.1 z.2, z.2)
  have hend (u : Fin d → ℕ) (mask : Fin d → Bool)
      (hvalid : validHaarMask u mask) :
      haarMaskShift (haarTableEndpoint u mask) mask = u := by
    funext i
    by_cases hm : mask i = true
    · have hp := hvalid i hm
      simp [haarMaskShift, haarTableEndpoint, hm]
      omega
    · simp [haarMaskShift, haarTableEndpoint, hm]
  have hend' (w : Fin d → ℕ) (mask : Fin d → Bool) :
      haarTableEndpoint (haarMaskShift w mask) mask = w := by
    funext i
    by_cases hm : mask i = true
    · simp [haarTableEndpoint, haarMaskShift, hm]
    · simp [haarTableEndpoint, haarMaskShift, hm]
  have he_mem (z : (Fin d → ℕ) × (Fin d → Bool)) (hz : z ∈ S) : e z ∈ T := by
    rcases Finset.mem_filter.mp hz with ⟨hzprod, hvalid⟩
    have hu : haarTableEndpoint z.1 z.2 ∈ U := by
      apply mem_tensorHaarLevelsBelow.mpr
      intro i
      have hle : haarTableEndpoint z.1 z.2 i ≤ z.1 i := by
        unfold haarTableEndpoint
        split_ifs <;> omega
      exact hle.trans (mem_tensorHaarLevelsBelow.mp (Finset.mem_product.mp hzprod).1 i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, (Finset.mem_product.mp hzprod).2⟩,
      by rw [hend _ _ hvalid]; exact (Finset.mem_product.mp hzprod).1⟩
  have he_inj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, e z₁ = e z₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    rcases z₁ with ⟨u₁, m₁⟩
    rcases z₂ with ⟨u₂, m₂⟩
    change (haarTableEndpoint u₁ m₁, m₁) = (haarTableEndpoint u₂ m₂, m₂) at heq
    rcases Prod.mk.inj heq with ⟨hfst, hm⟩
    have hlev : u₁ = u₂ := by
      calc
        u₁ = haarMaskShift (haarTableEndpoint u₁ m₁) m₁ :=
          (hend u₁ m₁ (Finset.mem_filter.mp hz₁).2).symm
        _ = haarMaskShift (haarTableEndpoint u₂ m₂) m₂ := by rw [hfst, hm]
        _ = u₂ := hend u₂ m₂ (Finset.mem_filter.mp hz₂).2
    exact Prod.ext hlev hm
  have he_surj : ∀ z ∈ T, ∃ y, ∃ hy : y ∈ S, e y = z := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzprod, hshift⟩
    let y := (haarMaskShift z.1 z.2, z.2)
    have hy : y ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hshift, (Finset.mem_product.mp hzprod).2⟩, ?_⟩
      intro i hi
      change z.2 i = true at hi
      change 0 < haarMaskShift z.1 z.2 i
      simp [haarMaskShift, hi]
    exact ⟨y, hy, by simp [e, y, hend']⟩
  let A (j : Fin d → ℕ) := averageDyadicTable j a x
  have hsum :
      (∑ u ∈ U, ∑ mask ∈ M, if validHaarMask u mask then
        stencilSign mask * A (haarTableEndpoint u mask) else 0) = A v := by
    calc
      _ = ∑ z ∈ S, stencilSign z.2 * A (haarTableEndpoint z.1 z.2) := by
        rw [← Finset.sum_product U M (fun z => if validHaarMask z.1 z.2 then
          stencilSign z.2 * A (haarTableEndpoint z.1 z.2) else 0)]
        rw [← Finset.sum_filter]
      _ = ∑ z ∈ T, stencilSign z.2 * A z.1 :=
        Finset.sum_bij (fun z _ => e z) he_mem he_inj he_surj (fun z hz => by
          simp [e])
      _ = A v := by
        rw [Finset.sum_filter]
        rw [Finset.sum_product U M (fun z => if haarMaskShift z.1 z.2 ∈ U then
          stencilSign z.2 * A z.1 else 0)]
        change (∑ w ∈ U, ∑ mask ∈ M,
          if haarMaskShift w mask ∈ U then stencilSign mask * A w else 0) = A v
        calc
          _ = ∑ w ∈ U, if w = v then A v else 0 := by
            apply Finset.sum_congr rfl
            intro w hw
            let Q := (Finset.univ : Finset (Fin d → Bool)).filter fun mask => haarMaskShift w mask ∈ U
            have hQ : Q = Fintype.piFinset (allowedHaarMask w v) := by
              ext mask
              simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
              change (haarMaskShift w mask ∈ tensorHaarLevelsBelow v) ↔
                mask ∈ Fintype.piFinset (allowedHaarMask w v)
              rw [mem_tensorHaarLevelsBelow]
              simp only [Fintype.mem_piFinset]
              constructor
              · intro h i
                by_cases hlt : w i < v i
                · simp [allowedHaarMask, hlt]
                · have hvw : w i = v i := le_antisymm (mem_tensorHaarLevelsBelow.mp hw i) (Nat.le_of_not_gt hlt)
                  cases hm : mask i
                  · simp [allowedHaarMask, hlt, hm]
                  · have hi := h i
                    simp [haarMaskShift, hm, hvw] at hi
              · intro h i
                by_cases hlt : w i < v i
                · cases hm : mask i <;> simp [haarMaskShift, allowedHaarMask, hlt, hm] <;> omega
                · have hvw : w i = v i := le_antisymm (mem_tensorHaarLevelsBelow.mp hw i) (Nat.le_of_not_gt hlt)
                  have hm : mask i = false := by simpa [allowedHaarMask, hvw] using h i
                  simpa [haarMaskShift, hm, hvw]
            change (∑ mask ∈ M,
              if haarMaskShift w mask ∈ U then stencilSign mask * A w else 0) = _
            rw [← Finset.sum_filter]
            change (∑ mask ∈ Q, stencilSign mask * A w) = _
            rw [hQ]
            rw [← Finset.sum_mul]
            rw [signedAllowedHaarMasks_eq (fun i => (mem_tensorHaarLevelsBelow.mp hw) i)]
            by_cases hvw : w = v
            · subst w
              simp [U, A, mem_tensorHaarLevelsBelow]
            · simp [hvw]
          _ = A v := by simp [U, mem_tensorHaarLevelsBelow]
  change (∑ u ∈ U, tensorHaarTableComponent u v a x) = A v
  unfold tensorHaarTableComponent
  have hcomp :
      (∑ u ∈ U, ∑ mask : Fin d → Bool,
        if (∀ i, mask i = true → 0 < u i) then
          stencilSign mask * A (haarTableEndpoint u mask) else 0) = A v := hsum
  have hcomponent (u : Fin d → ℕ) (hu : u ∈ U) :
      tensorHaarTableComponent u v a x =
        ∑ mask : Fin d → Bool, if (∀ i, mask i = true → 0 < u i) then
          stencilSign mask * A (haarTableEndpoint u mask) else 0 := by
    unfold tensorHaarTableComponent
    apply Finset.sum_congr rfl
    intro mask hm
    by_cases hvld : ∀ i, mask i = true → 0 < u i
    · have hlevel (i : Fin d) : haarTableEndpoint u mask i ≤ v i := by
        unfold haarTableEndpoint
        split_ifs
        · exact (Nat.sub_le _ _).trans ((mem_tensorHaarLevelsBelow.mp hu) i)
        · exact (mem_tensorHaarLevelsBelow.mp hu) i
      rw [if_pos hvld, if_pos hvld]
      have heq : tensorHaarTableEndpoint u mask = haarTableEndpoint u mask := rfl
      rw [heq]
      rw [tensorCellAverage_stepTable (haarTableEndpoint u mask) v hlevel a]
    · rw [if_neg hvld, if_neg hvld]
  rw [← hcomp]
  apply Finset.sum_congr rfl
  intro u hu
  exact hcomponent u hu

theorem sum_tensorHaarTableComponent_eq_table {d : ℕ} {v : Fin d → ℕ}
    (a : DyadicTable v) (x : UnitAddTorus (Fin d)) :
    (∑ u ∈ tensorHaarLevelsBelow v, tensorHaarTableComponent u v a x) =
      dyadicTableFunction a x := by
  rw [sum_tensorHaarTableComponent_eq_average]
  exact averageDyadicTable_self a x

theorem sum_tensorSamplingHaarTableComponent_eq_piece {d : ℕ}
    (v : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    (∑ u ∈ tensorHaarLevelsBelow v,
      tensorHaarTableComponent u v (tensorSamplingPieceTable v f) x) =
        coordinateSamplingPieceList (List.finRange d) v f x := by
  rw [sum_tensorHaarTableComponent_eq_table]
  rw [← tensorSamplingPieceList_eq_dyadicTableFunction]

set_option maxHeartbeats 1200000 in
theorem tensorSparseResidual_eq_tensorHaarPairTail {d : ℕ} {p r : ℝ}
    (hp : 0 < p) (hr : p⁻¹ < r) (f : C(UnitAddTorus (Fin d), ℂ))
    (hf : trigSquareNorm p r
      (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞)
    (N : ℕ) (x : UnitAddTorus (Fin d)) :
    f x - tensorSparseInterpolant d N f x =
      ∑' v : {v : Fin d → ℕ // N < ∑ i, v i},
        ∑ u ∈ tensorHaarLevelsBelow v.1,
          tensorHaarTableComponent u v.1 (tensorSamplingPieceTable v.1 f) x := by
  calc
    f x - tensorSparseInterpolant d N f x =
        ∑' v : {v : Fin d → ℕ // N < ∑ i, v i},
          coordinateSamplingPieceList (List.finRange d) v.1 f x :=
      tensorSparseResidual_eq_samplingTail (p := p) (r := r) hp hr f hf N x
    _ = _ := by
      apply tsum_congr
      intro v
      exact (sum_tensorSamplingHaarTableComponent_eq_piece v.1 f x).symm

end SparseGridCertificate
