import SparseGridCertificate.HaarAnalysisAxisAdjoint
import SparseGridCertificate.TensorHaarCommute

open MeasureTheory
open scoped ENNReal TorusHaar InnerProductSpace
namespace SparseGridCertificate
noncomputable section

/-- All axis Haar projections commute, including projections on the same axis. -/
theorem torusAxisHaarProjection_commute_all {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i j : Fin (d + 1)) (l k : ℕ) :
    (torusAxisHaarProjection hp i l).comp (torusAxisHaarProjection hp j k) =
      (torusAxisHaarProjection hp j k).comp (torusAxisHaarProjection hp i l) := by
  by_cases hij : i = j
  · subst j
    rw [torusAxisHaarProjection_comp, torusAxisHaarProjection_comp]
    by_cases h : l = k
    · subst k
      simp
    · simp [h, Ne.symm h]
  · exact torusAxisHaarProjection_commute hp hij l k

/-- An axis Haar projection commutes with any finite tensor projection. -/
theorem torusAxisHaarProjection_commute_tensor {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (l : ℕ) (axes : List (Fin (d + 1)))
    (levels : Fin (d + 1) → ℕ) :
    (torusAxisHaarProjection hp i l).comp (torusTensorHaarProjection hp axes levels) =
      (torusTensorHaarProjection hp axes levels).comp (torusAxisHaarProjection hp i l) := by
  induction axes with
  | nil => simp [torusTensorHaarProjection]
  | cons j axes ih =>
    change (torusAxisHaarProjection hp i l).comp
      ((torusAxisHaarProjection hp j (levels j)).comp (torusTensorHaarProjection hp axes levels)) = _
    rw [← ContinuousLinearMap.comp_assoc, torusAxisHaarProjection_commute_all hp i j l (levels j),
      ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc]
    rfl

/-- Every finite tensor Haar projection is self-adjoint on L2. -/
theorem inner_torusTensorHaarProjection_selfAdjoint {d : ℕ}
    (axes : List (Fin (d + 1))) (levels : Fin (d + 1) → ℕ)
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))) :
    ⟪torusTensorHaarProjection (by norm_num) axes levels f, g⟫_ℂ =
      ⟪f, torusTensorHaarProjection (by norm_num) axes levels g⟫_ℂ := by
  induction axes generalizing f g with
  | nil => rfl
  | cons i axes ih =>
    change ⟪torusAxisHaarProjection (by norm_num) i (levels i)
      (torusTensorHaarProjection (by norm_num) axes levels f), g⟫_ℂ =
      ⟪f, torusAxisHaarProjection (by norm_num) i (levels i)
        (torusTensorHaarProjection (by norm_num) axes levels g)⟫_ℂ
    rw [inner_torusAxisHaarProjection_selfAdjoint, ih]
    have hc := torusAxisHaarProjection_commute_tensor (p := 2) (by norm_num) i (levels i) axes levels
    have H := congrArg (fun T => T g) hc
    exact congrArg (fun z => ⟪f, z⟫_ℂ) H.symm

/-- Every finite tensor Haar operator is an idempotent projection. -/
theorem torusTensorHaarProjection_idempotent {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (axes : List (Fin (d + 1))) (levels : Fin (d + 1) → ℕ) :
    (torusTensorHaarProjection hp axes levels).comp (torusTensorHaarProjection hp axes levels) =
      torusTensorHaarProjection hp axes levels := by
  induction axes with
  | nil => simp [torusTensorHaarProjection]
  | cons i axes ih =>
    let A := torusAxisHaarProjection hp i (levels i)
    let B := torusTensorHaarProjection hp axes levels
    change (A.comp B).comp (A.comp B) = A.comp B
    have hAB : A.comp B = B.comp A := torusAxisHaarProjection_commute_tensor hp i (levels i) axes levels
    have hA : A.comp A = A := by simpa [A] using torusAxisHaarProjection_comp hp i (levels i) (levels i)
    have hB : B.comp B = B := ih
    calc
      _ = A.comp (B.comp (A.comp B)) := by rw [ContinuousLinearMap.comp_assoc]
      _ = A.comp ((B.comp A).comp B) := by rw [ContinuousLinearMap.comp_assoc]
      _ = A.comp ((A.comp B).comp B) := by rw [hAB]
      _ = (A.comp A).comp (B.comp B) := by simp [ContinuousLinearMap.comp_assoc]
      _ = _ := by rw [hA, hB]

/-- A Haar level annihilates a tensor projection containing a different
level on the same axis. -/
theorem torusAxisHaarProjection_comp_tensor_eq_zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (i : Fin (d + 1)) (l : ℕ) (axes : List (Fin (d + 1)))
    (levels : Fin (d + 1) → ℕ) (hi : i ∈ axes) (hne : l ≠ levels i) :
    (torusAxisHaarProjection hp i l).comp (torusTensorHaarProjection hp axes levels) = 0 := by
  induction axes with
  | nil => simp at hi
  | cons a axes ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst a
      change (torusAxisHaarProjection hp i l).comp
        ((torusAxisHaarProjection hp i (levels i)).comp (torusTensorHaarProjection hp axes levels)) = 0
      rw [← ContinuousLinearMap.comp_assoc, torusAxisHaarProjection_comp]
      simp [hne]
    · change (torusAxisHaarProjection hp i l).comp
        ((torusAxisHaarProjection hp a (levels a)).comp (torusTensorHaarProjection hp axes levels)) = 0
      rw [← ContinuousLinearMap.comp_assoc, torusAxisHaarProjection_commute_all hp i a l (levels a),
        ContinuousLinearMap.comp_assoc, ih h]
      simp

/-- Tensor projections vanish when both axis lists contain an axis on which
their levels differ. -/
theorem torusTensorHaarProjection_comp_eq_zero_of_diff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (axes₁ axes₂ : List (Fin (d + 1)))
    (u v : Fin (d + 1) → ℕ) (i : Fin (d + 1))
    (hi₁ : i ∈ axes₁) (hi₂ : i ∈ axes₂) (hne : u i ≠ v i) :
    (torusTensorHaarProjection hp axes₁ u).comp (torusTensorHaarProjection hp axes₂ v) = 0 := by
  induction axes₁ with
  | nil => simp at hi₁
  | cons a axes ih =>
    rcases List.mem_cons.mp hi₁ with h | h
    · subst a
      let A := torusAxisHaarProjection hp i (u i)
      let T := torusTensorHaarProjection hp axes u
      let S := torusTensorHaarProjection hp axes₂ v
      change (A.comp T).comp S = 0
      have hc : A.comp T = T.comp A := torusAxisHaarProjection_commute_tensor hp i (u i) axes u
      have hz : A.comp S = 0 := torusAxisHaarProjection_comp_tensor_eq_zero hp i (u i) axes₂ v hi₂ hne
      rw [hc, ContinuousLinearMap.comp_assoc, hz]
      simp
    · change ((torusAxisHaarProjection hp a (u a)).comp
        (torusTensorHaarProjection hp axes u)).comp (torusTensorHaarProjection hp axes₂ v) = 0
      rw [ContinuousLinearMap.comp_assoc, ih h]
      simp

/-- Full-dimensional tensor Haar projections are pairwise orthogonal
idempotents indexed by their axis-level vectors. -/
theorem torusTensorHaarProjection_comp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (u v : Fin (d + 1) → ℕ) :
    (torusTensorHaarProjection hp (List.finRange (d + 1)) u).comp
      (torusTensorHaarProjection hp (List.finRange (d + 1)) v) =
        if u = v then torusTensorHaarProjection hp (List.finRange (d + 1)) v else 0 := by
  classical
  by_cases huv : u = v
  · subst v
    simp only [if_pos rfl]
    exact torusTensorHaarProjection_idempotent hp _ u
  · simp only [huv, if_false]
    have hex : ∃ i, u i ≠ v i := by
      by_contra h
      push_neg at h
      exact huv (funext h)
    obtain ⟨i, hi⟩ := hex
    exact torusTensorHaarProjection_comp_eq_zero_of_diff hp _ _ u v i
      (List.mem_finRange i) (List.mem_finRange i) hi

end
end SparseGridCertificate
