import SparseGridCertificate.SamplingProductPeetre
import SparseGridCertificate.SamplingGeometry

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin d)
private abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- In a fixed coordinate, every section is a polynomial in the given
sharp band. The coefficient functions may depend on all other coordinates. -/
def TorusHasAxisBand {d : ℕ} (i : Fin d) (k : ℕ) (g : X d → ℂ) : Prop :=
  ∀ x : X d, ∃ c : ℤ → ℂ, ∀ z : CircleTorus,
    g (Function.update x i (z 0)) = circleBandPolynomial k c z

private theorem TorusHasAxisBand.add {d : ℕ} {i : Fin d} {k : ℕ} {g h : X d → ℂ}
    (hg : TorusHasAxisBand i k g) (hh : TorusHasAxisBand i k h) : TorusHasAxisBand i k (g + h) := by
  intro x
  obtain ⟨c, hc⟩ := hg x
  obtain ⟨b, hb⟩ := hh x
  refine ⟨c + b, fun z => ?_⟩
  simp only [Pi.add_apply, hc z, hb z, circleBandPolynomial, add_mul, Finset.sum_add_distrib]

private theorem TorusHasAxisBand.fourierTerm {d : ℕ} (i : Fin d) (k : ℕ)
    (n : Fin d → ℤ) (hn : n i ∈ frequencyBand k) (c : ℂ) :
    TorusHasAxisBand i k (fun x => c * UnitAddTorus.mFourier n x) := by
  classical
  intro x
  let C := c * ∏ j ∈ Finset.univ.erase i, AddCircle.fourier (n j) (x j)
  refine ⟨fun m => if m = n i then C else 0, fun z => ?_⟩
  have he : UnitAddTorus.mFourier n (Function.update x i (z 0)) =
      AddCircle.fourier (n i) (z 0) * ∏ j ∈ Finset.univ.erase i, AddCircle.fourier (n j) (x j) := by
    change (∏ j, AddCircle.fourier (n j) (Function.update x i (z 0) j)) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  change c * UnitAddTorus.mFourier n (Function.update x i (z 0)) = _
  rw [he, circleBandPolynomial, Finset.sum_eq_single_of_mem (n i) hn]
  · simp only [ite_true]
    unfold C
    ring
  · intro m _ hm
    simp [hm]

/-- Every mixed Fourier block has the right sharp bands in all axes. -/
theorem torusHasAxisBand_fourierBlock {d : ℕ} (k : Fin d → ℕ) (f : X d → ℂ) (i : Fin d) :
    TorusHasAxisBand i (k i) (fourierBlock k f) := by
  classical
  let H (n : Fin d → ℤ) (x : X d) := UnitAddTorus.mFourierCoeff f n * UnitAddTorus.mFourier n x
  have he : fourierBlock k f = ∑ n ∈ frequencyBox k, H n := by
    funext x; simp [fourierBlock, H]
  rw [he]
  have hsum (A : Finset (Fin d → ℤ)) (hA : ∀ n ∈ A, n i ∈ frequencyBand (k i)) :
      TorusHasAxisBand i (k i) (∑ n ∈ A, H n) := by
    induction A using Finset.induction_on with
    | empty => intro x; exact ⟨0, by simp [circleBandPolynomial]⟩
    | insert n A hn ih =>
      rw [Finset.sum_insert hn]
      exact (TorusHasAxisBand.fourierTerm i (k i) n (hA n (Finset.mem_insert_self _ _)) _).add
        (ih (fun m hm => hA m (Finset.mem_insert_of_mem hm)))
  exact hsum _ (fun n hn => Fintype.mem_piFinset.mp hn i)

private theorem TorusHasAxisBand.coordinateSamplingPiece {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {k : ℕ} (u : ℕ) {g : X d → ℂ} (hg : TorusHasAxisBand i k g) :
    TorusHasAxisBand i k (coordinateSamplingPiece j u g) := by
  intro x
  let y (a : ℕ) : X d := Function.update x j (dyadicLeftEndpoint a (x j))
  have h (a : ℕ) (z : CircleTorus) :
      coordinateInterpolant j a g (Function.update x i (z 0)) = g (Function.update (y a) i (z 0)) := by
    unfold coordinateInterpolant y
    rw [Function.update_of_ne hij.symm, Function.update_comm hij]
  cases u with
  | zero =>
    obtain ⟨c, hc⟩ := hg (y 0)
    exact ⟨c, fun z => (h 0 z).trans (hc z)⟩
  | succ a =>
    obtain ⟨c, hc⟩ := hg (y (a+1))
    obtain ⟨b, hb⟩ := hg (y a)
    refine ⟨c - b, fun z => ?_⟩
    change coordinateInterpolant j (a+1) g (Function.update x i (z 0)) -
      coordinateInterpolant j a g (Function.update x i (z 0)) = _
    rw [h, h, hc, hb]
    simp only [circleBandPolynomial, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem TorusHasAxisBand.coordinateSamplingPieceList {d : ℕ} {i : Fin d} {k : ℕ}
    (is : List (Fin d)) (hi : i ∉ is) (j : Fin d → ℕ) {g : X d → ℂ}
    (hg : TorusHasAxisBand i k g) : TorusHasAxisBand i k (coordinateSamplingPieceList is j g) := by
  induction is with
  | nil => exact hg
  | cons a is ih =>
    exact (ih (fun h => hi (List.mem_cons_of_mem _ h))).coordinateSamplingPiece
      (fun he => hi (List.mem_cons.mpr (Or.inl he))) _

/-- The nonnegative one-axis Peetre operator acting on torus functions. -/
noncomputable def torusAxisPeetre {d : ℕ} (i : Fin d) (k : ℕ) (a : ℝ)
    (G : X d → ℝ≥0∞) (x : X d) : ℝ≥0∞ :=
  ⨆ y : Line, G (Function.update x i (Torus.quotientProj y 0)) *
    coordinatePeetreWeight k a (torusCoordinateLift (fun _ => x i)) y

/-- The Peetre supremum over independent displacements in the given axes. -/
noncomputable def torusAxesPeetre {d : ℕ} (is : List (Fin d)) (k : Fin d → ℕ) (a : ℝ)
    (G : X d → ℝ≥0∞) : X d → ℝ≥0∞ :=
  is.foldr (fun i => torusAxisPeetre i (k i) a) G

private theorem coordinateSamplingPiece_eq_slice {d : ℕ} (i : Fin d) (j : ℕ)
    (g : X d → ℂ) (x : X d) : coordinateSamplingPiece i j g x =
      samplingPiece j (fun z : CircleTorus => g (Function.update x i (z 0))) (fun _ => x i) := by
  cases j <;> rfl

private theorem coordinateSamplingPiece_le_axisPeetre {d : ℕ} (i : Fin d) (j k M : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) {g : X d → ℂ} (hg : TorusHasAxisBand i k g) (x : X d) :
    ‖coordinateSamplingPiece i j g x‖ₑ ≤
      samplingBandConstant M * samplingBandFactor a j k * torusAxisPeetre i k a (fun y => ‖g y‖ₑ) x := by
  obtain ⟨c, hc⟩ := hg x
  rw [coordinateSamplingPiece_eq_slice, funext hc]
  have h := samplingPiece_circleBandPolynomial_le j k M ha ha₁ c (fun _ => x i)
  unfold periodicPeetre at h
  unfold torusAxisPeetre
  simpa only [Function.comp_apply, coordinatePeetreWeight, hc] using h

/-- Iteration of the exact one-dimensional sampling estimate on a sharp
Fourier block. The independent Peetre maxima retain the anisotropic scales. -/
theorem coordinateSamplingPieceList_le_axesPeetre {d : ℕ} (is : List (Fin d)) (hi : is.Nodup)
    (j k : Fin d → ℕ) (M : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (g : X d → ℂ) (hg : ∀ i ∈ is, TorusHasAxisBand i (k i) g) (x : X d) :
    ‖coordinateSamplingPieceList is j g x‖ₑ ≤
      (is.map (fun i => samplingBandConstant M * samplingBandFactor a (j i) (k i))).prod *
        torusAxesPeetre is k a (fun z => ‖g z‖ₑ) x := by
  induction is generalizing x with
  | nil => simp [coordinateSamplingPieceList, torusAxesPeetre]
  | cons i is ih =>
    let h := coordinateSamplingPieceList is j g
    have hb : TorusHasAxisBand i (k i) h := (hg i List.mem_cons_self).coordinateSamplingPieceList is
      (List.nodup_cons.mp hi).1 j
    have hs := coordinateSamplingPiece_le_axisPeetre i (j i) (k i) M ha ha₁ hb x
    let C := (is.map (fun l => samplingBandConstant M * samplingBandFactor a (j l) (k l))).prod
    have hh : torusAxisPeetre i (k i) a (fun z => ‖h z‖ₑ) x ≤
        C * torusAxisPeetre i (k i) a (torusAxesPeetre is k a (fun z => ‖g z‖ₑ)) x := by
      unfold torusAxisPeetre
      rw [ENNReal.mul_iSup]
      apply iSup_mono
      intro y
      rw [← mul_assoc]
      exact mul_le_mul_left (ih (List.nodup_cons.mp hi).2 (fun l hl => hg l (List.mem_cons_of_mem _ hl)) _) _
    exact hs.trans ((mul_le_mul_right hh _).trans_eq (by simp [C, torusAxesPeetre, mul_assoc]))

end SparseGridCertificate
