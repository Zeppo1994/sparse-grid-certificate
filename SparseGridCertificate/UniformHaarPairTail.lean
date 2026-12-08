import SparseGridCertificate.UniformHaarReconstruction

open scoped ENNReal TorusHaar Classical

namespace SparseGridCertificate

private def haarTableLevelEquiv {d : ℕ} (v : Fin d → ℕ) :
    (∀ i, Fin (v i + 1)) ≃ tensorHaarLevelsBelow v where
  toFun u := ⟨fun i => (u i).val, mem_tensorHaarLevelsBelow.mpr
    (fun i => Nat.le_of_lt_succ (u i).isLt)⟩
  invFun u i := ⟨u.val i, Nat.lt_succ_of_le ((mem_tensorHaarLevelsBelow.mp u.property) i)⟩
  left_inv u := by funext i; rfl
  right_inv u := by apply Subtype.ext; rfl

/-- The actual pairs of a Haar level and a discarded sampling level. -/
abbrev TensorHaarTailPair (d N : ℕ) :=
  Σ v : {v : Fin d → ℕ // N < ∑ i, v i}, ∀ i, Fin (v.val i + 1)

def TensorHaarTailPair.toPair {d N : ℕ} (w : TensorHaarTailPair d N) : TensorHaarPair d :=
  ⟨w.1.val, w.2⟩

private theorem TensorHaarTailPair.toPair_injective {d N : ℕ} :
    Function.Injective (TensorHaarTailPair.toPair (d := d) (N := N)) := by
  rintro ⟨v, u⟩ ⟨w, z⟩ h
  have hv : v = w := Subtype.ext (congrArg Sigma.fst h)
  subst w
  have hz : u = z := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  subst z
  rfl

/-- The exact sparse-grid residual as a sum over all individual discarded
Haar pairs. The regrouping is justified by absolute summability. -/
theorem tensorSparseResidual_eq_dependentHaarPairTail {d : ℕ} {p r : ℝ} (hp : 0 < p) (hr : p⁻¹ < r)
    (f : C(UnitAddTorus (Fin d), ℂ))
    (hf : trigSquareNorm p r (fun k => coordinateSamplingPieceList (List.finRange d) k f) ≠ ∞)
    (N : ℕ) (x : UnitAddTorus (Fin d)) :
    f x - tensorSparseInterpolant d N f x =
      ∑' w : TensorHaarTailPair d N, tensorSamplingHaarTableComponent w.toPair f x := by
  have hnorm := (summable_norm_tensorSamplingHaarTableComponent hp hr f hf x).comp_injective
    (TensorHaarTailPair.toPair_injective (d := d) (N := N))
  have hs : Summable (fun w : TensorHaarTailPair d N => tensorSamplingHaarTableComponent w.toPair f x) :=
    Summable.of_norm hnorm
  have hrow (v : {v : Fin d → ℕ // N < ∑ i, v i}) :
      (∑' u : ∀ i, Fin (v.val i + 1), tensorSamplingHaarTableComponent
          (TensorHaarTailPair.toPair (⟨v, u⟩ : TensorHaarTailPair d N)) f x) =
        ∑ u ∈ tensorHaarLevelsBelow v.val,
          tensorHaarTableComponent u v.val (tensorSamplingPieceTable v.val f) x := by
    rw [tsum_fintype]
    calc
      _ = ∑ u : tensorHaarLevelsBelow v.val,
          tensorHaarTableComponent u.val v.val (tensorSamplingPieceTable v.val f) x :=
        (haarTableLevelEquiv v.val).sum_comp (fun u =>
          tensorHaarTableComponent u.val v.val (tensorSamplingPieceTable v.val f) x)
      _ = _ := Finset.sum_coe_sort (tensorHaarLevelsBelow v.val)
        (fun u : Fin d → ℕ => tensorHaarTableComponent u v.val (tensorSamplingPieceTable v.val f) x)
  rw [hs.tsum_sigma]
  simp_rw [hrow]
  exact tensorSparseResidual_eq_tensorHaarPairTail hp hr f hf N x

end SparseGridCertificate
