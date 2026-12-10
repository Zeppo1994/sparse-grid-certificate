import SparseGridCertificate.BlockResolution
import SparseGridCertificate.Sampling

namespace SparseGridCertificate

/-- An interpolation endpoint is a dyadic level, the identity at infinity,
or the zero map at the artificial level `-1`. -/
inductive InterpolationEndpoint
  | zero
  | level (j : ℕ)
  | infinity
  deriving DecidableEq

noncomputable def InterpolationEndpoint.node (endpoint : InterpolationEndpoint) (x : UnitAddCircle) :
    Option UnitAddCircle :=
  match endpoint with
  | .zero => none
  | .level j => some (dyadicLeftEndpoint j x)
  | .infinity => some x

/-- The subtracted endpoint of an interval starting at the given level. -/
def beforeLevel : ℕ → InterpolationEndpoint
  | 0 => .zero
  | j + 1 => .level j

/-- The pivot sampling interval is a tail, so its upper endpoint is the identity. -/
def WhitneyBlock.upperEndpoint {d : ℕ} (_N : ℕ) (block : WhitneyBlock d)
    (i : Fin d) : InterpolationEndpoint :=
  if hi : i = block.pivot then .infinity else
    .level (block.tiles ⟨i, hi⟩).rightEnd

def WhitneyBlock.lowerEndpoint {d : ℕ} (block : WhitneyBlock d)
    (i : Fin d) : InterpolationEndpoint :=
  if hi : i = block.pivot then beforeLevel block.start else
    let tile := block.tiles ⟨i, hi⟩
    beforeLevel (tile.rightIndex * tile.length)

/-- The levels passed by an endpoint interpolation filter. -/
def InterpolationEndpoint.Passes (endpoint : InterpolationEndpoint) (j : ℕ) : Prop :=
  match endpoint with
  | .zero => False
  | .level l => j ≤ l
  | .infinity => True

theorem beforeLevel_not_passes (s j : ℕ) : ¬ (beforeLevel s).Passes j ↔ s ≤ j := by
  cases s <;> simp [beforeLevel, InterpolationEndpoint.Passes] <;> omega

/-- A Boolean mask chooses the subtracted endpoint in exactly the coordinates
where it is true. -/
def WhitneyBlock.stencilEndpoint {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (mask : Fin d → Bool) (i : Fin d) : InterpolationEndpoint :=
  if mask i then block.lowerEndpoint i else block.upperEndpoint N i

noncomputable def WhitneyBlock.stencilNode {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (mask : Fin d → Bool) (x : UnitAddTorus (Fin d)) : Option (UnitAddTorus (Fin d)) :=
  if ∀ i, (block.stencilEndpoint N mask i).node (x i) ≠ none then
    some (fun i => ((block.stencilEndpoint N mask i).node (x i)).getD (x i))
  else none

def stencilSign {d : ℕ} (mask : Fin d → Bool) : ℂ :=
  (-1 : ℂ) ^ (Finset.univ.filter (fun i => mask i)).card

/-- The tensor product of endpoint differences in equation (QV), written as
the finite stencil used to evaluate a block. -/
noncomputable def samplingBoxFilter {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ mask : Fin d → Bool, stencilSign mask *
    (block.stencilNode N mask x).elim 0 f

/-- The finite set of actual sites used by the stencil at a single point. -/
noncomputable def stencilSites {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (x : UnitAddTorus (Fin d)) : Finset (UnitAddTorus (Fin d)) := by
  classical
  exact (Finset.univ : Finset (Fin d → Bool)).biUnion fun mask =>
    (block.stencilNode N mask x).toFinset

theorem stencilSites_card_le {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (x : UnitAddTorus (Fin d)) : (stencilSites N block x).card ≤ 2 ^ d := by
  classical
  unfold stencilSites
  calc
    _ ≤ ∑ mask : Fin d → Bool, ((block.stencilNode N mask x).toFinset).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _mask : Fin d → Bool, 1 := by
      exact Finset.sum_le_sum (fun mask _ => by cases block.stencilNode N mask x <;> simp)
    _ = _ := by simp [Fintype.card_bool]

theorem samplingBoxFilter_eq_of_eqOn_stencilSites {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    {f g : UnitAddTorus (Fin d) → ℂ} (x : UnitAddTorus (Fin d))
    (h : ∀ y ∈ stencilSites N block x, f y = g y) :
    samplingBoxFilter N block f x = samplingBoxFilter N block g x := by
  classical
  unfold samplingBoxFilter
  apply Finset.sum_congr rfl
  intro mask _
  cases hs : block.stencilNode N mask x with
  | none => simp [hs]
  | some y =>
    have hy : y ∈ stencilSites N block x := by
      exact Finset.mem_biUnion.mpr ⟨mask, Finset.mem_univ _, by simp [hs]⟩
    simp [hs, h y hy]

theorem samplingBoxFilter_add {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (f g : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    samplingBoxFilter N block (f + g) x =
      samplingBoxFilter N block f x + samplingBoxFilter N block g x := by
  unfold samplingBoxFilter
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro mask _
  cases block.stencilNode N mask x <;> simp [mul_add]

theorem samplingBoxFilter_smul {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (c : ℂ) (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    samplingBoxFilter N block (c • f) x = c * samplingBoxFilter N block f x := by
  unfold samplingBoxFilter
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mask _
  cases block.stencilNode N mask x <;> simp [mul_left_comm]

end SparseGridCertificate
