import SparseGridCertificate.BlockStencils
import SparseGridCertificate.SamplingTensor

namespace SparseGridCertificate

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Apply a stencil endpoint in one coordinate: zero, a dyadic interpolant,
or the identity endpoint. -/
def endpointInterpolantAt {d : ℕ} (i : Fin d) :
    InterpolationEndpoint → (UnitAddTorus (Fin d) → ℂ) → UnitAddTorus (Fin d) → ℂ
  | .zero, _ => 0
  | .level l, f => coordinateInterpolant i l f
  | .infinity, f => f

/-- Apply endpoint interpolants in a finite ordered list of coordinates. -/
def endpointInterpolantList {d : ℕ} (is : List (Fin d))
    (endpoints : Fin d → InterpolationEndpoint)
    (f : UnitAddTorus (Fin d) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  is.foldr (fun i g => endpointInterpolantAt i (endpoints i) g) f

def endpointNodeValue (endpoint : InterpolationEndpoint) (x : UnitAddCircle) : UnitAddCircle :=
  (endpoint.node x).getD x

def endpointListNode {d : ℕ} (is : List (Fin d))
    (endpoints : Fin d → InterpolationEndpoint) (x : UnitAddTorus (Fin d)) :
    UnitAddTorus (Fin d) :=
  fun i => if i ∈ is then endpointNodeValue (endpoints i) (x i) else x i

/-- Endpoint operators evaluate by replacing the listed coordinates by their
endpoint nodes, and vanish if a listed endpoint is zero. -/
theorem endpointInterpolantList_apply {d : ℕ} (is : List (Fin d))
    (hnodup : is.Nodup) (endpoints : Fin d → InterpolationEndpoint)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    endpointInterpolantList is endpoints f x =
      if ∀ i ∈ is, (endpoints i).node (x i) ≠ none then
        f (endpointListNode is endpoints x) else 0 := by
  classical
  revert x
  induction is with
  | nil =>
      intro x
      have hnode : endpointListNode [] endpoints x = x := by
        funext k
        simp [endpointListNode]
      simp [endpointInterpolantList, hnode]
  | cons i is ih =>
      intro x
      simp only [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hine, htailnodup⟩
      cases he : endpoints i with
      | zero =>
          simp [endpointInterpolantList, endpointInterpolantAt, endpointListNode,
            InterpolationEndpoint.node, he]
      | level l =>
          let x' := Function.update x i (dyadicLeftEndpoint l (x i))
          have htailCond :
              (∀ k ∈ is, (endpoints k).node (x' k) ≠ none) ↔
                ∀ k ∈ is, (endpoints k).node (x k) ≠ none := by
            constructor <;> intro h k hk
            · have hki : k ≠ i := by
                intro hki
                subst k
                exact hine hk
              simpa [x', Function.update_of_ne hki] using h k hk
            · have hki : k ≠ i := by
                intro hki
                subst k
                exact hine hk
              simpa [x', Function.update_of_ne hki] using h k hk
          have hnode : endpointListNode (i :: is) endpoints x =
              endpointListNode is endpoints x' := by
            funext k
            by_cases hki : k = i
            · subst k
              simp [endpointNodeValue, endpointListNode, hine, he, x',
                InterpolationEndpoint.node]
            · have hmem : (k ∈ i :: is) ↔ k ∈ is := by simp [hki]
              simp [endpointListNode, hmem, hki, x',
                Function.update_of_ne hki, he, InterpolationEndpoint.node]
          simp only [endpointInterpolantList, List.foldr_cons,
            endpointInterpolantAt, he, coordinateInterpolant]
          change endpointInterpolantList is endpoints f x' = _
          rw [ih htailnodup x']
          have hAll : (∀ k ∈ i :: is, (endpoints k).node (x k) ≠ none) ↔
              ∀ k ∈ is, (endpoints k).node (x k) ≠ none := by
            simp [List.mem_cons, he, InterpolationEndpoint.node, hine]
          by_cases htail : ∀ k ∈ is, (endpoints k).node (x k) ≠ none
          · rw [if_pos (htailCond.mpr htail), if_pos (hAll.mpr htail), hnode]
          · rw [if_neg (mt htailCond.mp htail), if_neg (mt hAll.mp htail)]
      | infinity =>
          have hnode : endpointListNode (i :: is) endpoints x =
              endpointListNode is endpoints x := by
            funext k
            by_cases hki : k = i
            · subst k
              simp [endpointNodeValue, endpointListNode, hine, he,
                InterpolationEndpoint.node]
            · have hmem : (k ∈ i :: is) ↔ k ∈ is := by simp [hki]
              simp [endpointListNode, hmem, hki, he, InterpolationEndpoint.node]
          simp only [endpointInterpolantList, List.foldr_cons,
            endpointInterpolantAt, he]
          change endpointInterpolantList is endpoints f x = _
          rw [ih htailnodup x, hnode]
          have hAll : (∀ k ∈ i :: is, (endpoints k).node (x k) ≠ none) ↔
              ∀ k ∈ is, (endpoints k).node (x k) ≠ none := by
            simp [List.mem_cons, he, InterpolationEndpoint.node, hine]
          by_cases htail : ∀ k ∈ is, (endpoints k).node (x k) ≠ none
          · rw [if_pos htail, if_pos (hAll.mpr htail)]
          · rw [if_neg htail, if_neg (mt hAll.mp htail)]

private theorem samplingPiece_zero {d : ℕ} (i : Fin d) (j : ℕ) :
    coordinateSamplingPiece i j (0 : UnitAddTorus (Fin d) → ℂ) = 0 := by
  funext x
  cases j <;> simp [coordinateSamplingPiece, coordinateInterpolant]

private theorem endpointInterpolantAt_filter_piece {d : ℕ} (i : Fin d)
    (endpoint : InterpolationEndpoint) (j : ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    endpointInterpolantAt i endpoint (coordinateSamplingPiece i j f) =
      if endpoint.Passes j then coordinateSamplingPiece i j f else 0 := by
  classical
  cases endpoint with
  | zero => simp [endpointInterpolantAt, InterpolationEndpoint.Passes]
  | level l =>
      by_cases h : j ≤ l
      · simp [endpointInterpolantAt, InterpolationEndpoint.Passes, h,
          coordinateInterpolant_samplingPiece, h]
      · simp [endpointInterpolantAt, InterpolationEndpoint.Passes, h,
          coordinateInterpolant_samplingPiece, h]
  | infinity => simp [endpointInterpolantAt, InterpolationEndpoint.Passes]

private theorem endpointInterpolantAt_commute_samplingPiece {d : ℕ}
    (i i' : Fin d) (hii : i ≠ i') (endpoint : InterpolationEndpoint)
    (j : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    endpointInterpolantAt i' endpoint (coordinateSamplingPiece i j f) =
      coordinateSamplingPiece i j (endpointInterpolantAt i' endpoint f) := by
  cases endpoint with
  | zero => simp [endpointInterpolantAt, samplingPiece_zero]
  | level l => exact coordinateInterpolant_commute_samplingPiece i' i hii.symm l j f
  | infinity => rfl

/-- Endpoint interpolation off an axis commutes through its sampling piece. -/
theorem endpointInterpolantList_commute_samplingPiece {d : ℕ}
    (is : List (Fin d)) (endpoints : Fin d → InterpolationEndpoint) (i : Fin d)
    (hi : ∀ k ∈ is, k ≠ i) (j : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    endpointInterpolantList is endpoints (coordinateSamplingPiece i j f) =
      coordinateSamplingPiece i j (endpointInterpolantList is endpoints f) := by
  induction is with
  | nil => rfl
  | cons k ks ih =>
      have hki : k ≠ i := hi k (by simp)
      have htail : ∀ t ∈ ks, t ≠ i := by
        intro t ht
        exact hi t (by simp [ht])
      change endpointInterpolantAt k (endpoints k)
        (endpointInterpolantList ks endpoints (coordinateSamplingPiece i j f)) = _
      rw [ih htail]
      exact endpointInterpolantAt_commute_samplingPiece i k hki.symm (endpoints k) j
        (endpointInterpolantList ks endpoints f)

/-- A product of endpoint filters keeps a tensor sampling piece exactly when
every coordinate passes its endpoint. -/
theorem endpointInterpolantList_filter_coordinateSamplingPieceList
    {d : ℕ} (is : List (Fin d)) (hnodup : is.Nodup)
    (endpoints : Fin d → InterpolationEndpoint) (source : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    endpointInterpolantList is endpoints
        (coordinateSamplingPieceList is source f) =
      if ∀ i ∈ is, (endpoints i).Passes (source i) then
        coordinateSamplingPieceList is source f else 0 := by
  classical
  induction is with
  | nil => simp [endpointInterpolantList, coordinateSamplingPieceList]
  | cons i is ih =>
      simp only [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hine, htailnodup⟩
      have hcomm : ∀ k ∈ is, k ≠ i := by
        intro k hk hki
        subst k
        exact hine hk
      change endpointInterpolantAt i (endpoints i)
        (endpointInterpolantList is endpoints
          (coordinateSamplingPiece i (source i)
            (coordinateSamplingPieceList is source f))) = _
      rw [show endpointInterpolantList is endpoints
          (coordinateSamplingPiece i (source i)
            (coordinateSamplingPieceList is source f)) =
          coordinateSamplingPiece i (source i)
            (endpointInterpolantList is endpoints
              (coordinateSamplingPieceList is source f)) by
        exact endpointInterpolantList_commute_samplingPiece is endpoints i hcomm
          (source i) (coordinateSamplingPieceList is source f)]
      rw [endpointInterpolantAt_filter_piece]
      by_cases hi : (endpoints i).Passes (source i)
      · rw [if_pos hi, ih htailnodup]
        by_cases htail : ∀ k ∈ is, (endpoints k).Passes (source k)
        · have hall : ∀ k ∈ i :: is, (endpoints k).Passes (source k) := by
            intro k hk
            simp only [List.mem_cons] at hk
            rcases hk with hki | hk
            · simpa [hki] using hi
            · exact htail k hk
          rw [if_pos htail, if_pos hall]
          rfl
        · rw [if_neg htail, if_neg (by
            intro hall
            exact htail (by
              intro k hk
              exact hall k (by simp [hk])))]
          simp [samplingPiece_zero]
      · rw [if_neg hi]
        have hnot : ¬ (∀ k ∈ i :: is, (endpoints k).Passes (source k)) := by
          intro hall
          exact hi (hall i (by simp))
        rw [if_neg hnot]

/-- One signed stencil term is endpoint interpolation in the corresponding
coordinates. -/
theorem endpointInterpolantList_eq_stencilNode {d : ℕ} (N : ℕ)
    (block : WhitneyBlock d) (mask : Fin d → Bool)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    endpointInterpolantList (List.finRange d)
        (fun i => block.stencilEndpoint N mask i) f x =
      (block.stencilNode N mask x).elim 0 f := by
  classical
  let endpoints := fun i : Fin d => block.stencilEndpoint N mask i
  rw [endpointInterpolantList_apply (List.finRange d) (List.nodup_finRange d)
    endpoints f x]
  have hnode : endpointListNode (List.finRange d) endpoints x =
      (fun i => ((endpoints i).node (x i)).getD (x i)) := by
    funext i
    have hi : i ∈ List.finRange d := by simp
    simp [endpointListNode, endpointNodeValue, hi]
  have hAll : (∀ i ∈ List.finRange d, (endpoints i).node (x i) ≠ none) ↔
      ∀ i, (endpoints i).node (x i) ≠ none := by
    simp
  rw [hnode]
  by_cases h : ∀ i, (endpoints i).node (x i) ≠ none
  · rw [if_pos (hAll.mpr h)]
    simp [WhitneyBlock.stencilNode, endpoints, h]
  · rw [if_neg (mt hAll.mp h)]
    simp [WhitneyBlock.stencilNode, endpoints, h]

/-- Applying the block stencil to a tensor sampling piece is the finite sum of
its endpoint-pass contributions. -/
theorem samplingBoxFilter_eq_filteredTensorPieces {d : ℕ} (N : ℕ)
    (block : WhitneyBlock d) (source : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    samplingBoxFilter N block (coordinateSamplingPieceList (List.finRange d) source f) x =
      ∑ mask : Fin d → Bool, stencilSign mask *
        (if ∀ i, (block.stencilEndpoint N mask i).Passes (source i) then
          coordinateSamplingPieceList (List.finRange d) source f x else 0) := by
  classical
  unfold samplingBoxFilter
  apply Finset.sum_congr rfl
  intro mask hmask
  rw [← endpointInterpolantList_eq_stencilNode N block mask
    (coordinateSamplingPieceList (List.finRange d) source f) x]
  have hfilter := endpointInterpolantList_filter_coordinateSamplingPieceList
    (List.finRange d) (List.nodup_finRange d)
    (fun i => block.stencilEndpoint N mask i) source f
  have hcond : (∀ i ∈ List.finRange d,
      (block.stencilEndpoint N mask i).Passes (source i)) ↔
      ∀ i, (block.stencilEndpoint N mask i).Passes (source i) := by
    simp
  rw [congrFun hfilter x]
  simp only [hcond]
  by_cases hh : ∀ i, (block.stencilEndpoint N mask i).Passes (source i)
  · simp [hh]
  · simp [hh]

private theorem stencilSign_eq_prod {d : ℕ} (mask : Fin d → Bool) :
    stencilSign mask = ∏ i, if mask i then (-1 : ℂ) else 1 := by
  classical
  unfold stencilSign
  let p : Fin d → Prop := fun i => mask i = true
  calc
    (-1 : ℂ) ^ (Finset.univ.filter p).card =
        ∏ i ∈ Finset.univ with p i, (-1 : ℂ) := by simp
    _ = ∏ i, if mask i then (-1 : ℂ) else 1 := by
      rw [Finset.prod_filter]

private theorem boolMask_sum_factor {d : ℕ} (upper lower : Fin d → Prop) :
    (∑ mask : Fin d → Bool, stencilSign mask *
      (if ∀ i, if mask i then lower i else upper i then (1 : ℂ) else 0)) =
      (∏ i : Fin d,
        ((if upper i then (1 : ℂ) else 0) + (if lower i then -1 else 0))) := by
  classical
  let g : (i : Fin d) → Bool → ℂ := fun i b =>
    if (if b then lower i else upper i) then (if b then -1 else 1) else 0
  have hp : (Fintype.piFinset fun _ : Fin d => (Finset.univ : Finset Bool)) =
      (Finset.univ : Finset (Fin d → Bool)) := by
    ext m
    simp
  calc
    (∑ mask : Fin d → Bool, stencilSign mask *
        (if ∀ i, if mask i then lower i else upper i then (1 : ℂ) else 0)) =
      ∑ mask : Fin d → Bool, ∏ i, g i (mask i) := by
        apply Finset.sum_congr rfl
        intro mask hmask
        rw [stencilSign_eq_prod]
        rw [Fintype.prod_ite_zero]
        simp [g]
    _ = ∏ i, ∑ b ∈ (Finset.univ : Finset Bool), g i b := by
      rw [← hp, Finset.sum_prod_piFinset]
    _ = (∏ i : Fin d,
        ((if upper i then (1 : ℂ) else 0) + (if lower i then -1 else 0))) := by
      congr 1
      funext i
      simp [g, add_comm]

/-- The block stencil on a tensor sampling piece factors into its value and
the product of the one-coordinate endpoint differences. -/
theorem samplingBoxFilter_tensorSamplingPiece_factor {d : ℕ} (N : ℕ)
    (block : WhitneyBlock d) (source : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    samplingBoxFilter N block (coordinateSamplingPieceList (List.finRange d) source f) x =
      (∏ i : Fin d,
        ((if (block.upperEndpoint N i).Passes (source i) then (1 : ℂ) else 0) +
          (if (block.lowerEndpoint i).Passes (source i) then -1 else 0))) *
        coordinateSamplingPieceList (List.finRange d) source f x := by
  classical
  rw [samplingBoxFilter_eq_filteredTensorPieces]
  let upper : Fin d → Prop := fun i => (block.upperEndpoint N i).Passes (source i)
  let lower : Fin d → Prop := fun i => (block.lowerEndpoint i).Passes (source i)
  have hpass (mask : Fin d → Bool) :
      (∀ i, (block.stencilEndpoint N mask i).Passes (source i)) ↔
        ∀ i, if mask i then lower i else upper i := by
    constructor
    · intro h i
      cases hm : mask i <;>
        simpa [lower, upper, WhitneyBlock.stencilEndpoint, hm] using h i
    · intro h i
      cases hm : mask i <;>
        simpa [lower, upper, WhitneyBlock.stencilEndpoint, hm] using h i
  have hsum : (∑ mask : Fin d → Bool, stencilSign mask *
      (if ∀ i, (block.stencilEndpoint N mask i).Passes (source i) then
        (1 : ℂ) else 0)) =
      (∏ i : Fin d, ((if upper i then (1 : ℂ) else 0) +
        (if lower i then -1 else 0))) := by
    simpa only [hpass] using (boolMask_sum_factor upper lower)
  rw [show (∑ mask : Fin d → Bool, stencilSign mask *
      (if ∀ i, (block.stencilEndpoint N mask i).Passes (source i) then
        coordinateSamplingPieceList (List.finRange d) source f x else 0)) =
      (∑ mask : Fin d → Bool, stencilSign mask *
        (if ∀ i, (block.stencilEndpoint N mask i).Passes (source i) then
          (1 : ℂ) else 0)) * coordinateSamplingPieceList (List.finRange d) source f x by
    change (∑ mask ∈ (Finset.univ : Finset (Fin d → Bool)),
        stencilSign mask *
          (if ∀ i, (block.stencilEndpoint N mask i).Passes (source i) then
            coordinateSamplingPieceList (List.finRange d) source f x else 0)) = _
    calc
      _ = ∑ mask ∈ (Finset.univ : Finset (Fin d → Bool)),
          (stencilSign mask *
            (if ∀ i, (block.stencilEndpoint N mask i).Passes (source i) then
              (1 : ℂ) else 0)) * coordinateSamplingPieceList (List.finRange d) source f x := by
        apply Finset.sum_congr rfl
        intro mask hmask
        by_cases h : ∀ i, (block.stencilEndpoint N mask i).Passes (source i) <;>
          simp [h]
      _ = _ := by rw [Finset.sum_mul]]
  rw [hsum]

private theorem beforeLevel_passes_iff_lt (s j : ℕ) :
    (beforeLevel s).Passes j ↔ j < s := by
  cases s <;> simp [beforeLevel, InterpolationEndpoint.Passes]

/-- The lower endpoint is always no higher than the upper endpoint, so a
lower endpoint pass forces an upper endpoint pass. -/
theorem WhitneyBlock.lowerEndpoint_pass_implies_upper {d N : ℕ}
    {block : WhitneyBlock d} (hv : block.Valid N) (i : Fin d) (v : ℕ)
    (hlower : (block.lowerEndpoint i).Passes v) :
    (block.upperEndpoint N i).Passes v := by
  by_cases hip : i = block.pivot
  · subst i
    have hstart : block.start ∈ pivotCutoffs d (block.cutoff N) block.minimumScale := hv.2.2
    have hinterval : InPivotInterval d (block.cutoff N) block.minimumScale
        block.start block.start := by
      refine ⟨hstart, le_rfl, ?_⟩
      intro s hs hle
      exact hle
    have hpass := (block.pivot_interval_iff_endpoints N block.start hstart).mp hinterval
    have hstartPass : (block.pivotUpperEndpoint N).Passes block.start := hpass.2
    have hlower' : (beforeLevel block.start).Passes v := by
      simpa [WhitneyBlock.lowerEndpoint] using hlower
    have hvlt : v < block.start := (beforeLevel_passes_iff_lt _ _).mp hlower'
    cases he : block.pivotUpperEndpoint N with
    | zero => simp [he, InterpolationEndpoint.Passes] at hstartPass
    | level l =>
        have hle : v ≤ l := (Nat.le_of_lt hvlt).trans (by
          simpa [he, InterpolationEndpoint.Passes] using hstartPass)
        simpa [WhitneyBlock.upperEndpoint, InterpolationEndpoint.Passes, he] using hle
    | infinity => simp [WhitneyBlock.upperEndpoint, he, InterpolationEndpoint.Passes]
  · let tile := block.tiles ⟨i, hip⟩
    have hleft : tile.rightIndex * tile.length ≤ tile.rightEnd := by
      unfold WhitneyTile.rightEnd
      have hlen : 0 < tile.length := by simp [WhitneyTile.length]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hvlt : v < tile.rightIndex * tile.length :=
      (beforeLevel_passes_iff_lt _ _).mp (by simpa [WhitneyBlock.lowerEndpoint, hip, tile] using hlower)
    have hupper : v ≤ tile.rightEnd := (Nat.le_of_lt hvlt).trans hleft
    simpa [WhitneyBlock.upperEndpoint, hip, tile, InterpolationEndpoint.Passes] using hupper

/-- Under block validity, the tensor stencil is exactly the tensor sampling
piece on the product of its coordinate intervals, and vanishes elsewhere. -/
theorem samplingBoxFilter_tensorSamplingPiece_eq_interval {d : ℕ} (N : ℕ)
    {block : WhitneyBlock d} (hv : block.Valid N) (source : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    samplingBoxFilter N block (coordinateSamplingPieceList (List.finRange d) source f) x =
      (if ∀ i, (block.upperEndpoint N i).Passes (source i) ∧
          ¬ (block.lowerEndpoint i).Passes (source i) then (1 : ℂ) else 0) *
        coordinateSamplingPieceList (List.finRange d) source f x := by
  rw [samplingBoxFilter_tensorSamplingPiece_factor]
  have hfactor (i : Fin d) :
      (if (block.upperEndpoint N i).Passes (source i) then (1 : ℂ) else 0) +
        (if (block.lowerEndpoint i).Passes (source i) then -1 else 0) =
      if (block.upperEndpoint N i).Passes (source i) ∧
          ¬ (block.lowerEndpoint i).Passes (source i) then 1 else 0 := by
    by_cases hu : (block.upperEndpoint N i).Passes (source i)
    · by_cases hl : (block.lowerEndpoint i).Passes (source i)
      · simp [hu, hl]
      · simp [hu, hl]
    · have hl : ¬ (block.lowerEndpoint i).Passes (source i) := by
        intro h
        exact hu (WhitneyBlock.lowerEndpoint_pass_implies_upper hv i _ h)
      simp [hu, hl]
  simp_rw [hfactor]
  rw [Fintype.prod_boole]
  by_cases h : ∀ i, (block.upperEndpoint N i).Passes (source i) ∧
      ¬ (block.lowerEndpoint i).Passes (source i)
  · simp [h]
  · simp [h]

/-- The source levels selected by a valid block: a pivot cutoff interval in
the pivot coordinate and the tile's right interval in every other coordinate. -/
def WhitneyBlock.SamplingBoxInterval {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (source : Fin d → ℕ) : Prop :=
  InPivotInterval d (block.cutoff N) block.minimumScale block.start (source block.pivot) ∧
    ∀ i : OtherCoordinate block.pivot,
      (block.tiles i).rightIndex * (block.tiles i).length ≤ source i ∧
        source i ≤ (block.tiles i).rightEnd

/-- Endpoint pass and fail conditions are precisely the block's coordinate
sampling intervals. -/
theorem WhitneyBlock.endpoint_interval_iff {d N : ℕ} {block : WhitneyBlock d}
    (hv : block.Valid N) (i : Fin d) (v : ℕ) :
    (block.upperEndpoint N i).Passes v ∧ ¬ (block.lowerEndpoint i).Passes v ↔
      if hi : i = block.pivot then
        InPivotInterval d (block.cutoff N) block.minimumScale block.start v
      else
        (block.tiles ⟨i, hi⟩).rightIndex * (block.tiles ⟨i, hi⟩).length ≤ v ∧
          v ≤ (block.tiles ⟨i, hi⟩).rightEnd := by
  by_cases hip : i = block.pivot
  · subst i
    have hstart : block.start ∈ pivotCutoffs d (block.cutoff N) block.minimumScale := hv.2.2
    rw [dif_pos rfl]
    simpa [and_comm, WhitneyBlock.upperEndpoint, WhitneyBlock.lowerEndpoint] using
      (block.pivot_interval_iff_endpoints N v hstart).symm
  · let tile := block.tiles ⟨i, hip⟩
    rw [dif_neg hip]
    constructor
    · rintro ⟨hupper, hlower⟩
      have hleft : tile.rightIndex * tile.length ≤ v := by
        apply (beforeLevel_not_passes (tile.rightIndex * tile.length) v).mp
        simpa [WhitneyBlock.lowerEndpoint, hip, tile] using hlower
      have hright : v ≤ tile.rightEnd := by
        simpa [WhitneyBlock.upperEndpoint, hip, tile, InterpolationEndpoint.Passes] using hupper
      exact ⟨hleft, hright⟩
    · intro h
      rcases h with ⟨hleft, hright⟩
      constructor
      · simpa [WhitneyBlock.upperEndpoint, hip, tile, InterpolationEndpoint.Passes] using hright
      · have hnot : ¬ (beforeLevel (tile.rightIndex * tile.length)).Passes v :=
          (beforeLevel_not_passes (tile.rightIndex * tile.length) v).mpr hleft
        simpa [WhitneyBlock.lowerEndpoint, hip, tile] using hnot

/-- The exact endpoint condition in the stencil theorem is the block sampling
interval for the whole source multi-index. -/
theorem WhitneyBlock.all_endpoint_intervals_iff {d N : ℕ} {block : WhitneyBlock d}
    (hv : block.Valid N) (source : Fin d → ℕ) :
    (∀ i, (block.upperEndpoint N i).Passes (source i) ∧
      ¬ (block.lowerEndpoint i).Passes (source i)) ↔
      block.SamplingBoxInterval N source := by
  constructor
  · intro h
    constructor
    · have hp := (block.endpoint_interval_iff hv block.pivot (source block.pivot)).mp
        (h block.pivot)
      simpa using hp
    · intro i
      have hi := (block.endpoint_interval_iff hv i (source i)).mp (h i)
      simpa [dif_neg i.property] using hi
  · rintro ⟨hpivot, hother⟩ i
    by_cases hip : i = block.pivot
    · subst i
      have hiff := block.endpoint_interval_iff hv block.pivot (source block.pivot)
      have hiff' : (block.upperEndpoint N block.pivot).Passes (source block.pivot) ∧
          ¬ (block.lowerEndpoint block.pivot).Passes (source block.pivot) ↔
          InPivotInterval d (block.cutoff N) block.minimumScale block.start
            (source block.pivot) := by simpa using hiff
      exact hiff'.mpr hpivot
    · have h := hother ⟨i, hip⟩
      have hiff := block.endpoint_interval_iff hv i (source i)
      simp only [dif_neg hip] at hiff
      exact hiff.mpr h

/-- The block filter applied to one tensor sampling piece is its exact
sampling-box indicator. -/
theorem samplingBoxFilter_tensorSamplingPiece_eq_samplingBoxInterval {d : ℕ}
    (N : ℕ) {block : WhitneyBlock d} (hv : block.Valid N) (source : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    samplingBoxFilter N block (coordinateSamplingPieceList (List.finRange d) source f) x =
      (if block.SamplingBoxInterval N source then (1 : ℂ) else 0) *
        coordinateSamplingPieceList (List.finRange d) source f x := by
  rw [samplingBoxFilter_tensorSamplingPiece_eq_interval N hv]
  have hiff := block.all_endpoint_intervals_iff hv source
  have hcond : (∀ i, (block.upperEndpoint N i).Passes (source i) ∧
      ¬ (block.lowerEndpoint i).Passes (source i)) =
      block.SamplingBoxInterval N source := propext hiff
  simp only [hcond]

/-- The block filter commutes with finite sums. -/
theorem samplingBoxFilter_zero {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (x : UnitAddTorus (Fin d)) :
    samplingBoxFilter N block (0 : UnitAddTorus (Fin d) → ℂ) x = 0 := by
  unfold samplingBoxFilter
  apply Finset.sum_eq_zero
  intro mask hmask
  cases h : block.stencilNode N mask x <;> simp [h]

/-- The block filter commutes with finite sums. -/
theorem samplingBoxFilter_sum {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    {α : Type*} (s : Finset α) (g : α → UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    samplingBoxFilter N block (∑ a ∈ s, g a) x =
      ∑ a ∈ s, samplingBoxFilter N block (g a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [samplingBoxFilter_zero]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [samplingBoxFilter_add, ih]

/-- The block filter is complex-linear, hence preserves subtraction. -/
theorem samplingBoxFilter_sub {d : ℕ} (N : ℕ) (block : WhitneyBlock d)
    (f g : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    samplingBoxFilter N block (f - g) x =
      samplingBoxFilter N block f x - samplingBoxFilter N block g x := by
  have hneg : -g = (-1 : ℂ) • g := by
    funext y
    simp
  rw [sub_eq_add_neg, hneg, samplingBoxFilter_add, samplingBoxFilter_smul]
  ring

/-- For a finite tensor-piece partial sum, filtering the residual after sparse
truncation retains exactly the block pieces above total level `N`. -/
theorem samplingBoxFilter_tensorPiecePartialSum_residual {d N : ℕ}
    {block : WhitneyBlock d} (hv : block.Valid N)
    (sources : Finset (Fin d → ℕ)) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    samplingBoxFilter N block
        ((∑ source ∈ sources, coordinateSamplingPieceList (List.finRange d) source f) -
          tensorSparseInterpolant d N
            (∑ source ∈ sources, coordinateSamplingPieceList (List.finRange d) source f)) x =
      ∑ source ∈ sources,
        if block.SamplingBoxInterval N source ∧ N < ∑ i, source i then
          coordinateSamplingPieceList (List.finRange d) source f x else 0 := by
  classical
  rw [samplingBoxFilter_sub]
  have hsumUpper : samplingBoxFilter N block
      (∑ source ∈ sources, coordinateSamplingPieceList (List.finRange d) source f) x =
      ∑ source ∈ sources,
        if block.SamplingBoxInterval N source then
          coordinateSamplingPieceList (List.finRange d) source f x else 0 := by
    rw [samplingBoxFilter_sum]
    apply Finset.sum_congr rfl
    intro source hsource
    rw [samplingBoxFilter_tensorSamplingPiece_eq_samplingBoxInterval N hv]
    by_cases h : block.SamplingBoxInterval N source <;> simp [h]
  have hsumSparse : samplingBoxFilter N block
      (tensorSparseInterpolant d N
        (∑ source ∈ sources, coordinateSamplingPieceList (List.finRange d) source f)) x =
      ∑ source ∈ sources,
        if block.SamplingBoxInterval N source ∧ ∑ i, source i ≤ N then
          coordinateSamplingPieceList (List.finRange d) source f x else 0 := by
    rw [tensorSparseInterpolant_filter_partialSum, samplingBoxFilter_sum]
    apply Finset.sum_congr rfl
    intro source hsource
    by_cases hlevel : ∑ i, source i ≤ N
    · rw [if_pos hlevel, samplingBoxFilter_tensorSamplingPiece_eq_samplingBoxInterval N hv]
      by_cases hbox : block.SamplingBoxInterval N source <;> simp [hbox, hlevel]
    · rw [if_neg hlevel]
      simp [samplingBoxFilter_zero, hlevel]
  rw [hsumUpper, hsumSparse, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro source hsource
  by_cases hbox : block.SamplingBoxInterval N source
  · by_cases hlevel : ∑ i, source i ≤ N
    · simp [hbox, hlevel]
    · have hhigh : N < ∑ i, source i := by omega
      simp [hbox, hlevel, hhigh]
  · simp [hbox]

end

end SparseGridCertificate
