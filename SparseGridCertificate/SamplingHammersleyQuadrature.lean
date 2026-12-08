import SparseGridCertificate.SamplingHammersley
import SparseGridCertificate.HaarTableBox
import SparseGridCertificate.SamplingGeometry
import SparseGridCertificate.DyadicTablePower
import SparseGridCertificate.PlanarQuadratureSummation

namespace SparseGridCertificate

private def dyadicChildIndex (j a : ℕ) (parent : Fin (2 ^ j)) (child : Fin (2 ^ a)) :
    Fin (2 ^ (j + a)) :=
  ⟨parent.val * 2 ^ a + child.val, by
    calc
      parent.val * 2 ^ a + child.val < (parent.val + 1) * 2 ^ a := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left child.isLt _
      _ ≤ 2 ^ j * 2 ^ a := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt parent.isLt)
      _ = 2 ^ (j + a) := by rw [pow_add]⟩

private def binaryWordCodeFin (a : ℕ) (word : Fin a → Bool) : Fin (2 ^ a) :=
  ⟨binaryWordCode (List.ofFn word), by simpa using binaryWordCode_lt (List.ofFn word)⟩

private theorem binaryWordCodeFin_bijective (a : ℕ) :
    Function.Bijective (binaryWordCodeFin a) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro u v huv
    apply List.ofFn_injective
    exact binaryWordCode_injective (by simp) (congrArg Fin.val huv)
  · simp [binaryWordCodeFin, Fintype.card_fun]

private noncomputable def binaryWordCodeEquiv (a : ℕ) :
    (Fin a → Bool) ≃ Fin (2 ^ a) :=
  Equiv.ofBijective (binaryWordCodeFin a) (binaryWordCodeFin_bijective a)

/-- The source cell below a fixed parent, indexed by local binary labels. -/
private noncomputable def parentLocalDyadicPoint {a b : ℕ} (shape : Fin 2 → ℕ)
    (parent : DyadicIndex shape) (cell : BitIndex a b) : UnitAddTorus (Fin 2) :=
  fun i => if i = 0 then
    dyadicNode (shape 0 + a) (dyadicChildIndex (shape 0) a (parent 0)
      ⟨binaryWordCode (List.ofFn cell.1), by simpa using binaryWordCode_lt (List.ofFn cell.1)⟩)
  else
    dyadicNode (shape 1 + b) (dyadicChildIndex (shape 1) b (parent 1)
      ⟨binaryWordCode (List.ofFn cell.2), by simpa using binaryWordCode_lt (List.ofFn cell.2)⟩)

noncomputable def parentLocalDyadicIndex {a b : ℕ} (shape : Fin 2 → ℕ)
    (parent : DyadicIndex shape) (cell : BitIndex a b) :
    DyadicIndex (![shape 0 + a, shape 1 + b]) :=
  fun i => dyadicCellIndex (![shape 0 + a, shape 1 + b] i)
    (parentLocalDyadicPoint shape parent cell i)

theorem parentLocalDyadicIndex_zero {a b : ℕ} (shape : Fin 2 → ℕ)
    (parent : DyadicIndex shape) (cell : BitIndex a b) :
    (parentLocalDyadicIndex shape parent cell 0).val =
      (parent 0).val * 2 ^ a + binaryWordCode (List.ofFn cell.1) := by
  simp [parentLocalDyadicIndex, parentLocalDyadicPoint, dyadicChildIndex,
    dyadicCellIndex_node]

theorem parentLocalDyadicIndex_one {a b : ℕ} (shape : Fin 2 → ℕ)
    (parent : DyadicIndex shape) (cell : BitIndex a b) :
    (parentLocalDyadicIndex shape parent cell 1).val =
      (parent 1).val * 2 ^ b + binaryWordCode (List.ofFn cell.2) := by
  simp [parentLocalDyadicIndex, parentLocalDyadicPoint, dyadicChildIndex,
    dyadicCellIndex_node]

private noncomputable def parentLocalCellFilter {a b : ℕ} (shape : Fin 2 → ℕ)
    (parent : DyadicIndex shape) : Finset (DyadicIndex (![shape 0 + a, shape 1 + b])) :=
  (Finset.univ : Finset (DyadicIndex (![shape 0 + a, shape 1 + b]))).filter fun k =>
    ∀ i, dyadicCellIndex (shape i)
      (tensorDyadicNode (![shape 0 + a, shape 1 + b]) k i) =
        dyadicCellIndex (shape i) (tensorDyadicNode shape parent i)

private theorem parentLocalDyadicIndex_mem {a b : ℕ} (shape : Fin 2 → ℕ)
    (parent : DyadicIndex shape) (cell : BitIndex a b) :
    parentLocalDyadicIndex shape parent cell ∈ parentLocalCellFilter shape parent := by
  classical
  simp only [parentLocalCellFilter, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  fin_cases i
  · apply Fin.ext
    change dyadicCellNumber (shape 0)
        (dyadicNode (![shape 0 + a, shape 1 + b] 0) (parentLocalDyadicIndex shape parent cell 0)) =
      dyadicCellNumber (shape 0) (dyadicNode (shape 0) (parent 0))
    rw [dyadicCellNumber_node_coarsen (by simp), dyadicCellNumber_node_coarsen le_rfl]
    rw [show (![shape 0 + a, shape 1 + b] 0 - shape 0) = a by simp]
    rw [parentLocalDyadicIndex_zero]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by positivity)]
    rw [Nat.div_eq_of_lt (show binaryWordCode (List.ofFn cell.1) < 2 ^ a by
      simpa using binaryWordCode_lt (List.ofFn cell.1))]
    simp
  · apply Fin.ext
    change dyadicCellNumber (shape 1)
        (dyadicNode (![shape 0 + a, shape 1 + b] 1) (parentLocalDyadicIndex shape parent cell 1)) =
      dyadicCellNumber (shape 1) (dyadicNode (shape 1) (parent 1))
    rw [dyadicCellNumber_node_coarsen (by simp), dyadicCellNumber_node_coarsen le_rfl]
    rw [show (![shape 0 + a, shape 1 + b] 1 - shape 1) = b by simp]
    rw [parentLocalDyadicIndex_one]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by positivity)]
    rw [Nat.div_eq_of_lt (show binaryWordCode (List.ofFn cell.2) < 2 ^ b by
      simpa using binaryWordCode_lt (List.ofFn cell.2))]
    simp

private theorem parentLocalDyadicIndex_injective {a b : ℕ} (shape : Fin 2 → ℕ)
    (parent : DyadicIndex shape) :
    Function.Injective (parentLocalDyadicIndex shape parent : BitIndex a b →
      DyadicIndex (![shape 0 + a, shape 1 + b])) := by
  intro x y h
  have h0 := congrArg (fun k : DyadicIndex (![shape 0 + a, shape 1 + b]) => (k 0).val) h
  have h1 := congrArg (fun k : DyadicIndex (![shape 0 + a, shape 1 + b]) => (k 1).val) h
  rw [parentLocalDyadicIndex_zero, parentLocalDyadicIndex_zero] at h0
  rw [parentLocalDyadicIndex_one, parentLocalDyadicIndex_one] at h1
  have hc0 : binaryWordCode (List.ofFn x.1) = binaryWordCode (List.ofFn y.1) :=
    Nat.add_left_cancel h0
  have hc1 : binaryWordCode (List.ofFn x.2) = binaryWordCode (List.ofFn y.2) :=
    Nat.add_left_cancel h1
  have hx0 : x.1 = y.1 := by
    apply List.ofFn_injective
    exact binaryWordCode_injective (by simp) hc0
  have hx1 : x.2 = y.2 := by
    apply List.ofFn_injective
    exact binaryWordCode_injective (by simp) hc1
  exact Prod.ext hx0 hx1

private theorem parentLocalCellFilter_eq_image {a b : ℕ} (shape : Fin 2 → ℕ)
    (parent : DyadicIndex shape) :
    (Finset.univ.image (parentLocalDyadicIndex (a := a) (b := b) shape parent)) =
      parentLocalCellFilter (a := a) (b := b) shape parent := by
  classical
  ext k
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨cell, _, rfl⟩
    exact parentLocalDyadicIndex_mem shape parent cell
  · intro hk
    have hdiv0 : (k 0).val / 2 ^ a = (parent 0).val := by
      have h := congrArg Fin.val ((Finset.mem_filter.mp hk).2 0)
      change dyadicCellNumber (shape 0)
          (dyadicNode (![shape 0 + a, shape 1 + b] 0) (k 0)) =
        dyadicCellNumber (shape 0) (dyadicNode (shape 0) (parent 0)) at h
      rw [dyadicCellNumber_node_coarsen (by simp), dyadicCellNumber_node_coarsen le_rfl] at h
      simpa using h
    have hdiv1 : (k 1).val / 2 ^ b = (parent 1).val := by
      have h := congrArg Fin.val ((Finset.mem_filter.mp hk).2 1)
      change dyadicCellNumber (shape 1)
          (dyadicNode (![shape 0 + a, shape 1 + b] 1) (k 1)) =
        dyadicCellNumber (shape 1) (dyadicNode (shape 1) (parent 1)) at h
      rw [dyadicCellNumber_node_coarsen (by simp), dyadicCellNumber_node_coarsen le_rfl] at h
      simpa using h
    let c0 : Fin (2 ^ a) := ⟨(k 0).val % 2 ^ a, Nat.mod_lt _ (by positivity)⟩
    let c1 : Fin (2 ^ b) := ⟨(k 1).val % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
    let cell : BitIndex a b := ((binaryWordCodeEquiv a).symm c0,
      (binaryWordCodeEquiv b).symm c1)
    have hcode0 : binaryWordCode (List.ofFn ((binaryWordCodeEquiv a).symm c0)) = c0.val := by
      have h := congrArg Fin.val ((binaryWordCodeEquiv a).apply_symm_apply c0)
      change binaryWordCode (List.ofFn ((binaryWordCodeEquiv a).symm c0)) = c0.val at h
      exact h
    have hcode1 : binaryWordCode (List.ofFn ((binaryWordCodeEquiv b).symm c1)) = c1.val := by
      have h := congrArg Fin.val ((binaryWordCodeEquiv b).apply_symm_apply c1)
      change binaryWordCode (List.ofFn ((binaryWordCodeEquiv b).symm c1)) = c1.val at h
      exact h
    have hval0 : (parent 0).val * 2 ^ a + c0.val = (k 0).val := by
      dsimp [c0]
      rw [← hdiv0]
      rw [Nat.mul_comm, Nat.add_comm]
      exact Nat.mod_add_div (k 0).val (2 ^ a)
    have hval1 : (parent 1).val * 2 ^ b + c1.val = (k 1).val := by
      dsimp [c1]
      rw [← hdiv1]
      rw [Nat.mul_comm, Nat.add_comm]
      exact Nat.mod_add_div (k 1).val (2 ^ b)
    apply Finset.mem_image.mpr
    refine ⟨cell, Finset.mem_univ _, ?_⟩
    change parentLocalDyadicIndex shape parent cell = k
    funext i
    fin_cases i
    · apply Fin.ext
      change (parentLocalDyadicIndex shape parent cell 0).val = (k 0).val
      rw [parentLocalDyadicIndex_zero]
      change (parent 0).val * 2 ^ a +
        binaryWordCode (List.ofFn ((binaryWordCodeEquiv a).symm c0)) = (k 0).val
      rw [hcode0]
      exact hval0
    · apply Fin.ext
      change (parentLocalDyadicIndex shape parent cell 1).val = (k 1).val
      rw [parentLocalDyadicIndex_one]
      change (parent 1).val * 2 ^ b +
        binaryWordCode (List.ofFn ((binaryWordCodeEquiv b).symm c1)) = (k 1).val
      rw [hcode1]
      exact hval1

/-- The mean over the parent cell is the normalized sum over its local binary
descendants, with values read from the global fine dyadic table. -/
theorem averageDyadicTable_eq_parentLocalMean {a b : ℕ} (shape : Fin 2 → ℕ)
    (parent : DyadicIndex shape)
    (table : DyadicTable (![shape 0 + a, shape 1 + b])) :
    averageDyadicTable shape table (tensorDyadicNode shape parent) =
      ((2 : ℂ) ^ (a + b))⁻¹ *
        ∑ cell : BitIndex a b,
          table (parentLocalDyadicIndex shape parent cell) := by
  classical
  unfold averageDyadicTable
  change ((parentLocalCellFilter shape parent).card : ℂ)⁻¹ *
      ∑ k ∈ parentLocalCellFilter shape parent, table k = _
  rw [← parentLocalCellFilter_eq_image]
  have hinj := parentLocalDyadicIndex_injective (a := a) (b := b) shape parent
  rw [Finset.card_image_of_injective _ hinj, Finset.sum_image hinj.injOn]
  have hcard : Fintype.card (BitIndex a b) = 2 ^ (a + b) := by
    simp [Fintype.card_fun, pow_add]
  simp only [Finset.card_univ]
  rw [hcard]
  norm_num [Nat.cast_pow, Nat.cast_ofNat]

/-- The normalized local power mean of a fine dyadic table is the power mean
of its step function on the parent rectangle. -/
theorem parentLocalPowerMean_eq_dyadicCellPowerMean {a b : ℕ}
    (shape : Fin 2 → ℕ) (parent : DyadicIndex shape)
    (table : DyadicTable (![shape 0 + a, shape 1 + b])) {σ : ℝ} (hσ : 0 ≤ σ) :
    ((∑ cell : BitIndex a b,
        ‖table (parentLocalDyadicIndex shape parent cell)‖ ^ σ) /
        (2 : ℝ) ^ (a + b)) ^ σ⁻¹ =
      dyadicCellPowerMean shape (dyadicTableFunction table) σ
        (tensorDyadicNode shape parent) := by
  rw [dyadicCellPowerMean_dyadicTableFunction shape (by intro i; fin_cases i <;> simp)
    table hσ (tensorDyadicNode shape parent)]
  have hmean := averageDyadicTable_eq_parentLocalMean (a := a) (b := b)
    shape parent (fun k => Complex.ofReal (‖table k‖ ^ σ))
  have hreal : (averageDyadicTable shape
      (fun k => Complex.ofReal (‖table k‖ ^ σ)) (tensorDyadicNode shape parent)).re =
      (∑ cell : BitIndex a b,
        ‖table (parentLocalDyadicIndex shape parent cell)‖ ^ σ) /
        (2 : ℝ) ^ (a + b) := by
    rw [hmean]
    have hcoef : ((2 : ℂ) ^ (a + b))⁻¹ =
        Complex.ofReal (((2 : ℝ) ^ (a + b))⁻¹) := by
      push_cast
      simp [one_div, ← inv_pow]
    rw [hcoef, ← Complex.ofReal_sum]
    rw [← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
    field_simp
  calc
    _ = _ := rfl
    _ = _ := congrArg (fun z : ℝ => z ^ σ⁻¹) hreal.symm

/-- The cell power mean depends on a point only through its dyadic cell. -/
theorem dyadicCellPowerMean_eq_of_cellIndices {d : ℕ} (shape : Fin d → ℕ)
    (g : UnitAddTorus (Fin d) → ℂ) (σ : ℝ) (x y : UnitAddTorus (Fin d))
    (h : ∀ i, dyadicCellIndex (shape i) (x i) = dyadicCellIndex (shape i) (y i)) :
    dyadicCellPowerMean shape g σ x = dyadicCellPowerMean shape g σ y := by
  have hcell : Set.pi Set.univ (fun i =>
      torusDyadicCell (shape i) (dyadicCellIndex (shape i) (x i))) =
      Set.pi Set.univ (fun i =>
      torusDyadicCell (shape i) (dyadicCellIndex (shape i) (y i))) := by
    ext z
    simp [h]
  unfold dyadicCellPowerMean
  rw [hcell]


/-- Values of a tensor sampling piece on the fine dyadic descendants of one
parent rectangle, indexed by local binary cell labels. -/
noncomputable def parentHammersleyPieceTable {a b : ℕ} (shape : Fin 2 → ℕ)
    (parent : DyadicIndex shape) (f : UnitAddTorus (Fin 2) → ℂ) :
    BitIndex a b → ℂ := fun cell =>
      tensorSamplingPieceTable (![shape 0 + a, shape 1 + b]) f
        (parentLocalDyadicIndex shape parent cell)

/-- A placed Hammersley sample reads exactly the local table value labelled
by its fine-cell word. -/
theorem tensorSamplingPiece2_parentHammersley_eval {n a b : ℕ}
    (shape : Fin 2 → ℕ) (parent : DyadicIndex shape) (word : Fin n → Bool)
    (f : UnitAddTorus (Fin 2) → ℂ) :
    tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f
        (parentHammersleyPoint shape parent word) =
      parentHammersleyPieceTable shape parent f (hammersleyFineCell word a b) := by
  have hindex : ∀ i : Fin 2,
      dyadicCellIndex (![shape 0 + a, shape 1 + b] i)
          (parentHammersleyPoint shape parent word i) =
        dyadicCellIndex (![shape 0 + a, shape 1 + b] i)
          (parentLocalDyadicPoint shape parent (hammersleyFineCell word a b) i) := by
    intro i
    fin_cases i
    · apply Fin.ext
      have hmem := (parentHammersleyPoint_fineCell_iff word
        (hammersleyFineCell word a b).1 (hammersleyFineCell word a b).2).2 rfl
      have hlocal := (parentHammersleyPoint_cellNumber_iff_binaryCell
        shape parent word 0 a (hammersleyFineCell word a b).1).2 hmem.1
      change dyadicCellNumber (shape 0 + a) (parentHammersleyPoint shape parent word 0) = _
      rw [hlocal]
      simp [parentLocalDyadicPoint, dyadicChildIndex, dyadicCellIndex_node]
    · apply Fin.ext
      have hmem := (parentHammersleyPoint_fineCell_iff word
        (hammersleyFineCell word a b).1 (hammersleyFineCell word a b).2).2 rfl
      have hlocal := (parentHammersleyPoint_cellNumber_iff_binaryCell
        shape parent word 1 b (hammersleyFineCell word a b).2).2 hmem.2
      change dyadicCellNumber (shape 1 + b) (parentHammersleyPoint shape parent word 1) = _
      rw [hlocal]
      simp [parentLocalDyadicPoint, dyadicChildIndex, dyadicCellIndex_node]
  have hnode :
      tensorDyadicNode (![shape 0 + a, shape 1 + b])
        (parentLocalDyadicIndex shape parent (hammersleyFineCell word a b)) =
        parentLocalDyadicPoint shape parent (hammersleyFineCell word a b) := by
    funext i
    fin_cases i <;> simp [tensorDyadicNode, parentLocalDyadicIndex,
      parentLocalDyadicPoint, dyadicCellIndex_node]
  simpa [parentHammersleyPieceTable, tensorSamplingPieceTable,
    coordinateSamplingPieceList_fin2_eq_tensorSamplingPiece2, hnode] using
    (coordinateSamplingPieceList_eq_of_same_cellIndices
      (![shape 0 + a, shape 1 + b]) f _ _ hindex)

private theorem hammersleyAverageTable_eq_localCellSum {N n : ℕ}
    (block : WhitneyBlock 2) (hn : block.refinement N = n)
    (parent : DyadicIndex (block.shape N)) {a b : ℕ}
    (g : BitIndex a b → ℂ) (f : UnitAddTorus (Fin 2) → ℂ)
    (hEval : ∀ word : Fin n → Bool,
      f (parentHammersleyPoint (block.shape N) parent word) =
        g (hammersleyFineCell word a b)) :
    hammersleyAverageTable N block f parent =
      ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        ∑ word : Fin n → Bool, g (hammersleyFineCell word a b) := by
  unfold hammersleyAverageTable
  have hcoef : (2 : ℂ)⁻¹ ^ n = ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) := by
    push_cast
    rw [one_div, ← inv_pow]
  rw [hn, hcoef]
  congr 1
  exact Finset.sum_congr rfl fun word _ => hEval word

/-- The actual Hammersley average is the normalized sum over its local fine
cell labels whenever point evaluations factor through `hammersleyFineCell`. -/
theorem hammersleyAverageTable_eq_localCellSum_of_evaluation
    {N n : ℕ} (block : WhitneyBlock 2) (hn : block.refinement N = n)
    (parent : DyadicIndex (block.shape N)) {a b : ℕ}
    (g : BitIndex a b → ℂ) (f : UnitAddTorus (Fin 2) → ℂ)
    (hEval : ∀ word : Fin n → Bool,
      f (parentHammersleyPoint (block.shape N) parent word) =
        g (hammersleyFineCell word a b)) :
    hammersleyAverageTable N block f parent =
      ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        ∑ word : Fin n → Bool, g (hammersleyFineCell word a b) :=
  hammersleyAverageTable_eq_localCellSum block hn parent g f hEval

/-- The actual sample sum for a tensor sampling piece is the finite sum over
the local binary-cell table. -/
theorem hammersleyAverageTable_tensorSamplingPiece_eq_parentPieceTableSum
    {N n : ℕ} (block : WhitneyBlock 2) (hn : block.refinement N = n)
    (parent : DyadicIndex (block.shape N)) {a b : ℕ}
    (f : UnitAddTorus (Fin 2) → ℂ) :
    hammersleyAverageTable N block (tensorSamplingPiece2 (block.shape N 0 + a)
        (block.shape N 1 + b) f) parent =
      ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        ∑ word : Fin n → Bool,
          parentHammersleyPieceTable (block.shape N) parent f (hammersleyFineCell word a b) := by
  apply hammersleyAverageTable_eq_localCellSum_of_evaluation block hn parent
  intro word
  exact tensorSamplingPiece2_parentHammersley_eval (block.shape N) parent word f

/-- Uniform averaging over the local fine cells agrees with the Hammersley
sample average whenever the local binary resolution is within the net's digit
budget. -/
theorem sum_hammersleyFineCell_eq_card_smul {a c b : ℕ}
    (g : BitIndex a b → ℂ) :
    (∑ word : Fin (a + c + b) → Bool, g (hammersleyFineCell word a b)) =
      (2 ^ c : ℕ) • ∑ cell : BitIndex a b, g cell := by
  classical
  rw [← Fintype.sum_fiberwise' (hammersleyFineCell · a b) g, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro cell _
  obtain ⟨left, right⟩ := cell
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  let e : {word : Fin (a + c + b) → Bool // hammersleyFineCell word a b = (left, right)} ≃
      {word : Fin (a + c + b) → Bool //
        hammersleyPoint word ∈ binaryCell left ×ˢ binaryCell right} := {
    toFun := fun word => ⟨word.1, (hammersley_fine_cell_eq_of_mem word.1 left right).2 word.2⟩
    invFun := fun word => ⟨word.1, (hammersley_fine_cell_eq_of_mem word.1 left right).1 word.2⟩
    left_inv := by intro w; apply Subtype.ext; rfl
    right_inv := by intro w; apply Subtype.ext; rfl
  }
  rw [Nat.card_congr e, hammersley_geometric_cell_card (a := a) (c := c) (b := b)]

/-- Exact Hammersley averaging for a local table, expressed in normalized
finite-cell means. -/
theorem hammersleyAverageTable_eq_localCellMean
    {N a c b : ℕ} (block : WhitneyBlock 2)
    (hn : block.refinement N = a + c + b)
    (parent : DyadicIndex (block.shape N))
    (g : BitIndex a b → ℂ) (f : UnitAddTorus (Fin 2) → ℂ)
    (hEval : ∀ word : Fin (a + c + b) → Bool,
      f (parentHammersleyPoint (block.shape N) parent word) =
        g (hammersleyFineCell word a b)) :
    hammersleyAverageTable N block f parent =
      ((1 / (2 : ℝ) ^ (a + b) : ℝ) : ℂ) * ∑ cell, g cell := by
  rw [hammersleyAverageTable_eq_localCellSum block hn parent g f hEval]
  have hcoef : (1 / (2 : ℝ) ^ (a + c + b)) * (2 ^ c : ℝ) =
      1 / (2 : ℝ) ^ (a + b) := by
    rw [show a + c + b = (a + b) + c by omega, pow_add]
    field_simp
  rw [← Complex.real_smul, ← Complex.real_smul]
  rw [sum_hammersleyFineCell_eq_card_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ (2 ^ c) (∑ cell : BitIndex a b, g cell)]
  rw [smul_smul]
  have hpowcast : ((2 ^ c : ℕ) : ℝ) = (2 : ℝ) ^ c := by norm_cast
  rw [hpowcast, hcoef]

/-- Quantitative Hammersley error for an actual table average, assuming its
sample values are labelled by local fine cells. -/
theorem hammersleyAverageTable_error_bound_localCellMean
    {N n : ℕ} (block : WhitneyBlock 2) (hn : block.refinement N = n)
    (parent : DyadicIndex (block.shape N)) {a b : ℕ}
    (hgap : n < a + b) (g : BitIndex a b → ℂ) {σ : ℝ} (hσ : 1 ≤ σ)
    (f : UnitAddTorus (Fin 2) → ℂ)
    (hEval : ∀ word : Fin n → Bool,
      f (parentHammersleyPoint (block.shape N) parent word) =
        g (hammersleyFineCell word a b)) :
    ‖hammersleyAverageTable N block f parent -
        ((1 / (2 : ℝ) ^ (a + b) : ℝ) : ℂ) * ∑ cell, g cell‖ ≤
      2 * ((2 : ℝ) ^ (a + b - n)) ^ (1 / σ) *
        ((∑ cell, ‖g cell‖ ^ σ) / (2 : ℝ) ^ (a + b)) ^ (1 / σ) := by
  rw [hammersleyAverageTable_eq_localCellSum block hn parent g f hEval]
  rw [← Complex.real_smul, ← Complex.real_smul]
  exact hammersley_finer_quadrature_error_bound hgap g hσ

/-- Exact finite-cell mean formula for a tensor sampling piece evaluated on
the actual points placed in a Whitney parent. -/
theorem hammersleyAverageTable_tensorSamplingPiece_eq_localCellMean
    {N n : ℕ} (block : WhitneyBlock 2) (hn : block.refinement N = n)
    (parent : DyadicIndex (block.shape N)) {a c b : ℕ}
    (hres : n = a + c + b) (f : UnitAddTorus (Fin 2) → ℂ) :
    hammersleyAverageTable N block
        (tensorSamplingPiece2 (block.shape N 0 + a) (block.shape N 1 + b) f) parent =
      ((1 / (2 : ℝ) ^ (a + b) : ℝ) : ℂ) *
        ∑ cell : BitIndex a b,
          parentHammersleyPieceTable (block.shape N) parent f cell := by
  exact hammersleyAverageTable_eq_localCellMean block (hn.trans hres) parent
    (parentHammersleyPieceTable (block.shape N) parent f)
    (tensorSamplingPiece2 (block.shape N 0 + a) (block.shape N 1 + b) f)
    (fun word => tensorSamplingPiece2_parentHammersley_eval (block.shape N) parent word f)

/-- Below the Hammersley exactness level, the point average of a tensor
sampling piece is exactly its torus dyadic cell average on the parent. -/
theorem hammersleyAverageTable_tensorSamplingPiece_eq_averageDyadicTable
    {N n : ℕ} (block : WhitneyBlock 2) (hn : block.refinement N = n)
    (parent : DyadicIndex (block.shape N)) {a c b : ℕ}
    (hres : n = a + c + b) (f : UnitAddTorus (Fin 2) → ℂ) :
    hammersleyAverageTable N block
        (tensorSamplingPiece2 (block.shape N 0 + a) (block.shape N 1 + b) f) parent =
      averageDyadicTable (block.shape N)
        (tensorSamplingPieceTable (![block.shape N 0 + a, block.shape N 1 + b]) f)
        (tensorDyadicNode (block.shape N) parent) := by
  rw [hammersleyAverageTable_tensorSamplingPiece_eq_localCellMean block hn parent hres f]
  rw [averageDyadicTable_eq_parentLocalMean]
  have hcoef : ((1 / (2 : ℝ) ^ (a + b) : ℝ) : ℂ) =
      ((2 : ℂ) ^ (a + b))⁻¹ := by
    push_cast
    rw [one_div, ← inv_pow]
  rw [hcoef]
  rfl

/-- Fine-level quadrature bound for the actual tensor sampling piece on a
Whitney parent, with the finite local power mean made explicit. -/
theorem hammersleyAverageTable_tensorSamplingPiece_error_bound
    {N n : ℕ} (block : WhitneyBlock 2) (hn : block.refinement N = n)
    (parent : DyadicIndex (block.shape N)) {a b : ℕ}
    (hgap : n < a + b) (f : UnitAddTorus (Fin 2) → ℂ) {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖hammersleyAverageTable N block
        (tensorSamplingPiece2 (block.shape N 0 + a) (block.shape N 1 + b) f) parent -
      ((1 / (2 : ℝ) ^ (a + b) : ℝ) : ℂ) *
        ∑ cell : BitIndex a b,
          parentHammersleyPieceTable (block.shape N) parent f cell‖ ≤
      2 * ((2 : ℝ) ^ (a + b - n)) ^ (1 / σ) *
        ((∑ cell : BitIndex a b,
          ‖parentHammersleyPieceTable (block.shape N) parent f cell‖ ^ σ) /
            (2 : ℝ) ^ (a + b)) ^ (1 / σ) := by
  exact hammersleyAverageTable_error_bound_localCellMean block hn parent hgap
    (parentHammersleyPieceTable (block.shape N) parent f)
    hσ (tensorSamplingPiece2 (block.shape N 0 + a) (block.shape N 1 + b) f)
    (fun word => tensorSamplingPiece2_parentHammersley_eval (block.shape N) parent word f)

/-- Exact dyadic averages of a table step function are table averages. -/
private theorem exactDyadicTable_tensorSamplingPiece_eq_averageDyadicTable
    {j : Fin 2 → ℕ} {k0 k1 : ℕ} (hjk : j 0 ≤ k0 ∧ j 1 ≤ k1)
    (f : UnitAddTorus (Fin 2) → ℂ) (parent : DyadicIndex j) :
    exactDyadicTable j (tensorSamplingPiece2 k0 k1 f) parent =
      averageDyadicTable j (tensorSamplingPieceTable ![k0, k1] f)
        (tensorDyadicNode j parent) := by
  rw [exactDyadicTable, tensorSamplingPiece2_eq_dyadicTableFunction]
  unfold torusTensorCellAverage
  have hjk' : ∀ i : Fin 2, j i ≤ ![k0, k1] i := by
    intro i
    fin_cases i <;> simp [hjk]
  rw [averageDyadicTable_eq_setAverage j hjk']

/-- The two dimensional Hammersley pieces satisfy both cases needed by the
planar block estimate: exact agreement below the net's degree, and the
finite-cell error estimate above it. -/
theorem planarHammersleyPieceEstimate_of_gt_one {σ : ℝ} (hσ : 1 < σ) :
    PlanarHammersleyPieceEstimate σ := by
  intro N block hvalid v hbox f x
  let shape := block.shape N
  let parent : DyadicIndex shape := fun i => dyadicCellIndex (shape i) (x i)
  let a := v 0 - shape 0
  let b := v 1 - shape 1
  let level := block.exactnessLevel N
  have hshape : ∀ i, shape i ≤ v i :=
    WhitneyBlock.shape_le_of_samplingBoxInterval hvalid hbox
  have hcoords0 : shape 0 + a = v 0 := by
    have h := hshape 0
    dsimp [a]
    omega
  have hcoords1 : shape 1 + b = v 1 := by
    have h := hshape 1
    dsimp [b]
    omega
  have hsum : (∑ i, v i) = (∑ i, shape i) + a + b := by
    simp only [Fin.sum_univ_two]
    omega
  have hpoint : hammersleyErrorFunction N block
      (tensorSamplingPiece2 (v 0) (v 1) f) x =
      hammersleyAverageTable N block (tensorSamplingPiece2 (v 0) (v 1) f) parent -
        exactDyadicTable shape (tensorSamplingPiece2 (v 0) (v 1) f) parent := by
    simp [hammersleyErrorFunction, hammersleyErrorTable, dyadicTableFunction, parent, shape]
  constructor
  · intro hlow
    have hsumle : (∑ i, shape i) + a + b ≤ level := by
      rw [← hsum]
      exact hlow
    have hres : block.refinement N = a + (level - (∑ i, v i)) + b := by
      unfold WhitneyBlock.refinement
      change level - (∑ i, shape i) = _
      omega
    have hmean := hammersleyAverageTable_tensorSamplingPiece_eq_averageDyadicTable
      block rfl parent hres f
    have hmeanLocal := hmean
    change hammersleyAverageTable N block
        (tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f) parent =
      averageDyadicTable shape
        (tensorSamplingPieceTable (![shape 0 + a, shape 1 + b]) f)
        (tensorDyadicNode shape parent) at hmeanLocal
    have hexact := exactDyadicTable_tensorSamplingPiece_eq_averageDyadicTable
      (j := shape) (k0 := shape 0 + a) (k1 := shape 1 + b)
      ⟨by omega, by omega⟩ f parent
    have hpoint' : hammersleyErrorFunction N block
        (tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f) x =
        hammersleyAverageTable N block
            (tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f) parent -
          exactDyadicTable shape (tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f) parent := by
      simpa [hcoords0, hcoords1] using hpoint
    have hzero : hammersleyErrorFunction N block
        (tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f) x = 0 := by
      rw [hpoint', hmeanLocal, hexact]
      simp
    simpa [hcoords0, hcoords1] using hzero
  · intro hhigh
    have hsumgt : level < (∑ i, shape i) + a + b := by
      rw [← hsum]
      exact hhigh
    have hshapeLevel : (∑ i, shape i) ≤ level := by
      have hN := block.shape_total_le hvalid
      have hNle : N ≤ level := by
        dsimp [level, WhitneyBlock.exactnessLevel]
        omega
      exact hN.trans hNle
    have href : (∑ i, shape i) + block.refinement N = level := by
      unfold WhitneyBlock.refinement
      exact Nat.add_sub_of_le hshapeLevel
    have hnlt : block.refinement N < a + b := by
      omega
    have hgap : (a + b) - block.refinement N = (∑ i, v i) - level := by
      omega
    have hnet := hammersleyAverageTable_tensorSamplingPiece_error_bound block rfl parent
      (a := a) (b := b) hnlt f (le_of_lt hσ)
    have hexact := exactDyadicTable_tensorSamplingPiece_eq_averageDyadicTable
      (j := shape) (k0 := shape 0 + a) (k1 := shape 1 + b)
      ⟨by omega, by omega⟩ f parent
    have hpower := parentLocalPowerMean_eq_dyadicCellPowerMean shape parent
      (tensorSamplingPieceTable (![shape 0 + a, shape 1 + b]) f) (by
        have hσpos : 0 < σ := lt_trans (by norm_num) hσ
        exact le_of_lt hσpos)
    have hpower' :
        ((∑ cell : BitIndex a b,
          ‖parentHammersleyPieceTable shape parent f cell‖ ^ σ) /
            (2 : ℝ) ^ (a + b)) ^ σ⁻¹ =
          dyadicCellPowerMean shape
            (tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f) σ x := by
      have hidx : (fun i : Fin 2 => dyadicCellIndex (shape i)
          (tensorDyadicNode shape parent i)) = fun i => dyadicCellIndex (shape i) (x i) := by
        funext i
        simp [parent, tensorDyadicNode, dyadicCellIndex_node]
      calc
        _ = dyadicCellPowerMean shape
            (dyadicTableFunction (tensorSamplingPieceTable (![shape 0 + a, shape 1 + b]) f)) σ
            (tensorDyadicNode shape parent) := by
              simpa [parentHammersleyPieceTable] using hpower
        _ = _ := by
          rw [tensorSamplingPiece2_eq_dyadicTableFunction]
          exact dyadicCellPowerMean_eq_of_cellIndices shape
            (dyadicTableFunction
              (tensorSamplingPieceTable (![shape 0 + a, shape 1 + b]) f)) σ
            (tensorDyadicNode shape parent) x (by
              intro i
              exact congrFun hidx i)
    have hpoint' : hammersleyErrorFunction N block
        (tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f) x =
        hammersleyAverageTable N block
            (tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f) parent -
          exactDyadicTable shape (tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f) parent := by
      simpa [hcoords0, hcoords1] using hpoint
    have hmean := averageDyadicTable_eq_parentLocalMean (a := a) (b := b)
      shape parent (tensorSamplingPieceTable (![shape 0 + a, shape 1 + b]) f)
    have hcoef : ((1 / (2 : ℝ) ^ (a + b) : ℝ) : ℂ) =
        ((2 : ℂ) ^ (a + b))⁻¹ := by
      push_cast
      rw [one_div, ← inv_pow]
    have hnetLocal := hnet
    have hnet' := hnetLocal
    rw [hgap] at hnet'
    rw [show (1 / σ : ℝ) = σ⁻¹ by ring] at hnet'
    have herror : ‖hammersleyErrorFunction N block
        (tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f) x‖ ≤
        2 * ((2 : ℝ) ^ ((∑ i, v i) - level)) ^ σ⁻¹ *
          dyadicCellPowerMean shape
            (tensorSamplingPiece2 (shape 0 + a) (shape 1 + b) f) σ x := by
      rw [hpoint', hexact, hmean]
      rw [← hpower']
      simpa [shape, parentHammersleyPieceTable, one_div] using hnet'
    simpa [hcoords0, hcoords1] using herror

end SparseGridCertificate
