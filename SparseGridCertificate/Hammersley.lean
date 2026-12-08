import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

namespace SparseGridCertificate

/-- The two headBits words of a base-two Hammersley point. The first coordinate
reads the index word from the left. The second reads it from the right. -/
def hammersleyCell {a c b : ℕ} (word : Fin (a + c + b) → Bool) :
    (Fin a → Bool) × (Fin b → Bool) :=
  (fun i => word ((i.castAdd c).castAdd b), fun i => word (i.rev.natAdd (a + c)))

/-- Once both prefixes are fixed, the middle digits are precisely the free
digits. This is the counting argument used in Proposition 8. -/
def hammersleyFiberEquiv {a c b : ℕ} (left : Fin a → Bool) (right : Fin b → Bool) :
    {word : Fin (a + c + b) → Bool // hammersleyCell word = (left, right)} ≃
      (Fin c → Bool) where
  toFun word i := word.1 ((i.natAdd a).castAdd b)
  invFun mid := ⟨Fin.append (Fin.append left mid) (fun i => right i.rev), by
    change (fun i => Fin.append (Fin.append left mid) (fun i => right i.rev)
      ((i.castAdd c).castAdd b), fun i => Fin.append (Fin.append left mid)
      (fun i => right i.rev) (i.rev.natAdd (a + c))) = (left, right)
    simp⟩
  left_inv word := by
    apply Subtype.ext
    have hl := congrArg Prod.fst word.property
    have hr := congrArg Prod.snd word.property
    change (fun i => word.1 ((i.castAdd c).castAdd b)) = left at hl
    change (fun i => word.1 (i.rev.natAdd (a + c))) = right at hr
    calc
      _ = Fin.append
          (Fin.append (fun i => word.1 ((i.castAdd c).castAdd b))
            (fun i => word.1 ((i.natAdd a).castAdd b)))
          (fun i => word.1 (i.natAdd (a + c))) := by
        have hright : (fun i : Fin b => right i.rev) =
            (fun i => word.1 (i.natAdd (a + c))) := by
          funext i
          simpa using congrFun hr.symm i.rev
        exact congrArg₂ Fin.append
          (congrArg (fun digits => Fin.append digits
            (fun i : Fin c => word.1 ((i.natAdd a).castAdd b))) hl.symm) hright
      _ = word.1 := by
        have hmid := Fin.append_castAdd_natAdd
          (f := fun i : Fin (a + c) => word.1 (i.castAdd b))
        exact (congrArg (fun digits => Fin.append digits
          (fun i : Fin b => word.1 (i.natAdd (a + c)))) hmid).trans
            Fin.append_castAdd_natAdd
  right_inv mid := by
    funext i
    change Fin.append (Fin.append left mid) (fun i => right i.rev)
      ((i.natAdd a).castAdd b) = mid i
    simp

/-- A rectangle fixing `a+b` digits of an `a+c+b` digit Hammersley index has
exactly `2^c` points in the binary-word model. -/
theorem hammersley_cell_card {a c b : ℕ} (left : Fin a → Bool) (right : Fin b → Bool) :
    Nat.card {word : Fin (a + c + b) → Bool // hammersleyCell word = (left, right)} = 2 ^ c := by
  rw [Nat.card_congr (hammersleyFiberEquiv left right), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- Exact averaging over all Hammersley index words reduces to uniform
averaging over dyadic cell words. This is the finite sum underlying the
exactness assertion of Proposition 8. -/
theorem sum_hammersley_cells {a c b : ℕ} {M : Type*} [AddCommMonoid M]
    (g : (Fin a → Bool) × (Fin b → Bool) → M) :
    (∑ word : Fin (a + c + b) → Bool, g (hammersleyCell word)) =
      (2 ^ c : ℕ) • ∑ cell, g cell := by
  classical
  rw [← Fintype.sum_fiberwise' hammersleyCell g, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro cell _
  obtain ⟨left, right⟩ := cell
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    hammersley_cell_card]

end SparseGridCertificate

namespace SparseGridCertificate

/-- The natural number represented by a word, with its first bit most significant. -/
def binaryWordCode : List Bool → ℕ
  | [] => 0
  | bit :: tail => (if bit then 2 ^ tail.length else 0) + binaryWordCode tail

theorem binaryWordCode_lt (word : List Bool) :
    binaryWordCode word < 2 ^ word.length := by
  induction word with
  | nil => simp [binaryWordCode]
  | cons bit tail ih =>
      have hp : 0 < 2 ^ tail.length := Nat.pow_pos (by omega)
      cases bit <;> simp [binaryWordCode, List.length_cons] at * <;>
        rw [pow_succ] <;> omega

theorem binaryWordCode_append (left right : List Bool) :
    binaryWordCode (left ++ right) =
      binaryWordCode left * 2 ^ right.length + binaryWordCode right := by
  induction left with
  | nil => simp [binaryWordCode]
  | cons bit left ih =>
      cases bit
      · simp [binaryWordCode, ih, List.length_append, pow_add]
      · simp [binaryWordCode, ih, List.length_append, pow_add]
        ring

theorem list_ofFn_append {α : Type} {a b : ℕ}
    (left : Fin a → α) (right : Fin b → α) :
    List.ofFn (Fin.append left right) = List.ofFn left ++ List.ofFn right :=
  List.ofFn_fin_append left right

end SparseGridCertificate

namespace SparseGridCertificate

/-- The dyadic rational in `[0,1)` whose first binary digits are `word`. -/
def binaryWordPoint (word : List Bool) : ℚ :=
  (binaryWordCode word : ℚ) / (2 ^ word.length : ℚ)

theorem binaryWordPoint_nonneg (word : List Bool) : 0 ≤ binaryWordPoint word := by
  unfold binaryWordPoint
  apply div_nonneg
  · exact Nat.cast_nonneg _
  · exact le_of_lt (by exact_mod_cast Nat.pow_pos (by decide : 0 < 2))

theorem binaryWordPoint_lt_one (word : List Bool) : binaryWordPoint word < 1 := by
  unfold binaryWordPoint
  apply (Rat.div_lt_iff (by exact_mod_cast Nat.pow_pos (by decide : 0 < 2))).2
  have h : (binaryWordCode word : ℚ) < (2 ^ word.length : ℚ) := by
    exact_mod_cast binaryWordCode_lt word
  simpa using h

theorem binaryWordPoint_append (left right : List Bool) :
    binaryWordPoint (left ++ right) =
      binaryWordPoint left + binaryWordPoint right / (2 ^ left.length : ℚ) := by
  simp only [binaryWordPoint, binaryWordCode_append, List.length_append,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  rw [pow_add]
  field_simp
  norm_cast

/-- A Hammersley binary word gives its first coordinate from the word and its
second coordinate from the reversed word. These are actual dyadic rationals
in the unit square. -/
def hammersleyPoint {n : ℕ} (word : Fin n → Bool) : ℚ × ℚ :=
  (binaryWordPoint (List.ofFn word),
    binaryWordPoint (List.ofFn fun i => word i.rev))

theorem hammersleyPoint_mem_unitSquare {n : ℕ} (word : Fin n → Bool) :
    hammersleyPoint word ∈ Set.Ico (0 : ℚ) 1 ×ˢ Set.Ico (0 : ℚ) 1 := by
  constructor
  · constructor
    · exact binaryWordPoint_nonneg _
    · exact binaryWordPoint_lt_one _
  · constructor
    · exact binaryWordPoint_nonneg _
    · exact binaryWordPoint_lt_one _

end SparseGridCertificate


namespace SparseGridCertificate

/-- The half-open dyadic interval encoded by a finite headBits. -/
def binaryCell {a : ℕ} (headBits : Fin a → Bool) : Set ℚ :=
  Set.Ico (binaryWordPoint (List.ofFn headBits))
    (binaryWordPoint (List.ofFn headBits) + 1 / (2 ^ a : ℚ))

/-- Reversing a finite vector reverses its list of digits. -/
theorem list_ofFn_rev {n : ℕ} (word : Fin n → Bool) :
    List.ofFn (fun i : Fin n => word i.rev) = (List.ofFn word).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    have hi : i < n := by simpa using hleft
    simp only [List.getElem_ofFn, List.length_ofFn, List.getElem_reverse]
    congr 1
    apply Fin.ext
    simp [Fin.rev]
    omega

/-- In a binary word split into a headBits and a tail, the represented point lies
in the dyadic interval selected by the headBits. -/
theorem binaryWordPoint_mem_prefix (headBits tail : List Bool) :
    binaryWordPoint (headBits ++ tail) ∈
      Set.Ico (binaryWordPoint headBits)
        (binaryWordPoint headBits + 1 / (2 ^ headBits.length : ℚ)) := by
  rw [binaryWordPoint_append]
  constructor
  · apply le_add_of_nonneg_right
    exact div_nonneg (binaryWordPoint_nonneg tail)
      (le_of_lt (by exact_mod_cast Nat.pow_pos (by decide : 0 < 2)))
  · have hden : 0 < (2 ^ headBits.length : ℚ) := by
      exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
    have hdivlt : binaryWordPoint tail / (2 ^ headBits.length : ℚ) <
        1 / (2 ^ headBits.length : ℚ) := by
      rw [Rat.div_lt_iff hden]
      calc
        binaryWordPoint tail < 1 := binaryWordPoint_lt_one tail
        _ = (1 / (2 ^ headBits.length : ℚ)) * (2 ^ headBits.length : ℚ) := by
          field_simp
    simpa [add_comm] using add_lt_add_left hdivlt (binaryWordPoint headBits)

/-- The geometric Hammersley point generated by a fixed-length word. -/
def hammersleyWordPoint {n : ℕ} (word : Fin n → Bool) : ℚ × ℚ :=
  (binaryWordPoint (List.ofFn word),
    binaryWordPoint ((List.ofFn word).reverse))

theorem hammersleyWordPoint_eq_hammersleyPoint {n : ℕ}
    (word : Fin n → Bool) :
    hammersleyWordPoint word = hammersleyPoint word := by
  simp [hammersleyWordPoint, hammersleyPoint, list_ofFn_rev]

/-- Every word formed by concatenating the prescribed x-headBits, free middle
bits, and reversed y-headBits lies in the corresponding geometric rectangle. -/
theorem hammersley_point_of_blocks_mem {a c b : ℕ}
    (left : Fin a → Bool) (middle : Fin c → Bool) (right : Fin b → Bool) :
    hammersleyPoint (Fin.append (Fin.append left middle) right) ∈
      binaryCell left ×ˢ binaryCell (fun i => right i.rev) := by
  let rightRev : Fin b → Bool := fun i => right i.rev
  have hfull : List.ofFn (Fin.append (Fin.append left middle) right) =
      List.ofFn left ++ (List.ofFn middle ++ List.ofFn right) := by
    simp only [List.ofFn_fin_append, List.append_assoc]
  have hpointX :
      binaryWordPoint (List.ofFn (Fin.append (Fin.append left middle) right)) =
        binaryWordPoint (List.ofFn left) +
          binaryWordPoint (List.ofFn middle ++ List.ofFn right) /
            (2 ^ a : ℚ) := by
    rw [hfull, binaryWordPoint_append]
    simp
  have hrev :
      (List.ofFn left ++ (List.ofFn middle ++ List.ofFn right)).reverse =
        List.ofFn rightRev ++ (List.ofFn left ++ List.ofFn middle).reverse := by
    rw [List.reverse_append, List.reverse_append]
    rw [← list_ofFn_rev right]
    simp [rightRev, List.reverse_append, List.append_assoc]
  have hpointY :
      binaryWordPoint ((List.ofFn (Fin.append (Fin.append left middle) right)).reverse) =
        binaryWordPoint (List.ofFn rightRev) +
          binaryWordPoint ((List.ofFn left ++ List.ofFn middle).reverse) /
            (2 ^ b : ℚ) := by
    rw [hfull, hrev, binaryWordPoint_append]
    simp
  constructor
  · change binaryWordPoint (List.ofFn (Fin.append (Fin.append left middle) right)) ∈
      binaryCell left
    rw [binaryCell, hpointX]
    simpa [binaryWordPoint_append] using
      (binaryWordPoint_mem_prefix (List.ofFn left)
        (List.ofFn middle ++ List.ofFn right))
  · change binaryWordPoint
      (List.ofFn (fun i : Fin (a + c + b) => (Fin.append (Fin.append left middle) right) i.rev)) ∈
      binaryCell rightRev
    rw [list_ofFn_rev, binaryCell, hpointY]
    simpa [binaryWordPoint_append] using
      (binaryWordPoint_mem_prefix (List.ofFn rightRev)
        ((List.ofFn left ++ List.ofFn middle).reverse))

end SparseGridCertificate


namespace SparseGridCertificate

/-- The binary fiber is realized by geometric points in its dyadic rectangle. -/
theorem hammersley_fiber_mem_rectangle {a c b : ℕ}
    (left : Fin a → Bool) (right : Fin b → Bool)
    (word : {w : Fin (a + c + b) → Bool // hammersleyCell w = (left, right)}) :
    hammersleyPoint word.1 ∈ binaryCell left ×ˢ binaryCell right := by
  let e := hammersleyFiberEquiv (a := a) (c := c) (b := b) left right
  let middle := e word
  have hw : word.1 = Fin.append (Fin.append left middle)
      (fun i => right i.rev) := by
    have h := congrArg Subtype.val (e.left_inv word)
    change Fin.append (Fin.append left (e word)) (fun i => right i.rev) = word.1 at h
    exact h.symm
  rw [hw]
  simpa [Fin.rev_rev] using
    hammersley_point_of_blocks_mem left middle (fun i => right i.rev)

end SparseGridCertificate


namespace SparseGridCertificate

/-- An injective finite sample has no larger sum of nonnegative cell data than
the sum over all cells. -/
theorem sum_comp_le_sum_of_injective {I C : Type*} [Fintype I] [Fintype C]
    (sampleCell : I → C) (hinj : Function.Injective sampleCell)
    (f : C → ℝ) (hf : ∀ c, 0 ≤ f c) :
    (∑ i : I, f (sampleCell i)) ≤ ∑ c : C, f c := by
  classical
  calc
    (∑ i ∈ (Finset.univ : Finset I), f (sampleCell i)) =
        ∑ c ∈ (Finset.univ.image sampleCell), f c := by
      symm
      apply Finset.sum_image
      intro i hi j hj hij
      exact hinj hij
    _ ≤ ∑ c ∈ (Finset.univ : Finset C), f c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro c hc
        simp
      · intro c hc hnot
        exact hf c

/-- Finite Jensen/Hölder step: the uniform mean of `|g|` is bounded by the
uniform `L^σ` mean. This isolates the analytic inequality from the net count. -/
theorem finite_uniform_mean_le_rpow_mean {I : Type*} [Fintype I] [Nonempty I]
    (g : I → ℝ) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∑ i : I, |g i|) / (Fintype.card I : ℝ) ≤
      ((∑ i : I, |g i| ^ σ) / (Fintype.card I : ℝ)) ^ (1 / σ) := by
  classical
  let w : I → ℝ := fun _ => 1 / (Fintype.card I : ℝ)
  have hcard : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›)
  have hw : ∀ i ∈ (Finset.univ : Finset I), 0 ≤ w i := by
    intro i hi
    dsimp [w]
    positivity
  have hwsum : ∑ i ∈ (Finset.univ : Finset I), w i = 1 := by
    simp [w, Finset.sum_const, smul_eq_mul]

  have hj := Real.arith_mean_le_rpow_mean (Finset.univ : Finset I) w
    (fun i => |g i|) hw hwsum (by intro i hi; positivity) hσ
  simpa [w, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc,
    ← Finset.sum_mul] using hj

end SparseGridCertificate

namespace SparseGridCertificate

/-- Finite quadrature estimate for an injective net whose point count is
smaller than the number of constant cells. The no-collision hypothesis is the
finite form of the Hammersley finer-rectangle count. -/
theorem finite_quadrature_error_bound
    {I C : Type*} [Fintype I] [Fintype C] [Nonempty I] [Nonempty C]
    (sampleCell : I → C) (hinj : Function.Injective sampleCell)
    (n q : ℕ)
    (hI : (Fintype.card I : ℝ) = (2 : ℝ) ^ n)
    (hC : (Fintype.card C : ℝ) = (2 : ℝ) ^ q)
    (hnq : n ≤ q) (g : C → ℝ) {σ : ℝ} (hσ : 1 ≤ σ) :
    |(∑ i : I, g (sampleCell i)) / (Fintype.card I : ℝ) -
      (∑ c : C, g c) / (Fintype.card C : ℝ)| ≤
      2 * ((2 : ℝ) ^ (q - n)) ^ (1 / σ) *
        ((∑ c : C, |g c| ^ σ) / (Fintype.card C : ℝ)) ^ (1 / σ) := by
  classical
  let NI : ℝ := (Fintype.card I : ℝ)
  let NC : ℝ := (Fintype.card C : ℝ)
  let qSample : ℝ := (∑ i : I, g (sampleCell i)) / NI
  let qExact : ℝ := (∑ c : C, g c) / NC
  let sampleMoment : ℝ := (∑ i : I, |g (sampleCell i)| ^ σ) / NI
  let cellMoment : ℝ := (∑ c : C, |g c| ^ σ) / NC
  let sampleRoot : ℝ := sampleMoment ^ (1 / σ)
  let cellRoot : ℝ := cellMoment ^ (1 / σ)
  let factor : ℝ := ((2 : ℝ) ^ (q - n)) ^ (1 / σ)
  have hNI : 0 < NI := by
    dsimp [NI]
    rw [hI]
    positivity
  have hNC : 0 < NC := by
    dsimp [NC]
    rw [hC]
    positivity
  have hsamp_nonneg : 0 ≤ ∑ i : I, |g (sampleCell i)| ^ σ := by
    apply Finset.sum_nonneg
    intro i hi
    positivity
  have hcell_nonneg : 0 ≤ ∑ c : C, |g c| ^ σ := by
    apply Finset.sum_nonneg
    intro c hc
    positivity
  have hsample_le_cell :
      (∑ i : I, |g (sampleCell i)| ^ σ) ≤ ∑ c : C, |g c| ^ σ := by
    apply sum_comp_le_sum_of_injective sampleCell hinj
    intro c
    positivity
  have hpow : ((2 : ℝ) ^ n) * ((2 : ℝ) ^ (q - n)) = (2 : ℝ) ^ q := by
    rw [← pow_add]
    congr 1
    omega
  have hmoment : sampleMoment ≤ ((2 : ℝ) ^ (q - n)) * cellMoment := by
    dsimp [sampleMoment, cellMoment, NI, NC]
    rw [hI, hC]
    calc
      (∑ i : I, |g (sampleCell i)| ^ σ) / (2 : ℝ) ^ n ≤
          (∑ c : C, |g c| ^ σ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hsample_le_cell (by positivity)
      _ = ((2 : ℝ) ^ (q - n)) *
          ((∑ c : C, |g c| ^ σ) / (2 : ℝ) ^ q) := by
        rw [← hpow]
        field_simp
  have hsampleRoot :
      |qSample| ≤ sampleRoot := by
    have habs :
        |∑ i : I, g (sampleCell i)| ≤ ∑ i : I, |g (sampleCell i)| := by
      simpa using (Finset.abs_sum_le_sum_abs
        (f := fun i : I => g (sampleCell i)) (s := Finset.univ))
    have hmean := finite_uniform_mean_le_rpow_mean
      (g := fun i : I => g (sampleCell i)) hσ
    dsimp [qSample, sampleMoment, sampleRoot, NI]
    rw [abs_div, abs_of_pos hNI]
    exact (div_le_div_of_nonneg_right habs (le_of_lt hNI)).trans hmean
  have hexactRoot : |qExact| ≤ cellRoot := by
    have habs : |∑ c : C, g c| ≤ ∑ c : C, |g c| := by
      simpa using (Finset.abs_sum_le_sum_abs (f := g) (s := Finset.univ))
    have hmean := finite_uniform_mean_le_rpow_mean (g := g) hσ
    dsimp [qExact, cellMoment, cellRoot, NC]
    rw [abs_div, abs_of_pos hNC]
    exact (div_le_div_of_nonneg_right habs (le_of_lt hNC)).trans hmean
  have hrootMoment : sampleRoot ≤ factor * cellRoot := by
    dsimp [sampleRoot, factor, sampleMoment, cellMoment]
    have hbase : 0 ≤ (∑ i : I, |g (sampleCell i)| ^ σ) / NI := by
      positivity
    have hcomp := Real.rpow_le_rpow hbase hmoment (by positivity : 0 ≤ 1 / σ)
    have hmul :
        ((2 : ℝ) ^ (q - n) * ((∑ c : C, |g c| ^ σ) / NC)) ^ (1 / σ) =
          factor * cellRoot := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [hmul] at hcomp
    exact hcomp
  have hbase : 1 ≤ (2 : ℝ) ^ (q - n) := by
    exact_mod_cast Nat.one_le_pow (q - n) 2 (by omega)
  have hfactor_ge : 1 ≤ factor := by
    dsimp [factor]
    simpa using Real.rpow_le_rpow (by norm_num : 0 ≤ (1 : ℝ)) hbase
      (by positivity : 0 ≤ 1 / σ)
  have hcell_nonneg' : 0 ≤ cellRoot := by
    dsimp [cellRoot]
    apply Real.rpow_nonneg
    positivity
  have hexactRoot' : |qExact| ≤ factor * cellRoot := by
    calc
      |qExact| ≤ cellRoot := hexactRoot
      _ = 1 * cellRoot := by ring
      _ ≤ factor * cellRoot := mul_le_mul_of_nonneg_right hfactor_ge hcell_nonneg'
  have hsampleRoot' : |qSample| ≤ factor * cellRoot := hsampleRoot.trans hrootMoment
  calc
    |qSample - qExact| ≤ |qSample| + |qExact| := by
      simpa using (abs_sub_le qSample 0 qExact)
    _ ≤ factor * cellRoot + factor * cellRoot := add_le_add hsampleRoot' hexactRoot'
    _ = 2 * factor * cellRoot := by ring

theorem binaryWordCode_injective {u v : List Bool}
    (hlen : u.length = v.length)
    (hcode : binaryWordCode u = binaryWordCode v) : u = v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons bit tail => simp at hlen
  | cons bit tail ih =>
      cases v with
      | nil => simp at hlen
      | cons bit' tail' =>
          have hlen' : tail.length = tail'.length := by simpa using hlen
          have htail_lt : binaryWordCode tail < 2 ^ tail.length := binaryWordCode_lt tail
          have htail'_lt : binaryWordCode tail' < 2 ^ tail'.length :=
            binaryWordCode_lt tail'
          cases bit <;> cases bit'
          · simp [binaryWordCode] at hcode
            have h := ih hlen' hcode
            simp [h]
          · simp [binaryWordCode] at hcode
            rw [← hlen'] at hcode
            omega
          · simp [binaryWordCode] at hcode
            rw [← hlen'] at htail'_lt
            omega
          · simp [binaryWordCode] at hcode
            rw [hlen'] at hcode
            have h := ih hlen' (Nat.add_left_cancel hcode)
            simp [h]

/-- Monotonicity of division by a positive dyadic denominator in ℚ, proved
from the rational division order lemma. -/
theorem rat_nat_div_le_div {x y d : ℕ} (hxy : x ≤ y) (hd : 0 < d) :
    (x : ℚ) / d ≤ (y : ℚ) / d := by
  by_contra h
  have hlt : (y : ℚ) / d < (x : ℚ) / d := lt_of_not_ge h
  rw [Rat.div_lt_iff (by exact_mod_cast hd)] at hlt
  have hcancel : ((x : ℚ) / d) * d = x := by field_simp
  rw [hcancel] at hlt
  exact (not_lt_of_ge (by exact_mod_cast hxy)) hlt

/-- A point cannot lie in two distinct dyadic cells at a fixed level. -/
theorem binaryCell_label_eq_of_mem {a : ℕ} (u v : Fin a → Bool) {x : ℚ}
    (hu : x ∈ binaryCell u) (hv : x ∈ binaryCell v) : u = v := by
  have hcode : binaryWordCode (List.ofFn u) = binaryWordCode (List.ofFn v) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hleft :
        (binaryWordCode (List.ofFn u) + 1 : ℕ) ≤ binaryWordCode (List.ofFn v) :=
        Nat.succ_le_of_lt hlt
      have hd : 0 < 2 ^ a := Nat.pow_pos (by decide : 0 < 2)
      have hgap := rat_nat_div_le_div hleft hd
      have hgap' :
          ((binaryWordCode (List.ofFn u) + 1 : ℕ) : ℚ) / (2 ^ a : ℚ) ≤
            ((binaryWordCode (List.ofFn v) : ℕ) : ℚ) / (2 ^ a : ℚ) := by
        simpa [Nat.cast_add] using hgap
      have hu' : x <
          ((binaryWordCode (List.ofFn u) + 1 : ℕ) : ℚ) / (2 ^ a : ℚ) := by
        simpa [binaryCell, binaryWordPoint, List.length_ofFn, add_div] using hu.2
      have hv' :
          ((binaryWordCode (List.ofFn v) : ℕ) : ℚ) / (2 ^ a : ℚ) ≤ x := by
        simpa [binaryCell, binaryWordPoint, List.length_ofFn] using hv.1
      have : x < x := lt_of_lt_of_le hu' ((hgap').trans hv')
      exact (lt_irrefl x) this
    · have hleft :
        (binaryWordCode (List.ofFn v) + 1 : ℕ) ≤ binaryWordCode (List.ofFn u) :=
        Nat.succ_le_of_lt hgt
      have hd : 0 < 2 ^ a := Nat.pow_pos (by decide : 0 < 2)
      have hgap := rat_nat_div_le_div hleft hd
      have hgap' :
          ((binaryWordCode (List.ofFn v) + 1 : ℕ) : ℚ) / (2 ^ a : ℚ) ≤
            ((binaryWordCode (List.ofFn u) : ℕ) : ℚ) / (2 ^ a : ℚ) := by
        simpa [Nat.cast_add] using hgap
      have hv' : x <
          ((binaryWordCode (List.ofFn v) + 1 : ℕ) : ℚ) / (2 ^ a : ℚ) := by
        simpa [binaryCell, binaryWordPoint, List.length_ofFn, add_div] using hv.2
      have hu' :
          ((binaryWordCode (List.ofFn u) : ℕ) : ℚ) / (2 ^ a : ℚ) ≤ x := by
        simpa [binaryCell, binaryWordPoint, List.length_ofFn] using hu.1
      have : x < x := lt_of_lt_of_le hv' ((hgap').trans hu')
      exact (lt_irrefl x) this
  have hwords := binaryWordCode_injective (by simp) hcode
  exact List.ofFn_injective hwords

/-- Geometric membership in a complementary dyadic rectangle agrees exactly
with fixing the first and reversed-last Hammersley digits. -/
theorem hammersley_point_mem_cell_iff {a c b : ℕ}
    (word : Fin (a + c + b) → Bool)
    (left : Fin a → Bool) (right : Fin b → Bool) :
    hammersleyPoint word ∈ binaryCell left ×ˢ binaryCell right ↔
      hammersleyCell word = (left, right) := by
  constructor
  · intro hrect
    let own := hammersleyCell (a := a) (c := c) (b := b) word
    have hown : hammersleyPoint word ∈ binaryCell own.1 ×ˢ binaryCell own.2 :=
      hammersley_fiber_mem_rectangle (a := a) (c := c) (b := b)
        own.1 own.2 ⟨word, rfl⟩
    have hleft : own.1 = left := binaryCell_label_eq_of_mem own.1 left hown.1 hrect.1
    have hright : own.2 = right := binaryCell_label_eq_of_mem own.2 right hown.2 hrect.2
    exact Prod.ext hleft hright
  · intro hcell
    exact hammersley_fiber_mem_rectangle left right ⟨word, hcell⟩

/-- Exact geometric complementary-cell count: every dyadic rectangle fixing
`a+b` digits contains exactly `2^c` points of the `2^(a+c+b)` Hammersley net. -/
theorem hammersley_geometric_cell_card {a c b : ℕ}
    (left : Fin a → Bool) (right : Fin b → Bool) :
    Nat.card {word : Fin (a + c + b) → Bool //
      hammersleyPoint word ∈ binaryCell left ×ˢ binaryCell right} = 2 ^ c := by
  let e :
      {word : Fin (a + c + b) → Bool //
        hammersleyPoint word ∈ binaryCell left ×ˢ binaryCell right} ≃
      {word : Fin (a + c + b) → Bool // hammersleyCell word = (left, right)} := {
    toFun := fun w => ⟨w.1, (hammersley_point_mem_cell_iff w.1 left right).1 w.2⟩
    invFun := fun w => ⟨w.1, (hammersley_point_mem_cell_iff w.1 left right).2 w.2⟩
    left_inv := by intro w; apply Subtype.ext; rfl
    right_inv := by intro w; apply Subtype.ext; rfl
  }
  rw [Nat.card_congr e, hammersley_cell_card]

end SparseGridCertificate

namespace SparseGridCertificate

/-- The uniform mean of norms satisfies the finite `L^σ` bound for any real
normed vector space, including complex-valued data. -/
theorem finite_uniform_norm_mean_le_rpow_mean {I E : Type*} [Fintype I] [Nonempty I]
    [SeminormedAddCommGroup E] (g : I → E) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∑ i : I, ‖g i‖) / (Fintype.card I : ℝ) ≤
      ((∑ i : I, ‖g i‖ ^ σ) / (Fintype.card I : ℝ)) ^ (1 / σ) := by
  simpa only [abs_of_nonneg (norm_nonneg _)] using
    (finite_uniform_mean_le_rpow_mean (g := fun i : I => ‖g i‖) hσ)

/-- Vector-valued finite quadrature estimate. It is the finite descendant-cell
form of Proposition 8; the sample-cell injection is the fine-cell count. -/
theorem finite_quadrature_error_bound_normed
    {I C E : Type*} [Fintype I] [Fintype C] [Nonempty I] [Nonempty C]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (sampleCell : I → C) (hinj : Function.Injective sampleCell)
    (n q : ℕ)
    (hI : (Fintype.card I : ℝ) = (2 : ℝ) ^ n)
    (hC : (Fintype.card C : ℝ) = (2 : ℝ) ^ q)
    (hnq : n ≤ q) (g : C → E) {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖(1 / (Fintype.card I : ℝ)) • (∑ i : I, g (sampleCell i)) -
      (1 / (Fintype.card C : ℝ)) • (∑ c : C, g c)‖ ≤
      2 * ((2 : ℝ) ^ (q - n)) ^ (1 / σ) *
        ((∑ c : C, ‖g c‖ ^ σ) / (Fintype.card C : ℝ)) ^ (1 / σ) := by
  classical
  let NI : ℝ := (Fintype.card I : ℝ)
  let NC : ℝ := (Fintype.card C : ℝ)
  let qSample : E := (1 / NI) • ∑ i : I, g (sampleCell i)
  let qExact : E := (1 / NC) • ∑ c : C, g c
  let sampleMoment : ℝ := (∑ i : I, ‖g (sampleCell i)‖ ^ σ) / NI
  let cellMoment : ℝ := (∑ c : C, ‖g c‖ ^ σ) / NC
  let sampleRoot : ℝ := sampleMoment ^ (1 / σ)
  let cellRoot : ℝ := cellMoment ^ (1 / σ)
  let factor : ℝ := ((2 : ℝ) ^ (q - n)) ^ (1 / σ)
  have hNI : 0 < NI := by dsimp [NI]; rw [hI]; positivity
  have hNC : 0 < NC := by dsimp [NC]; rw [hC]; positivity
  have hsamp_nonneg : 0 ≤ ∑ i : I, ‖g (sampleCell i)‖ ^ σ := by
    apply Finset.sum_nonneg
    intro i hi
    positivity
  have hcell_nonneg : 0 ≤ ∑ c : C, ‖g c‖ ^ σ := by
    apply Finset.sum_nonneg
    intro c hc
    positivity
  have hsample_le_cell :
      (∑ i : I, ‖g (sampleCell i)‖ ^ σ) ≤ ∑ c : C, ‖g c‖ ^ σ := by
    apply sum_comp_le_sum_of_injective sampleCell hinj
    intro c
    positivity
  have hpow : ((2 : ℝ) ^ n) * ((2 : ℝ) ^ (q - n)) = (2 : ℝ) ^ q := by
    rw [← pow_add]
    congr 1
    omega
  have hmoment : sampleMoment ≤ ((2 : ℝ) ^ (q - n)) * cellMoment := by
    dsimp [sampleMoment, cellMoment, NI, NC]
    rw [hI, hC]
    calc
      (∑ i : I, ‖g (sampleCell i)‖ ^ σ) / (2 : ℝ) ^ n ≤
          (∑ c : C, ‖g c‖ ^ σ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hsample_le_cell (by positivity)
      _ = ((2 : ℝ) ^ (q - n)) *
          ((∑ c : C, ‖g c‖ ^ σ) / (2 : ℝ) ^ q) := by
        rw [← hpow]
        field_simp
  have hsampleNorm : ‖qSample‖ ≤ sampleRoot := by
    have hsum : ‖∑ i : I, g (sampleCell i)‖ ≤ ∑ i : I, ‖g (sampleCell i)‖ := by
      simpa using (norm_sum_le (s := Finset.univ) (f := fun i : I => g (sampleCell i)))
    have hmean := finite_uniform_norm_mean_le_rpow_mean
      (g := fun i : I => g (sampleCell i)) hσ
    dsimp [qSample, sampleMoment, sampleRoot, NI]
    have hcoef : 0 < 1 / (Fintype.card I : ℝ) := one_div_pos.mpr hNI
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoef]
    calc
      (1 / (Fintype.card I : ℝ)) * ‖∑ i : I, g (sampleCell i)‖ ≤
          (1 / (Fintype.card I : ℝ)) * ∑ i : I, ‖g (sampleCell i)‖ :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (∑ i : I, ‖g (sampleCell i)‖) / (Fintype.card I : ℝ) := by
        rw [one_div]
        ring
      _ ≤ ((∑ i : I, ‖g (sampleCell i)‖ ^ σ) / (Fintype.card I : ℝ)) ^ (1 / σ) := hmean
  have hexactNorm : ‖qExact‖ ≤ cellRoot := by
    have hsum : ‖∑ c : C, g c‖ ≤ ∑ c : C, ‖g c‖ := by
      simpa using (norm_sum_le (s := Finset.univ) (f := g))
    have hmean := finite_uniform_norm_mean_le_rpow_mean (g := g) hσ
    dsimp [qExact, cellMoment, cellRoot, NC]
    have hcoef : 0 < 1 / (Fintype.card C : ℝ) := one_div_pos.mpr hNC
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoef]
    calc
      (1 / (Fintype.card C : ℝ)) * ‖∑ c : C, g c‖ ≤
          (1 / (Fintype.card C : ℝ)) * ∑ c : C, ‖g c‖ :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (∑ c : C, ‖g c‖) / (Fintype.card C : ℝ) := by
        rw [one_div]
        ring
      _ ≤ ((∑ c : C, ‖g c‖ ^ σ) / (Fintype.card C : ℝ)) ^ (1 / σ) := hmean
  have hrootMoment : sampleRoot ≤ factor * cellRoot := by
    dsimp [sampleRoot, factor, sampleMoment, cellMoment]
    have hbase : 0 ≤ (∑ i : I, ‖g (sampleCell i)‖ ^ σ) / NI := by positivity
    have hcomp := Real.rpow_le_rpow hbase hmoment (by positivity : 0 ≤ 1 / σ)
    have hmul :
        ((2 : ℝ) ^ (q - n) * ((∑ c : C, ‖g c‖ ^ σ) / NC)) ^ (1 / σ) =
          factor * cellRoot := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [hmul] at hcomp
    exact hcomp
  have hbase : 1 ≤ (2 : ℝ) ^ (q - n) := by
    exact_mod_cast Nat.one_le_pow (q - n) 2 (by omega)
  have hfactor_ge : 1 ≤ factor := by
    dsimp [factor]
    simpa using Real.rpow_le_rpow (by norm_num : 0 ≤ (1 : ℝ)) hbase
      (by positivity : 0 ≤ 1 / σ)
  have hcell_nonneg' : 0 ≤ cellRoot := by
    dsimp [cellRoot]
    apply Real.rpow_nonneg
    positivity
  have hexactNorm' : ‖qExact‖ ≤ factor * cellRoot := by
    calc
      ‖qExact‖ ≤ cellRoot := hexactNorm
      _ = 1 * cellRoot := by ring
      _ ≤ factor * cellRoot := mul_le_mul_of_nonneg_right hfactor_ge hcell_nonneg'
  have hsampleNorm' : ‖qSample‖ ≤ factor * cellRoot := hsampleNorm.trans hrootMoment
  calc
    ‖qSample - qExact‖ ≤ ‖qSample‖ + ‖qExact‖ := norm_sub_le _ _
    _ ≤ factor * cellRoot + factor * cellRoot := add_le_add hsampleNorm' hexactNorm'
    _ = 2 * factor * cellRoot := by ring

end SparseGridCertificate

namespace SparseGridCertificate

abbrev BitVec (n : ℕ) := Fin n → Bool
abbrev BitIndex (a b : ℕ) := BitVec a × BitVec b

/-- Read the first `a` bits of a word, padding a finite word by zero bits if
`a` is longer than the word. -/
def paddedPrefix {n : ℕ} (word : Fin n → Bool) (a : ℕ) : Fin a → Bool :=
  fun i => if h : i.val < n then word ⟨i.val, h⟩ else false

theorem list_ofFn_paddedPrefix_of_le {n a : ℕ} (word : Fin n → Bool) (ha : a ≤ n) :
    List.ofFn (paddedPrefix word a) = List.take a (List.ofFn word) := by
  apply List.ext_getElem
  · simp [paddedPrefix, Nat.min_eq_left ha]
  · intro i hleft hright
    have hi : i < a := by simpa [Nat.min_eq_left ha] using hright
    have hn : i < n := lt_of_lt_of_le hi ha
    simp [paddedPrefix, hi, hn, List.getElem_take]

theorem list_ofFn_paddedPrefix_ge {n a : ℕ} (word : Fin n → Bool) (hn : n ≤ a) :
    List.ofFn (paddedPrefix word a) =
      List.ofFn word ++ List.replicate (a - n) false := by
  apply List.ext_getElem
  · simp [List.length_ofFn, List.length_append, List.length_replicate]
    omega
  · intro i hleft hright
    by_cases hi : i < n
    · simp [paddedPrefix, hi, List.getElem_append, List.getElem_ofFn]
    · have hleft' : i < a := by simpa using hleft
      have hrep : i - n < a - n := by omega
      have hle : (List.ofFn word).length ≤ i := by simp; omega
      rw [List.getElem_append_right hle]
      simp [paddedPrefix, hi, hrep, List.getElem_replicate]

theorem binaryWordCode_replicate_false (n : ℕ) :
    binaryWordCode (List.replicate n false) = 0 := by
  induction n with
  | zero => simp [binaryWordCode]
  | succ n ih => simp [binaryWordCode, List.replicate_succ, ih]

theorem binaryWordPoint_replicate_false (n : ℕ) :
    binaryWordPoint (List.replicate n false) = 0 := by
  simp [binaryWordPoint, binaryWordCode_replicate_false]

/-- A finite word's point lies in the dyadic interval of its padded prefix at
any requested level. -/
theorem binaryWordPoint_mem_padded_cell {n a : ℕ} (word : Fin n → Bool) :
    binaryWordPoint (List.ofFn word) ∈ binaryCell (paddedPrefix word a) := by
  by_cases ha : a ≤ n
  · have h := binaryWordPoint_mem_prefix (List.take a (List.ofFn word))
      (List.drop a (List.ofFn word))
    have hpref := list_ofFn_paddedPrefix_of_le word ha
    have hlen : (List.take a (List.ofFn word)).length = a := by
      simp [Nat.min_eq_left ha]
    simpa [binaryCell, binaryWordPoint, hpref, hlen] using h
  · have hn : n ≤ a := by omega
    have hpref := list_ofFn_paddedPrefix_ge word hn
    have hpoint : binaryWordPoint (List.ofFn (paddedPrefix word a)) =
        binaryWordPoint (List.ofFn word) := by
      rw [hpref, binaryWordPoint_append, binaryWordPoint_replicate_false]
      simp
    rw [binaryCell, hpoint]
    constructor
    · exact le_rfl
    · have hpos : 0 < (2 ^ a : ℚ) := by
        exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
      have : 0 < 1 / (2 ^ a : ℚ) := by positivity
      exact lt_add_of_pos_right _ this

/-- Padded prefixes are the actual dyadic cell labels of a finite Hammersley
point, at both coordinates and at every level. -/
theorem hammersleyPoint_mem_padded_rectangle {n a b : ℕ}
    (word : Fin n → Bool) :
    hammersleyPoint word ∈
      binaryCell (paddedPrefix word a) ×ˢ
        binaryCell (paddedPrefix (fun i => word i.rev) b) := by
  constructor
  · exact binaryWordPoint_mem_padded_cell (a := a) word
  · simpa [hammersleyPoint, list_ofFn_rev] using
      (binaryWordPoint_mem_padded_cell (a := b) (fun i : Fin n => word i.rev))

/-- The actual binary cell of a point in a rectangle with arbitrary side
levels, allowing zero-padded coordinate prefixes beyond the net resolution. -/
def hammersleyFineCell {n : ℕ} (word : Fin n → Bool) (a b : ℕ) : BitIndex a b :=
  (paddedPrefix word a, paddedPrefix (fun i => word i.rev) b)

theorem hammersley_fine_cell_eq_of_mem {n a b : ℕ}
    (word : Fin n → Bool) (left : Fin a → Bool) (right : Fin b → Bool) :
    hammersleyPoint word ∈ binaryCell left ×ˢ binaryCell right ↔
      hammersleyFineCell word a b = (left, right) := by
  constructor
  · intro hrect
    have hown := hammersleyPoint_mem_padded_rectangle (a := a) (b := b) word
    have hleft := binaryCell_label_eq_of_mem _ _ hown.1 hrect.1
    have hright := binaryCell_label_eq_of_mem _ _ hown.2 hrect.2
    exact Prod.ext hleft hright
  · intro hcell
    have h := hammersleyPoint_mem_padded_rectangle (a := a) (b := b) word
    have hleft : paddedPrefix word a = left := by
      simpa [hammersleyFineCell] using congrArg Prod.fst hcell
    have hright : paddedPrefix (fun i => word i.rev) b = right := by
      simpa [hammersleyFineCell] using congrArg Prod.snd hcell
    rw [← hleft, ← hright]
    exact h

end SparseGridCertificate

namespace SparseGridCertificate

theorem hammersleyFineCell_injective {n a b : ℕ} (hn : n < a + b) :
    Function.Injective (fun word : BitVec n => hammersleyFineCell word a b) := by
  intro u v hcell
  have hleft : paddedPrefix u a = paddedPrefix v a := by
    simpa [hammersleyFineCell] using congrArg Prod.fst hcell
  have hright : paddedPrefix (fun i => u i.rev) b =
      paddedPrefix (fun i => v i.rev) b := by
    simpa [hammersleyFineCell] using congrArg Prod.snd hcell
  funext i
  by_cases hia : i.val < a
  · have hin : i.val < n := i.isLt
    have h := congrFun hleft ⟨i.val, hia⟩
    simpa [paddedPrefix, hin] using h
  · have hrevval : (i.rev).val = n - (i.val + 1) := by simp [Fin.rev]
    have hrev : (i.rev).val < b := by omega
    have hin : (i.rev).val < n := i.rev.isLt
    have h := congrFun hright ⟨(i.rev).val, hrev⟩
    have hcast : (⟨(i.rev).val, hin⟩ : Fin n) = i.rev := Fin.ext rfl
    have h' : u i = v i := by
      have hraw : u (⟨(i.rev).val, hin⟩ : Fin n).rev =
          v (⟨(i.rev).val, hin⟩ : Fin n).rev := by
        simpa only [paddedPrefix, dif_pos hin] using h
      rw [hcast, Fin.rev_rev] at hraw
      exact hraw
    exact h'

theorem bitIndex_card (a b : ℕ) : Fintype.card (BitIndex a b) = 2 ^ (a + b) := by
  simp [BitIndex, BitVec, Fintype.card_fun, pow_add]

theorem hammersley_fine_cell_card_le_one {n a b : ℕ} (hn : n < a + b)
    (left : BitVec a) (right : BitVec b) :
    Fintype.card {word : BitVec n // hammersleyFineCell word a b = (left, right)} ≤ 1 := by
  rw [Fintype.card_le_one_iff_subsingleton]
  refine ⟨fun x y => ?_⟩
  apply Subtype.ext
  exact hammersleyFineCell_injective hn (x.property.trans y.property.symm)

/-- The fine-cell quadrature estimate of Proposition 8, for complex or other
real normed-space data on the descendant rectangles. -/
theorem hammersley_finer_quadrature_error_bound
    {n a b : ℕ} (hn : n < a + b)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (g : BitIndex a b → E) {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖(1 / (2 : ℝ) ^ n) •
        (∑ word : BitVec n, g (hammersleyFineCell word a b)) -
      (1 / (2 : ℝ) ^ (a + b)) • ∑ cell : BitIndex a b, g cell‖ ≤
      2 * ((2 : ℝ) ^ (a + b - n)) ^ (1 / σ) *
        ((∑ cell : BitIndex a b, ‖g cell‖ ^ σ) / (2 : ℝ) ^ (a + b)) ^ (1 / σ) := by
  have hI : (Fintype.card (BitVec n) : ℝ) = (2 : ℝ) ^ n := by
    simp [BitVec, Fintype.card_fun]
  have hC : (Fintype.card (BitIndex a b) : ℝ) = (2 : ℝ) ^ (a + b) := by
    rw [bitIndex_card]
    norm_num
  simpa [hI, hC, pow_add, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    (finite_quadrature_error_bound_normed
      (sampleCell := fun word : BitVec n => hammersleyFineCell word a b)
      (hammersleyFineCell_injective hn) n (a + b) hI hC (by omega) g hσ)

end SparseGridCertificate

namespace SparseGridCertificate

/-- Exact averaging on coarser rectangles: if the rectangle is constant on
cells fixed by at most the available number of Hammersley digits, sample and
uniform cell averages agree. This form is cross-multiplied only through the
finite sums and works for complex-valued data. -/
theorem hammersley_coarse_average_exact {a c b : ℕ} {E : Type*}
    [AddCommMonoid E] [Module ℝ E]
    (g : BitIndex a b → E) :
    (1 / (2 : ℝ) ^ (a + c + b)) •
        (∑ word : Fin (a + c + b) → Bool, g (hammersleyCell word)) =
      (1 / (2 : ℝ) ^ (a + b)) • ∑ cell : BitIndex a b, g cell := by
  have hsum := sum_hammersley_cells (a := a) (c := c) (b := b) g
  rw [hsum]
  rw [← Nat.cast_smul_eq_nsmul ℝ (2 ^ c) (∑ cell : BitIndex a b, g cell)]
  rw [smul_smul]
  have hpow : (2 : ℝ) ^ (a + c + b) = (2 : ℝ) ^ (a + b) * (2 : ℝ) ^ c := by
    rw [show a + c + b = (a + b) + c by omega, pow_add]
  have hcoeff :
      (1 / (2 : ℝ) ^ (a + c + b)) * (↑(2 ^ c) : ℝ) =
        1 / (2 : ℝ) ^ (a + b) := by
    rw [hpow]
    field_simp
  apply congrArg (fun r : ℝ => r • (∑ cell : BitIndex a b, g cell))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcoeff

end SparseGridCertificate
