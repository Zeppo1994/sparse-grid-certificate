import SparseGridCertificate.TrigRecovery
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Int.CardIntervalMod

open MeasureTheory
open scoped ENNReal BigOperators TorusHaar

namespace SparseGridCertificate

/-- The value of a torus Fourier mode at a dyadic sample is the corresponding
finite cyclic-group character. -/
theorem trigNode_fourier_eq_zmod (j : ℕ) (n : ℤ) (k : Fin (2 ^ j)) :
    letI : NeZero (2 ^ j) := ⟨pow_ne_zero _ (by norm_num)⟩
    AddCircle.fourier n (trigNode j k) =
      ZMod.stdAddChar ((n : ZMod (2 ^ j)) * (k.val : ZMod (2 ^ j))) := by
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe]
  unfold trigNode
  rw [AddCircle.fourier_coe_apply]
  push_cast
  congr 1
  ring

/-- Orthogonality of dyadic-grid characters on the finite cyclic group. -/
theorem trig_zmod_character_sum (j : ℕ) (b : ZMod (2 ^ j)) :
    letI : NeZero (2 ^ j) := ⟨pow_ne_zero _ (by norm_num)⟩
    (∑ k : Fin (2 ^ j), ZMod.stdAddChar ((k.val : ZMod (2 ^ j)) * b)) =
      if b = 0 then (2 ^ j : ℂ) else 0 := by
  calc
    _ = ∑ z : ZMod (2 ^ j), ZMod.stdAddChar (z * b) := by
      apply Fintype.sum_equiv (ZMod.finEquiv (2 ^ j)).toEquiv
      intro k
      have hfin : ∀ (N : ℕ) [NeZero N] (k : Fin N),
          (k.val : ZMod N) = ZMod.finEquiv N k := by
        intro N inst k
        cases N with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ N =>
          apply ZMod.val_injective (N + 1)
          change (k.val : ZMod (N + 1)).val = k.val
          exact ZMod.val_natCast_of_lt k.isLt
      rw [hfin]
      rfl
    _ = _ := by
      simpa using AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar (2 ^ j))

/-- Sampling one Fourier mode retains exactly its congruence class modulo the
number of dyadic nodes. -/
theorem trigSampleCoeff_fourier_alias (j : ℕ) (m n : ℤ) :
    letI : NeZero (2 ^ j) := ⟨pow_ne_zero _ (by norm_num)⟩
    trigSampleCoeff j (AddCircle.fourier m) n =
      if (m : ZMod (2 ^ j)) = (n : ZMod (2 ^ j)) then 1 else 0 := by
  have hsum : (∑ k : Fin (2 ^ j), AddCircle.fourier m (trigNode j k) *
      starRingEnd ℂ (AddCircle.fourier n (trigNode j k))) =
      if (m : ZMod (2 ^ j)) = (n : ZMod (2 ^ j)) then (2 ^ j : ℂ) else 0 := by
    calc
      _ = ∑ k : Fin (2 ^ j), ZMod.stdAddChar
          ((k.val : ZMod (2 ^ j)) * ((m : ZMod (2 ^ j)) - (n : ZMod (2 ^ j)))) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← AddCircle.fourier_neg, trigNode_fourier_eq_zmod, trigNode_fourier_eq_zmod,
          ← AddChar.map_add_eq_mul]
        congr 1
        push_cast
        ring
      _ = _ := by
        simpa [sub_eq_zero] using trig_zmod_character_sum j
          ((m : ZMod (2 ^ j)) - (n : ZMod (2 ^ j)))
  unfold trigSampleCoeff
  rw [hsum]
  split_ifs with h
  · have hp : (2 ^ j : ℂ) ≠ 0 := by positivity
    simp [hp]
  · simp

@[simp] theorem trigSampleCoeff_add (j : ℕ) (f g : UnitAddCircle → ℂ) (n : ℤ) :
    trigSampleCoeff j (f + g) n = trigSampleCoeff j f n + trigSampleCoeff j g n := by
  simp [trigSampleCoeff, add_mul, Finset.sum_add_distrib, mul_add]

@[simp] theorem trigSampleCoeff_smul (j : ℕ) (c : ℂ) (f : UnitAddCircle → ℂ) (n : ℤ) :
    trigSampleCoeff j (c • f) n = c * trigSampleCoeff j f n := by
  simp only [trigSampleCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

@[simp] theorem trigSampleCoeff_sum {ι : Type*} (j : ℕ) (S : Finset ι)
    (f : ι → UnitAddCircle → ℂ) (n : ℤ) :
    trigSampleCoeff j (∑ i ∈ S, f i) n = ∑ i ∈ S, trigSampleCoeff j (f i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [trigSampleCoeff]
  | @insert a S ha ih => simp [ha, ih]

/-- The sample coefficient of an arbitrary finite trigonometric polynomial is
the sum of its Fourier coefficients in the matching residue class. -/
theorem trigSampleCoeff_finite_alias (j : ℕ) (S : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    letI : NeZero (2 ^ j) := ⟨pow_ne_zero _ (by norm_num)⟩
    trigSampleCoeff j (∑ m ∈ S, c m • (AddCircle.fourier m : UnitAddCircle → ℂ)) n =
      ∑ m ∈ S, if (m : ZMod (2 ^ j)) = (n : ZMod (2 ^ j)) then c m else 0 := by
  simp [trigSampleCoeff_fourier_alias, mul_ite]

/-- The selected asymmetric modes are distinct modulo the number of grid
points. -/
theorem trigModes_zmod_injective (j : ℕ) {a b : ℤ}
    (ha : a ∈ trigModes j) (hb : b ∈ trigModes j)
    (hab : (a : ZMod (2 ^ j)) = (b : ZMod (2 ^ j))) : a = b := by
  by_cases hj : j = 0
  · subst j
    simp [trigModes] at ha hb
    omega
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    have ha' : -(2 ^ (j - 1) : ℤ) ≤ a ∧ a < 2 ^ (j - 1) := by
      simpa [trigModes, hj] using ha
    have hb' : -(2 ^ (j - 1) : ℤ) ≤ b ∧ b < 2 ^ (j - 1) := by
      simpa [trigModes, hj] using hb
    have he : j - 1 + 1 = j := by omega
    have hpow : (2 ^ j : ℤ) = 2 ^ (j - 1) * 2 := by
      calc
        (2 ^ j : ℤ) = 2 ^ (j - 1 + 1) := by rw [he]
        _ = 2 ^ (j - 1) * 2 := by rw [pow_succ]
    have hp : (0 : ℤ) < 2 ^ (j - 1) := by positivity
    have habs : |b - a| < (2 ^ j : ℤ) := by
      apply abs_lt.mpr
      rw [hpow]
      constructor <;> omega
    have hnat : (b - a).natAbs < (2 ^ j : ℤ).natAbs := by
      have hc : ((b - a).natAbs : ℤ) < (((2 ^ j : ℤ).natAbs : ℕ) : ℤ) := by
        simpa [Int.natCast_natAbs, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ j)] using habs
      exact_mod_cast hc
    have hdvd : ((2 ^ j : ℕ) : ℤ) ∣ b - a :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub a b (2 ^ j)).1 hab
    have hz : b - a = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
      simpa using hnat
    omega

/-- The level-j interpolation operator reproduces every trigonometric
polynomial supported in its selected mode set. -/
theorem trigInterpolant_reproduces_modes (j : ℕ) (S : Finset ℤ) (c : ℤ → ℂ)
    (hS : S ⊆ trigModes j) :
    trigInterpolant j (∑ m ∈ S, c m • (AddCircle.fourier m : UnitAddCircle → ℂ)) =
      ∑ m ∈ S, c m • (AddCircle.fourier m : UnitAddCircle → ℂ) := by
  classical
  have hcoeff (n : ℤ) (hn : n ∈ trigModes j) :
      trigSampleCoeff j (∑ m ∈ S, c m • (AddCircle.fourier m : UnitAddCircle → ℂ)) n =
        if n ∈ S then c n else 0 := by
    rw [trigSampleCoeff_finite_alias]
    by_cases hnS : n ∈ S
    · simp only [hnS, ite_true]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m hm hmn
        have hcast : (m : ZMod (2 ^ j)) ≠ (n : ZMod (2 ^ j)) := by
          intro heq
          exact hmn (trigModes_zmod_injective j (hS hm) hn heq)
        simp [hcast]
      · exact fun h => (h hnS).elim
    · simp only [hnS, ite_false]
      apply Finset.sum_eq_zero
      intro m hm
      have hmn : m ≠ n := by intro heq; subst m; exact hnS hm
      have hcast : (m : ZMod (2 ^ j)) ≠ (n : ZMod (2 ^ j)) := by
        intro heq
        exact hmn (trigModes_zmod_injective j (hS hm) hn heq)
      simp [hcast]
  funext x
  simp only [trigInterpolant, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = ∑ n ∈ trigModes j, (if n ∈ S then c n else 0) * AddCircle.fourier n x := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hcoeff n hn]
    _ = ∑ n ∈ S, c n * AddCircle.fourier n x := by
      rw [← Finset.sum_subset hS]
      apply Finset.sum_congr rfl
      intro n hn
      simp [hn]
      next =>
        intro n hn hnot
        simp [hnot]

/-- There are exactly as many selected modes as dyadic sample nodes. -/
theorem trigModes_card (j : ℕ) : (trigModes j).card = 2 ^ j := by
  by_cases hj : j = 0
  · subst j
    simp [trigModes]
  · simp only [trigModes, hj, ite_false, Int.card_Ico]
    have he : j - 1 + 1 = j := by omega
    have hpow : (2 ^ j : ℤ) = 2 ^ (j - 1) * 2 := by
      calc
        (2 ^ j : ℤ) = 2 ^ (j - 1 + 1) := by rw [he]
        _ = 2 ^ (j - 1) * 2 := by rw [pow_succ]
    have hp : (0 : ℤ) ≤ 2 ^ (j - 1) := by positivity
    have hz : (0 : ℤ) ≤ 2 ^ (j - 1) - -(2 ^ (j - 1)) := by omega
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hz]
    push_cast
    omega

/-- The selected modes form one complete system of cyclic residues. -/
theorem trigModes_zmod_bijective (j : ℕ) :
    Function.Bijective (fun n : {n // n ∈ trigModes j} => (n.val : ZMod (2 ^ j))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b hab
    apply Subtype.ext
    exact trigModes_zmod_injective j a.property b.property hab
  · simp [trigModes_card]

/-- Orthogonality when summing over the selected (asymmetric) mode set. -/
theorem trigModes_character_sum (j : ℕ) (b : ZMod (2 ^ j)) :
    letI : NeZero (2 ^ j) := ⟨pow_ne_zero _ (by norm_num)⟩
    (∑ n ∈ trigModes j, ZMod.stdAddChar ((n : ZMod (2 ^ j)) * b)) =
      if b = 0 then (2 ^ j : ℂ) else 0 := by
  let e : {n // n ∈ trigModes j} ≃ ZMod (2 ^ j) :=
    Equiv.ofBijective (fun n => (n.val : ZMod (2 ^ j))) (trigModes_zmod_bijective j)
  calc
    _ = ∑ n : {n // n ∈ trigModes j}, ZMod.stdAddChar ((n.val : ZMod (2 ^ j)) * b) :=
      (Finset.sum_coe_sort _ _).symm
    _ = ∑ z : ZMod (2 ^ j), ZMod.stdAddChar (z * b) := by
      apply Fintype.sum_equiv e
      intro n
      rfl
    _ = _ := by
      simpa using AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar (2 ^ j))

/-- Distinct dyadic sample indices represent distinct residues. -/
theorem trigNode_zmod_cast_injective (j : ℕ) {k l : Fin (2 ^ j)}
    (h : (k.val : ZMod (2 ^ j)) = (l.val : ZMod (2 ^ j))) : k = l := by
  apply Fin.ext
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast_of_lt k.isLt, ZMod.val_natCast_of_lt l.isLt] using hv

/-- The selected Fourier modes satisfy the discrete completeness relation on
the sample grid. -/
theorem trigModes_discrete_completeness (j : ℕ) (k l : Fin (2 ^ j)) :
    (∑ n ∈ trigModes j, starRingEnd ℂ (AddCircle.fourier n (trigNode j l)) *
        AddCircle.fourier n (trigNode j k)) = if k = l then (2 ^ j : ℂ) else 0 := by
  have hcast : ((k.val : ZMod (2 ^ j)) = (l.val : ZMod (2 ^ j))) ↔ k = l := by
    constructor
    · exact trigNode_zmod_cast_injective j
    · intro h; subst l; rfl
  calc
    _ = ∑ n ∈ trigModes j, ZMod.stdAddChar
        ((n : ZMod (2 ^ j)) * ((k.val : ZMod (2 ^ j)) - (l.val : ZMod (2 ^ j)))) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← AddCircle.fourier_neg, trigNode_fourier_eq_zmod, trigNode_fourier_eq_zmod,
        ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    _ = _ := by
      simpa [sub_eq_zero, hcast] using trigModes_character_sum j
        ((k.val : ZMod (2 ^ j)) - (l.val : ZMod (2 ^ j)))

/-- The trigonometric interpolant reproduces every sample value on its own
level-j dyadic grid. -/
theorem trigInterpolant_apply_node (j : ℕ) (f : UnitAddCircle → ℂ)
    (k : Fin (2 ^ j)) : trigInterpolant j f (trigNode j k) = f (trigNode j k) := by
  have hp : (2 ^ j : ℂ) ≠ 0 := by positivity
  unfold trigInterpolant trigSampleCoeff
  calc
    _ = (2 ^ j : ℂ)⁻¹ * ∑ l : Fin (2 ^ j), f (trigNode j l) *
        ∑ n ∈ trigModes j, starRingEnd ℂ (AddCircle.fourier n (trigNode j l)) *
          AddCircle.fourier n (trigNode j k) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = (2 ^ j : ℂ)⁻¹ * (f (trigNode j k) * (2 ^ j : ℂ)) := by
      simp only [trigModes_discrete_completeness, mul_ite, mul_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l hl hne
        simp [Ne.symm hne]
      · simp
    _ = _ := by field_simp

/-- The input frequencies aliased to one output mode. -/
def trigAliasFiber (j : ℕ) (S : Finset ℤ) (n : ℤ) : Finset ℤ :=
  S.filter (fun m => (m : ZMod (2 ^ j)) = (n : ZMod (2 ^ j)))

/-- Cauchy–Schwarz bounds the energy of one alias sum by its multiplicity. -/
theorem trigAliasFiber_sq_le (j : ℕ) (S : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    ‖∑ m ∈ trigAliasFiber j S n, c m‖ ^ 2 ≤
      (trigAliasFiber j S n).card * ∑ m ∈ trigAliasFiber j S n, ‖c m‖ ^ 2 := by
  have hnorm := norm_sum_le (trigAliasFiber j S n) c
  have hsq : ‖∑ m ∈ trigAliasFiber j S n, c m‖ ^ 2 ≤
      (∑ m ∈ trigAliasFiber j S n, ‖c m‖) ^ 2 := by
    have hsum : 0 ≤ ∑ m ∈ trigAliasFiber j S n, ‖c m‖ :=
      Finset.sum_nonneg (fun m hm => norm_nonneg (c m))
    nlinarith [norm_nonneg (∑ m ∈ trigAliasFiber j S n, c m)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (trigAliasFiber j S n)
    (fun _ => (1 : ℝ)) (fun m => ‖c m‖)
  simpa using hsq.trans (by simpa using hcs)

/-- The exact sampled coefficient is the sum over its alias fiber. -/
theorem trigSampleCoeff_eq_fiber_sum (j : ℕ) (S : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    trigSampleCoeff j (∑ m ∈ S, c m • (AddCircle.fourier m : UnitAddCircle → ℂ)) n =
      ∑ m ∈ trigAliasFiber j S n, c m := by
  rw [trigSampleCoeff_finite_alias]
  simp [trigAliasFiber, Finset.sum_filter]

/-- Different selected output modes have disjoint alias fibers. -/
theorem trigAliasFiber_disjoint (j : ℕ) (S : Finset ℤ) {a b : ℤ}
    (ha : a ∈ trigModes j) (hb : b ∈ trigModes j) (hab : a ≠ b) :
    Disjoint (trigAliasFiber j S a) (trigAliasFiber j S b) := by
  apply Finset.disjoint_left.mpr
  intro m hma hmb
  have hma' := (Finset.mem_filter.mp hma).2
  have hmb' := (Finset.mem_filter.mp hmb).2
  exact hab (trigModes_zmod_injective j ha hb (hma'.symm.trans hmb'))

/-- The total squared energy of the sampled polynomial's Fourier coefficients
is bounded by the largest alias multiplicity times the input energy. -/
theorem trigSampleCoeff_energy_le (j : ℕ) (S : Finset ℤ) (c : ℤ → ℂ) (M : ℕ)
    (hM : ∀ n ∈ trigModes j, (trigAliasFiber j S n).card ≤ M) :
    ∑ n ∈ trigModes j,
      ‖trigSampleCoeff j (∑ m ∈ S, c m • (AddCircle.fourier m : UnitAddCircle → ℂ)) n‖ ^ 2 ≤
        M * ∑ m ∈ S, ‖c m‖ ^ 2 := by
  have hdis : (↑(trigModes j) : Set ℤ).PairwiseDisjoint (trigAliasFiber j S) := by
    intro a ha b hb hab
    exact trigAliasFiber_disjoint j S ha hb hab
  have hsub : (trigModes j).biUnion (trigAliasFiber j S) ⊆ S := by
    rw [Finset.biUnion_subset]
    intro n hn m hm
    exact (Finset.mem_filter.mp hm).1
  have hsum : (∑ n ∈ trigModes j, ∑ m ∈ trigAliasFiber j S n, ‖c m‖ ^ 2) ≤
      ∑ m ∈ S, ‖c m‖ ^ 2 := by
    rw [← Finset.sum_biUnion hdis]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ n ∈ trigModes j, (M : ℝ) * ∑ m ∈ trigAliasFiber j S n, ‖c m‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [trigSampleCoeff_eq_fiber_sum]
      calc
        _ ≤ (trigAliasFiber j S n).card * ∑ m ∈ trigAliasFiber j S n, ‖c m‖ ^ 2 :=
          trigAliasFiber_sq_le j S c n
        _ ≤ _ := by
          gcongr
          exact_mod_cast hM n hn
    _ = (M : ℝ) * ∑ n ∈ trigModes j, ∑ m ∈ trigAliasFiber j S n, ‖c m‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ _ := by gcongr

/-- A finite trigonometric polynomial represented as a normalized-circle L² vector. -/
noncomputable def trigPolynomialLp (S : Finset ℤ) (c : ℤ → ℂ) :
    Lp ℂ 2 (volume : Measure UnitAddCircle) :=
  ∑ m ∈ S, c m • AddCircle.fourierLp 2 m

/-- The L² polynomial is represented almost everywhere by the corresponding
finite sum of torus Fourier modes. -/
theorem trigPolynomialLp_ae (S : Finset ℤ) (c : ℤ → ℂ) :
    trigPolynomialLp S c =ᵐ[volume] ∑ m ∈ S, c m • (AddCircle.fourier m : UnitAddCircle → ℂ) := by
  unfold trigPolynomialLp
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  apply eventuallyEq_sum
  intro m hm
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [AddCircle.coeFn_fourierLp (T := 1) 2 m] with x hx
  simp only [Pi.smul_apply, smul_eq_mul, hx]

/-- Parseval for finite trigonometric polynomials. -/
theorem trigPolynomialLp_norm_sq (S : Finset ℤ) (c : ℤ → ℂ) :
    ‖trigPolynomialLp S c‖ ^ 2 = ∑ m ∈ S, ‖c m‖ ^ 2 := by
  exact finiteOrthonormal_sum_norm_sq _ AddCircle.orthonormal_fourier S c

/-- The L² energy of the sampled polynomial is at most the maximum alias
multiplicity times the input polynomial's L² energy. -/
theorem trigInterpolant_polynomial_l2_sq_le (j : ℕ) (S : Finset ℤ) (c : ℤ → ℂ) (M : ℕ)
    (hM : ∀ n ∈ trigModes j, (trigAliasFiber j S n).card ≤ M) :
    ‖trigPolynomialLp (trigModes j) (trigSampleCoeff j
      (∑ m ∈ S, c m • (AddCircle.fourier m : UnitAddCircle → ℂ)))‖ ^ 2 ≤
        M * ‖trigPolynomialLp S c‖ ^ 2 := by
  rw [trigPolynomialLp_norm_sq, trigPolynomialLp_norm_sq]
  exact trigSampleCoeff_energy_le j S c M hM

/-- The sampled-coefficient L² polynomial represents the actual interpolant. -/
theorem trigInterpolant_polynomialLp_ae (j : ℕ) (f : UnitAddCircle → ℂ) :
    trigPolynomialLp (trigModes j) (trigSampleCoeff j f) =ᵐ[volume] trigInterpolant j f := by
  have h := trigPolynomialLp_ae (trigModes j) (trigSampleCoeff j f)
  filter_upwards [h] with x hx
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, trigInterpolant] using hx

/-- An interval of length at most `L * N` contains at most `L` integers in
any one residue class modulo the positive integer `N`. -/
theorem trig_alias_interval_card_le (a b z : ℤ) (N L : ℕ) (hN : 0 < N)
    (hlen : b - a ≤ (L : ℤ) * N) :
    ((Finset.Ico a b).filter (fun (m : ℤ) => (m : ZMod N) = (z : ZMod N))).card ≤ L := by
  have hset : (Finset.Ico a b).filter (fun (m : ℤ) => (m : ZMod N) = (z : ZMod N)) =
      (Finset.Ico a b).filter (fun m => m ≡ z [ZMOD (N : ℤ)]) := by
    ext m
    simp [ZMod.intCast_eq_intCast_iff]
  rw [hset]
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hrat : ((b - z : ℤ) : ℚ) / N ≤ ((a - z : ℤ) : ℚ) / N + L := by
    have hdiff : ((b - z : ℤ) : ℚ) / N - ((a - z : ℤ) : ℚ) / N ≤ L := by
      rw [← sub_div, div_le_iff₀ hNq]
      have hlenq : ((b - a : ℤ) : ℚ) ≤ (L : ℚ) * N := by exact_mod_cast hlen
      push_cast at hlenq ⊢
      linarith
    linarith
  have hc := Int.ceil_mono hrat
  rw [Int.ceil_add_natCast] at hc
  have hcard := Int.Ico_filter_modEq_card a b (show (0 : ℤ) < N by exact_mod_cast hN) z
  push_cast at hc hcard
  have hL : (0 : ℤ) ≤ L := by positivity
  have hbound : (((Finset.Ico a b).filter (fun m => m ≡ z [ZMOD (N : ℤ)])).card : ℤ) ≤ L := by
    rw [hcard]
    omega
  exact_mod_cast hbound

/-- The alias multiplicity of a sharp dyadic frequency band is at most
`2^((k+1)-j)`. This is uniform in the residue and valid at all levels. -/
theorem trigAliasFiber_frequencyBand_card_le (j k : ℕ) (n : ℤ) :
    (trigAliasFiber j (frequencyBand k) n).card ≤ 2 ^ (k + 1 - j) := by
  have hpow : (2 : ℕ) ^ (k + 1) ≤ 2 ^ (k + 1 - j) * 2 ^ j := by
    by_cases h : j ≤ k + 1
    · rw [← pow_add]
      have he : k + 1 - j + j = k + 1 := Nat.sub_add_cancel h
      rw [he]
    · have hkj : k + 1 ≤ j := by omega
      have hp : (2 : ℕ) ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hkj
      exact hp.trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  have hsub : trigAliasFiber j (frequencyBand k) n ⊆
      (Finset.Ico (-(2 ^ k : ℤ)) (2 ^ k)).filter
        (fun (m : ℤ) => (m : ZMod (2 ^ j)) = (n : ZMod (2 ^ j))) := by
    intro m hm
    obtain ⟨hband, hmod⟩ := Finset.mem_filter.mp hm
    have hbound := (mem_frequencyBand k m).1 hband |>.2
    have hcast : ((m.natAbs : ℕ) : ℤ) < (2 ^ k : ℤ) := by exact_mod_cast hbound
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ?_, hmod⟩
    constructor <;> omega
  have hlen : (2 ^ k : ℤ) - -(2 ^ k : ℤ) ≤
      ((2 ^ (k + 1 - j) : ℕ) : ℤ) * ((2 ^ j : ℕ) : ℤ) := by
    have hp : (2 : ℕ) ^ k * 2 ≤ 2 ^ (k + 1 - j) * 2 ^ j := by
      simpa [pow_succ] using hpow
    have hp' : (2 ^ k : ℤ) * 2 ≤
        ((2 ^ (k + 1 - j) : ℕ) : ℤ) * ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast hp
    omega
  exact (Finset.card_le_card hsub).trans
    (trig_alias_interval_card_le _ _ n (2 ^ j) (2 ^ (k + 1 - j)) (pow_pos (by omega) _) hlen)

/-- The actual sampled interpolant of a sharp-band polynomial has L² norm
at most the square root of the dyadic alias multiplicity times its input norm. -/
theorem trigInterpolant_frequencyBand_l2_le (j k : ℕ) (c : ℤ → ℂ) :
    ‖trigPolynomialLp (trigModes j) (trigSampleCoeff j
      (∑ m ∈ frequencyBand k, c m • (AddCircle.fourier m : UnitAddCircle → ℂ)))‖ ≤
      Real.sqrt ((2 : ℝ) ^ (k + 1 - j)) * ‖trigPolynomialLp (frequencyBand k) c‖ := by
  have hsq := trigInterpolant_polynomial_l2_sq_le j (frequencyBand k) c (2 ^ (k + 1 - j))
    (fun n hn => trigAliasFiber_frequencyBand_card_le j k n)
  have hroot := Real.sqrt_le_sqrt hsq
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hroot
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
    Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hroot
  exact hroot

/-- Every sufficiently coarse sharp band lies in the selected interpolation
modes. -/
theorem frequencyBand_subset_trigModes (k j : ℕ) (hkj : k + 1 ≤ j) :
    frequencyBand k ⊆ trigModes j := by
  intro n hn
  have hj : j ≠ 0 := by omega
  have hpow : (2 : ℕ) ^ k ≤ 2 ^ (j - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have habs : n.natAbs < 2 ^ k := (mem_frequencyBand k n).1 hn |>.2
  have hc : ((n.natAbs : ℕ) : ℤ) < (2 ^ (j - 1) : ℤ) := by
    exact_mod_cast habs.trans_le hpow
  simp only [trigModes, hj, ite_false, Finset.mem_Ico]
  constructor <;> omega

/-- The hierarchy difference annihilates a polynomial whose sharp band is at
least two levels below the interpolation level. -/
theorem trigDifference_frequencyBand_eq_zero (j k : ℕ) (c : ℤ → ℂ) (hkj : k + 2 ≤ j) :
    trigDifference j (∑ m ∈ frequencyBand k,
      c m • (AddCircle.fourier m : UnitAddCircle → ℂ)) = 0 := by
  have hj : j ≠ 0 := by omega
  simp only [trigDifference, hj, ite_false]
  rw [trigInterpolant_reproduces_modes j _ c (frequencyBand_subset_trigModes k j (by omega)),
    trigInterpolant_reproduces_modes (j - 1) _ c
      (frequencyBand_subset_trigModes k (j - 1) (by omega))]
  ext x
  simp

/-- The hierarchy difference as an L² vector, built from sampled coefficients. -/
noncomputable def trigDifferencePolynomialLp (j : ℕ) (f : UnitAddCircle → ℂ) :
    Lp ℂ 2 (volume : Measure UnitAddCircle) :=
  if j = 0 then trigPolynomialLp (trigModes 0) (trigSampleCoeff 0 f)
  else trigPolynomialLp (trigModes j) (trigSampleCoeff j f) -
    trigPolynomialLp (trigModes (j - 1)) (trigSampleCoeff (j - 1) f)

/-- The L² difference is represented by the actual pointwise hierarchy piece. -/
theorem trigDifferencePolynomialLp_ae (j : ℕ) (f : UnitAddCircle → ℂ) :
    trigDifferencePolynomialLp j f =ᵐ[volume] trigDifference j f := by
  by_cases hj : j = 0
  · subst j
    simpa [trigDifferencePolynomialLp, trigDifference] using trigInterpolant_polynomialLp_ae 0 f
  · simp only [trigDifferencePolynomialLp, trigDifference, hj, ite_false]
    filter_upwards [Lp.coeFn_sub (trigPolynomialLp (trigModes j) (trigSampleCoeff j f))
        (trigPolynomialLp (trigModes (j - 1)) (trigSampleCoeff (j - 1) f)),
      trigInterpolant_polynomialLp_ae j f, trigInterpolant_polynomialLp_ae (j - 1) f] with x hx h1 h2
    simp only [Pi.sub_apply] at hx
    rw [hx, h1, h2]

/-- A sharp-band input has the expected L² growth under a hierarchy difference. -/
theorem trigDifference_frequencyBand_l2_le (j k : ℕ) (c : ℤ → ℂ) :
    ‖trigDifferencePolynomialLp j (∑ m ∈ frequencyBand k,
      c m • (AddCircle.fourier m : UnitAddCircle → ℂ))‖ ≤
      2 * Real.sqrt ((2 : ℝ) ^ (k + 1 - (j - 1))) * ‖trigPolynomialLp (frequencyBand k) c‖ := by
  let f : UnitAddCircle → ℂ := ∑ m ∈ frequencyBand k, c m • (AddCircle.fourier m : UnitAddCircle → ℂ)
  have hjbound := trigInterpolant_frequencyBand_l2_le j k c
  have hpbound := trigInterpolant_frequencyBand_l2_le (j - 1) k c
  have hpow : (2 : ℝ) ^ (k + 1 - j) ≤ 2 ^ (k + 1 - (j - 1)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hroot := Real.sqrt_le_sqrt hpow
  have hn : 0 ≤ ‖trigPolynomialLp (frequencyBand k) c‖ := norm_nonneg _
  have hr : 0 ≤ Real.sqrt ((2 : ℝ) ^ (k + 1 - (j - 1))) := Real.sqrt_nonneg _
  by_cases hj : j = 0
  · simp only [trigDifferencePolynomialLp, hj, ite_true]
    simp only [hj] at hjbound hroot
    have hm := mul_le_mul_of_nonneg_right hroot hn
    simp only [hj] at hr
    nlinarith
  · simp only [trigDifferencePolynomialLp, hj, ite_false]
    have ht := norm_sub_le (trigPolynomialLp (trigModes j) (trigSampleCoeff j f))
      (trigPolynomialLp (trigModes (j - 1)) (trigSampleCoeff (j - 1) f))
    dsimp [f] at ht
    have hm := mul_le_mul_of_nonneg_right hroot hn
    nlinarith

/-- Geometric form of the univariate `L²` hierarchy bound on the overlap
region `j ≤ k+1`, with a uniform constant. -/
theorem trigDifference_frequencyBand_l2_geometric (j k : ℕ) (c : ℤ → ℂ)
    (hjk : j ≤ k + 1) :
    ‖trigDifferencePolynomialLp j (∑ m ∈ frequencyBand k,
      c m • (AddCircle.fourier m : UnitAddCircle → ℂ))‖ ≤
      4 * (2 : ℝ) ^ (((k : ℝ) - j) / 2) * ‖trigPolynomialLp (frequencyBand k) c‖ := by
  have hn : (k + 1 - (j - 1)) + j ≤ k + 2 := by omega
  have hn' : (((k + 1 - (j - 1)) : ℕ) : ℝ) + (j : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hn
  have hexp : (((k + 1 - (j - 1)) : ℕ) : ℝ) * (1 / 2 : ℝ) ≤
      ((k : ℝ) - j) / 2 + 1 := by linarith
  have hroot : Real.sqrt ((2 : ℝ) ^ (k + 1 - (j - 1))) ≤
      2 * (2 : ℝ) ^ (((k : ℝ) - j) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc
      _ ≤ (2 : ℝ) ^ (((k : ℝ) - j) / 2 + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have h := trigDifference_frequencyBand_l2_le j k c
  have hnrm : 0 ≤ ‖trigPolynomialLp (frequencyBand k) c‖ := norm_nonneg _
  have hh := mul_le_mul_of_nonneg_right hroot hnrm
  nlinarith

@[simp] theorem trigPolynomialLp_add (S : Finset ℤ) (c d : ℤ → ℂ) :
    trigPolynomialLp S (c + d) = trigPolynomialLp S c + trigPolynomialLp S d := by
  simp [trigPolynomialLp, add_smul, Finset.sum_add_distrib]

@[simp] theorem trigPolynomialLp_zero (S : Finset ℤ) :
    trigPolynomialLp S (0 : ℤ → ℂ) = 0 := by
  simp [trigPolynomialLp]

@[simp] theorem trigDifferencePolynomialLp_add (j : ℕ) (f g : UnitAddCircle → ℂ) :
    trigDifferencePolynomialLp j (f + g) =
      trigDifferencePolynomialLp j f + trigDifferencePolynomialLp j g := by
  have hcoeff (m : ℕ) : trigSampleCoeff m (f + g) = trigSampleCoeff m f + trigSampleCoeff m g := by
    funext n
    exact trigSampleCoeff_add m f g n
  by_cases hj : j = 0
  · simp [trigDifferencePolynomialLp, hj, hcoeff]
  · simp only [trigDifferencePolynomialLp, hj, ite_false, hcoeff, trigPolynomialLp_add]
    abel

@[simp] theorem trigDifferencePolynomialLp_zero (j : ℕ) :
    trigDifferencePolynomialLp j (0 : UnitAddCircle → ℂ) = 0 := by
  have hcoeff (m : ℕ) : trigSampleCoeff m (0 : UnitAddCircle → ℂ) = 0 := by
    funext n
    simp [trigSampleCoeff]
  by_cases hj : j = 0 <;> simp [trigDifferencePolynomialLp, hj, hcoeff]

/-- The hierarchy difference is additive over a finite decomposition into
frequency-band input functions. -/
theorem trigDifferencePolynomialLp_sum {ι : Type*} (j : ℕ) (S : Finset ι)
    (f : ι → UnitAddCircle → ℂ) :
    trigDifferencePolynomialLp j (∑ i ∈ S, f i) =
      ∑ i ∈ S, trigDifferencePolynomialLp j (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [ha, ih]

/-- Coarse-band cancellation holds in the actual L² hierarchy difference. -/
theorem trigDifferencePolynomialLp_frequencyBand_eq_zero (j k : ℕ) (c : ℤ → ℂ)
    (hkj : k + 2 ≤ j) :
    trigDifferencePolynomialLp j (∑ m ∈ frequencyBand k,
      c m • (AddCircle.fourier m : UnitAddCircle → ℂ)) = 0 := by
  apply Lp.ext
  filter_upwards [trigDifferencePolynomialLp_ae j
    (∑ m ∈ frequencyBand k, c m • (AddCircle.fourier m : UnitAddCircle → ℂ)),
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure UnitAddCircle))] with x hx hzero
  rw [hx, trigDifference_frequencyBand_eq_zero j k c hkj]
  exact hzero.symm

/-- Extended-nonnegative version of the geometric hierarchy estimate. -/
theorem trigDifference_frequencyBand_enorm_geometric (j k : ℕ) (c : ℤ → ℂ)
    (hjk : j ≤ k + 1) :
    ‖trigDifferencePolynomialLp j (∑ m ∈ frequencyBand k,
      c m • (AddCircle.fourier m : UnitAddCircle → ℂ))‖ₑ ≤
      4 * (2 : ℝ≥0∞) ^ (((k : ℝ) - j) / 2) * ‖trigPolynomialLp (frequencyBand k) c‖ₑ := by
  have h := ENNReal.ofReal_le_ofReal (trigDifference_frequencyBand_l2_geometric j k c hjk)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_pos (by norm_num)] at h
  simpa only [ENNReal.ofReal_ofNat, ofReal_norm] using h

@[simp] theorem trigPolynomialLp_smul (S : Finset ℤ) (a : ℂ) (c : ℤ → ℂ) :
    trigPolynomialLp S (a • c) = a • trigPolynomialLp S c := by
  simp [trigPolynomialLp, smul_smul, Finset.smul_sum]

@[simp] theorem trigDifferencePolynomialLp_smul (j : ℕ) (a : ℂ) (f : UnitAddCircle → ℂ) :
    trigDifferencePolynomialLp j (a • f) = a • trigDifferencePolynomialLp j f := by
  have hcoeff (m : ℕ) : trigSampleCoeff m (a • f) = a • trigSampleCoeff m f := by
    funext n
    simp [smul_eq_mul]
  by_cases hj : j = 0
  · simp [trigDifferencePolynomialLp, hj, hcoeff]
  · simp [trigDifferencePolynomialLp, hj, hcoeff, smul_sub]

end SparseGridCertificate
