import SparseGridCertificate.TensorSamplingBands
import SparseGridCertificate.TensorMaximalPower

open MeasureTheory
open scoped ENNReal TorusHaar

namespace SparseGridCertificate

private abbrev X (d : ℕ) := UnitAddTorus (Fin (d + 1))
private abbrev Line := EuclideanSpace ℝ (Fin 1)

theorem torusAxisCoordinates_symm_update {d : ℕ} (i : Fin (d + 1)) (x : X d) (z : CircleTorus) :
    (torusAxisCoordinates i).symm (z, (torusAxisCoordinates i x).2) = Function.update x i (z 0) := by
  funext j
  change (MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) i).symm
    (z 0, fun k => x (i.succAbove k)) j = _
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  induction j using i.succAboveCases with
  | x => simp
  | p k => simp [Fin.succAbove_ne]

private theorem torusAxisMax_eq_rational {d : ℕ} (i : Fin (d + 1)) (G : X d → ℝ≥0∞) (x : X d) :
    torusAxisMax i G x = rationalIntervalMax
      (fun y : Line => G (Function.update x i (Torus.quotientProj y 0)))
      (torusCoordinateLift (fun _ => x i)) := by
  unfold torusAxisMax torusCoordinateMax
  simp only [Function.comp_apply, torusAxisCoordinates_symm_update]
  rfl

private theorem torusAxisMax_mono_at {d : ℕ} (i : Fin (d + 1)) {G H : X d → ℝ≥0∞} (x : X d)
    (h : ∀ y, G (Function.update x i y) ≤ H (Function.update x i y)) : torusAxisMax i G x ≤ torusAxisMax i H x := by
  rw [torusAxisMax_eq_rational, torusAxisMax_eq_rational]
  unfold rationalIntervalMax
  apply iSup_mono
  intro a
  apply iSup_mono
  intro b
  apply Set.indicator_le_indicator
  exact mul_le_mul_right (lintegral_mono fun y => h _) _

private theorem torusAxisMax_update_other {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j)
    (G : X d → ℝ≥0∞) (x : X d) (u : UnitAddCircle) :
    torusAxisMax i G (Function.update x j u) = torusAxisMax i (fun z => G (Function.update z j u)) x := by
  rw [torusAxisMax_eq_rational, torusAxisMax_eq_rational, Function.update_of_ne hij]
  congr 1
  funext y
  rw [Function.update_comm hij.symm]

private theorem torusAxisPeetre_mono {d : ℕ} (i : Fin (d + 1)) (k : ℕ) (a : ℝ)
    {G H : X d → ℝ≥0∞} (h : ∀ x, G x ≤ H x) (x : X d) : torusAxisPeetre i k a G x ≤ torusAxisPeetre i k a H x :=
  iSup_mono fun _ => mul_le_mul_left (h _) _

private theorem torusAxesPeetre_mono {d : ℕ} (is : List (Fin (d + 1))) (k : Fin (d + 1) → ℕ) (a : ℝ)
    {G H : X d → ℝ≥0∞} (h : ∀ x, G x ≤ H x) (x : X d) : torusAxesPeetre is k a G x ≤ torusAxesPeetre is k a H x := by
  induction is generalizing x with
  | nil => exact h x
  | cons i is ih => exact torusAxisPeetre_mono i (k i) a ih x

private theorem torusAxisPeetre_const_mul {d : ℕ} (i : Fin (d + 1)) (k : ℕ) (a : ℝ)
    (C : ℝ≥0∞) (G : X d → ℝ≥0∞) : torusAxisPeetre i k a (fun x => C * G x) = fun x => C * torusAxisPeetre i k a G x := by
  funext x
  simp only [torusAxisPeetre, ENNReal.mul_iSup, mul_assoc]

private theorem torusAxesPeetre_const_mul {d : ℕ} (is : List (Fin (d + 1))) (k : Fin (d + 1) → ℕ) (a : ℝ)
    (C : ℝ≥0∞) (G : X d → ℝ≥0∞) :
    torusAxesPeetre is k a (fun x => C * G x) = fun x => C * torusAxesPeetre is k a G x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change torusAxisPeetre i (k i) a (torusAxesPeetre is k a (fun x => C * G x)) = _
    rw [ih, torusAxisPeetre_const_mul]
    rfl

private theorem torusAxisPeetre_comm {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j) (ki kj : ℕ) (a : ℝ)
    (G : X d → ℝ≥0∞) :
    torusAxisPeetre i ki a (torusAxisPeetre j kj a G) = torusAxisPeetre j kj a (torusAxisPeetre i ki a G) := by
  funext x
  simp only [torusAxisPeetre, ENNReal.iSup_mul, Function.update_of_ne hij, Function.update_of_ne hij.symm]
  rw [iSup_comm]
  congr 1
  funext y
  congr 1
  funext z
  rw [Function.update_comm hij, mul_right_comm]

private theorem torusAxisPeetre_axesPeetre_comm {d : ℕ} {i : Fin (d + 1)} (is : List (Fin (d + 1)))
    (hi : i ∉ is) (k : Fin (d + 1) → ℕ) (a : ℝ) (G : X d → ℝ≥0∞) :
    torusAxisPeetre i (k i) a (torusAxesPeetre is k a G) = torusAxesPeetre is k a (torusAxisPeetre i (k i) a G) := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    have hj : i ≠ j := fun he => hi (List.mem_cons.mpr (Or.inl he))
    change torusAxisPeetre i (k i) a (torusAxisPeetre j (k j) a (torusAxesPeetre is k a G)) =
      torusAxisPeetre j (k j) a (torusAxesPeetre is k a (torusAxisPeetre i (k i) a G))
    rw [torusAxisPeetre_comm hj, ih (fun h => hi (List.mem_cons_of_mem _ h))]

private theorem torusAxisPeetre_max_le_max_peetre {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j)
    (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (G : X d → ℝ≥0∞) (x : X d) :
    torusAxisPeetre j k a (torusAxisMax i G) x ≤ torusAxisMax i (torusAxisPeetre j k a G) x := by
  unfold torusAxisPeetre
  apply iSup_le
  intro y
  let w := coordinatePeetreWeight k a (torusCoordinateLift (fun _ => x j)) y
  let u := Torus.quotientProj y 0
  have hw : w ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos_of_nonneg
    (zero_lt_one.trans_le le_self_add) ha).ne'
  rw [torusAxisMax_update_other hij, mul_comm, ← congrFun (torusAxisMax_const_mul i hw _) x]
  apply torusAxisMax_mono_at i x
  intro v
  rw [mul_comm]
  change G (Function.update (Function.update x i v) j u) * w ≤ _
  apply le_iSup_of_le y
  rw [Function.update_of_ne hij.symm]

private theorem torusAxesPeetre_max_le_max_axesPeetre {d : ℕ} {i : Fin (d + 1)}
    (is : List (Fin (d + 1))) (hi : i ∉ is) (k : Fin (d + 1) → ℕ) {a : ℝ} (ha : 0 ≤ a)
    (G : X d → ℝ≥0∞) (x : X d) :
    torusAxesPeetre is k a (torusAxisMax i G) x ≤ torusAxisMax i (torusAxesPeetre is k a G) x := by
  induction is generalizing x with
  | nil => exact le_rfl
  | cons j is ih =>
    have hj : i ≠ j := fun he => hi (List.mem_cons.mpr (Or.inl he))
    have his : i ∉ is := fun h => hi (List.mem_cons_of_mem _ h)
    exact (torusAxisPeetre_mono j (k j) a (ih his) x).trans
      (torusAxisPeetre_max_le_max_peetre hj (k j) ha (torusAxesPeetre is k a G) x)

private theorem torusAxisPeetre_pow_le_max {d : ℕ} (i : Fin (d + 1)) (k : ℕ) (s σ : ℝ) (M : ℕ)
    (hs : 1 < s) (hσ : 1 < σ) (hM : s ≤ M) (g : X d → ℂ) (hg : TorusHasAxisBand i k g) (x : X d) :
    torusAxisPeetre i k s (fun z => ‖g z‖ₑ ^ σ) x ≤
      periodicPeetreConst (Fin 1) M s σ * torusAxisMax i (fun z => ‖g z‖ₑ ^ σ) x := by
  let E := torusAxisCoordinates i
  let G := fun z : X d => ‖g z‖ₑ ^ σ
  obtain ⟨c, hc⟩ := hg x
  unfold torusAxisPeetre
  apply iSup_le
  intro y
  have h := circleBandPolynomial_weighted_le k M hs hσ hM c (torusCoordinateLift (fun _ => x i)) y
  simp_rw [← hc] at h
  refine h.trans (mul_le_mul_right ?_ _)
  have he := maximalFunction_le_torusCoordinateMax (G ∘ E.symm) (E x)
  dsimp only [E] at he
  simp only [Function.comp_apply, torusAxisCoordinates_symm_update] at he
  exact he

private theorem torusAxesPeetre_pow_le_axesMax {d : ℕ} (is : List (Fin (d + 1))) (hi : is.Nodup)
    (k : Fin (d + 1) → ℕ) (s σ : ℝ) (M : ℕ) (hs : 1 < s) (hσ : 1 < σ) (hM : s ≤ M)
    (g : X d → ℂ) (hg : ∀ i ∈ is, TorusHasAxisBand i (k i) g) (x : X d) :
    torusAxesPeetre is k s (fun z => ‖g z‖ₑ ^ σ) x ≤
      (periodicPeetreConst (Fin 1) M s σ) ^ is.length * torusAxesMax is (fun z => ‖g z‖ₑ ^ σ) x := by
  let G := fun z : X d => ‖g z‖ₑ ^ σ
  let C := periodicPeetreConst (Fin 1) M s σ
  have hC : C ≠ ∞ := periodicPeetreConst_ne_top (d := Fin 1) _ (by simpa using hs) hσ
  induction is generalizing x with
  | nil => simp [torusAxesPeetre, torusAxesMax]
  | cons i is ih =>
    have hi' := (List.nodup_cons.mp hi).1
    have ih' := ih (List.nodup_cons.mp hi).2 (fun j hj => hg j (List.mem_cons_of_mem _ hj))
    change torusAxisPeetre i (k i) s (torusAxesPeetre is k s G) x ≤
      C ^ (is.length + 1) * torusAxisMax i (torusAxesMax is G) x
    rw [torusAxisPeetre_axesPeetre_comm is hi']
    calc
      _ ≤ torusAxesPeetre is k s (fun z => C * torusAxisMax i G z) x :=
        torusAxesPeetre_mono is k s (torusAxisPeetre_pow_le_max i (k i) s σ M hs hσ hM g (hg i List.mem_cons_self)) x
      _ = C * torusAxesPeetre is k s (torusAxisMax i G) x := by rw [torusAxesPeetre_const_mul]
      _ ≤ C * torusAxisMax i (torusAxesPeetre is k s G) x :=
        mul_le_mul_right (torusAxesPeetre_max_le_max_axesPeetre is hi' k (zero_lt_one.trans hs).le G x) C
      _ ≤ C * torusAxisMax i (fun z => C ^ is.length * torusAxesMax is G z) x :=
        mul_le_mul_right (torusAxisMax_mono_at i x (fun y => ih' _)) C
      _ = _ := by
        rw [torusAxisMax_const_mul i (ENNReal.pow_ne_top hC), pow_succ]
        ac_rfl

private theorem torusAxesPeetre_rpow {d : ℕ} (is : List (Fin d)) (k : Fin d → ℕ) (a : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (G : UnitAddTorus (Fin d) → ℝ≥0∞) (x : UnitAddTorus (Fin d)) :
    torusAxesPeetre is k a G x ^ σ = torusAxesPeetre is k (a * σ) (fun z => G z ^ σ) x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    change torusAxisPeetre i (k i) a (torusAxesPeetre is k a G) x ^ σ =
      torusAxisPeetre i (k i) (a * σ) (torusAxesPeetre is k (a * σ) (fun z => G z ^ σ)) x
    simp only [torusAxisPeetre, ENNReal.iSup_rpow_of_pos hσ, ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ih,
      coordinatePeetreWeight, ENNReal.inv_rpow, ← ENNReal.rpow_mul]

/-- Independent sharp bands in the given axes suffice for product Peetre
control by the corresponding strong maximal function. -/
theorem torusAxesPeetre_le_maxPower {d : ℕ} (is : List (Fin (d + 1))) (hi : is.Nodup)
    (k : Fin (d + 1) → ℕ) (a σ : ℝ) (M : ℕ) (hs : 1 < a * σ) (hσ : 1 < σ) (hM : a * σ ≤ M)
    (g : X d → ℂ) (hg : ∀ i ∈ is, TorusHasAxisBand i (k i) g) (x : X d) :
    torusAxesPeetre is k a (fun z => ‖g z‖ₑ) x ≤
      (periodicPeetreConst (Fin 1) M (a * σ) σ ^ is.length) ^ σ⁻¹ *
        torusAxesMaxPower is σ (fun z => ‖g z‖ₑ) x := by
  have hp := zero_lt_one.trans hσ
  have h := torusAxesPeetre_pow_le_axesMax is hi k (a * σ) σ M hs hσ hM g hg x
  rw [← torusAxesPeetre_rpow is k a hp] at h
  have hh := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hp.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le)] at hh
  exact hh

end SparseGridCertificate
