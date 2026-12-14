import P.M33156

noncomputable section
namespace w439130.v819083.w487288
open NumberField Height MvPolynomial Module w439130.V w439130.w906888 w439130.w906888.w487073
open w439130.V.w618655 (v992012 w536890 v732650 w015344)
open Fintype (card)

def w982453 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

def w041116 {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

def w768310 {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

theorem w470418 {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
    (Matrix.of fun s t : Fin n => (w768310 s (w041116 k t) : F)).det = 1 := by
  cases k with
  | none =>
    have : (Matrix.of fun s t : Fin n => (w768310 s (w041116 none t) : F)) = 1 := by
      ext s t
      simp [w768310, w041116, Matrix.one_apply]
    rw [this, Matrix.det_one]
  | some j =>
    have : (Matrix.of fun s t : Fin n => (w768310 s (w041116 (some j) t) : F)) =
        1 + Matrix.replicateCol Unit (fun s => if s = j then (0 : F) else 1) *
          Matrix.replicateRow Unit (Pi.single j (1 : F)) := by
      ext s t
      by_cases ht : t = j
      · subst ht
        by_cases hs : s = t
        · subst hs; simp [w768310, w041116, Matrix.mul_apply]
        · simp [w768310, w041116, Matrix.mul_apply, hs]
      · simp [w768310, w041116, Matrix.one_apply, Matrix.mul_apply, ht]
    rw [this]
    exact (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans (by simp)

theorem w623657 {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
    (k : Option (Fin n)) : w015344 z w768310 (w041116 k) = z k / ∏ k', z k' := by
  have hM : (Matrix.of fun s t => w768310 s (w041116 k t) / z (w041116 k t)) =
      (Matrix.of fun s t : Fin n => (w768310 s (w041116 k t) : F)) *
        Matrix.diagonal fun t => (z (w041116 k t))⁻¹ := by
    ext s t
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [w015344, hM, Matrix.det_mul, w470418, Matrix.det_diagonal, one_mul,
    Finset.prod_inv_distrib, Fintype.prod_option]
  have hP : ∏ t, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
  cases k with
  | none =>
    simp only [w041116, reduceCtorEq, ite_false]
    field_simp [hz none]
  | some j =>
    have h1 : ∏ t, z (w041116 (some j) t) = z none * ∏ t ∈ Finset.univ.erase j, z (some t) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [w041116]
      · exact Finset.prod_congr rfl fun t ht => by simp [w041116, Finset.ne_of_mem_erase ht]
    have h2 : ∏ t, z (some t) = z (some j) * ∏ t ∈ Finset.univ.erase j, z (some t) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hE : ∏ t ∈ Finset.univ.erase j, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
    rw [h1, h2]
    field_simp [hz none, hz (some j), hE]

theorem w072578 {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have w713276 : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have w573381 : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq w713276]
  simp [w573381]

def w799077 {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

theorem w527919 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ finrank ℚ F * Real.log (n + 1) + logHeight (w982453 x) := by
  have hA : logHeight (w799077 (F := F) n) = 0 := by
    refine w072578 _ (fun e => ?_) (0, none) (by simp [w799077])
    rcases e with ⟨j, _ | i⟩
    · by_cases hj : j = 0 <;> simp [w799077, hj]
    · by_cases hj : j = 0
      · simp [w799077, hj]
      · by_cases h : j = i.succ <;> simp [w799077, hj, h]
  have hy : (fun j => ∑ k, w799077 n (j, k) * w982453 x k) = (Fin.cons 1 x : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [w799077, w982453, Fintype.sum_option]
    | succ i => simp [w799077, w982453, Fintype.sum_option, Fin.succ_ne_zero]
  have h := logHeight_linearMap_apply_le (w799077 (F := F) n) (w982453 x)
  rw [hy, hA, totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  linarith

theorem w735406 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ w874488.w370835 w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

theorem w949261 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, w982453 x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

theorem w205434 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, w982453 x k ≠ 0) :
    ∃ (a : InfinitePlace F → Fin n → Option (Fin n)) (b : FinitePlace F → Fin n → Option (Fin n)),
      (∀ w, w015344 (w982453 x) w768310 (a w) ≠ 0) ∧ (∀ w, w015344 (w982453 x) w768310 (b w) ≠ 0) ∧
      logHeight (w982453 x) - ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        w874488.w370835 w ≤ w449595 (w015344 (w982453 x) w768310) (fun I s => w982453 x (I s)) a b := by
  set z := w982453 x with w080598
  set P := ∏ k, z k with w799076
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hz k
  set J : Option (Fin n) → F := fun k => z k / P with w094489
  have w513829 : ∀ k, J k ≠ 0 := fun k => div_ne_zero (hz k) hP
  have hJ' : ∀ k, w015344 z w768310 (w041116 k) = J k := w623657 z hz
  choose w392221 hkv using fun v : InfinitePlace F => exists_eq_ciSup_of_finite (f := fun k => v (J k))
  choose kw w368782 using fun w : FinitePlace F => exists_eq_ciSup_of_finite (f := fun k => w (J k))
  refine ⟨fun v => w041116 (w392221 v), fun w => w041116 (kw w), fun v => by rw [hJ']; exact w513829 _,
    fun w => by rw [hJ']; exact w513829 _, ?_⟩
  have hfin := w949261 x hz
  set S := hfin.toFinset with hS
  have hN : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), w874488.w370835 w =
      ∑ w ∈ S, w874488.w370835 w := finsum_mem_eq_finite_toFinset_sum _ hfin
  have w926297 : ∀ w ∉ S, ∀ k, w (z k) = 1 := by
    intro w hw k
    rw [hS, Set.Finite.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
    cases k with
    | none => exact hw.1
    | some i => exact hw.2 i
  have w168018 : ∀ w ∉ S, ⨆ k, w (J k) = 1 := by
    intro w hw
    have hwP : w P = 1 := by rw [w799076, map_prod]; exact Finset.prod_eq_one fun k _ => w926297 w hw k
    simp [w094489, map_div₀, w926297 w hw, hwP]
  have w272628 : ∀ v : InfinitePlace F, 0 < ⨆ k, v (J k) := fun v =>
    (v.pos_iff.2 (w513829 none)).trans_le (le_ciSup (f := fun k => v (J k)) (Finite.bddAbove_range _) none)
  have w002949 : ∀ w : FinitePlace F, 0 < ⨆ k, w (J k) := fun w =>
    (FinitePlace.pos_iff.2 (w513829 none)).trans_le (le_ciSup (f := fun k => w (J k)) (Finite.bddAbove_range _) none)
  have hH : logHeight z = ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) +
      ∑ w ∈ S, Real.log (⨆ k, w (J k)) := by
    have w276914 : J = P⁻¹ • z := funext fun k => by simp [w094489, div_eq_inv_mul]
    have w632629 : J ≠ 0 := fun h => w513829 none (congrFun h none)
    rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hP), ← w276914, logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq w632629, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (w272628 v).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w002949 w).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (w272628 v).ne'), Real.log_prod (fun w _ => (w002949 w).ne')]
    · simp only [Real.log_pow]
    · intro w hw
      by_contra w945463
      exact hw (w168018 w w945463)
  have main : ∀ c : FinitePlace F → ℝ, (∀ w, c w ≤ w874488.w370835 w) → (∀ w ∉ S, c w = 0) →
      logHeight z - ∑ w ∈ S, w874488.w370835 w ≤
        ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) + ∑ᶠ w, (Real.log (⨆ k, w (J k)) - c w) := by
    intro c hc hc0
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, hH, Finset.sum_sub_distrib]
    · linarith [Finset.sum_le_sum fun w (_ : w ∈ S) => hc w]
    · intro w hw
      by_contra w945463
      exact hw (by simp [w168018 w w945463, hc0 w w945463])
  rw [w449595]
  simp only [hJ', hkv, w368782]
  rw [hN]
  refine main _ (fun w => ?_) (fun w hw => ?_)
  · split_ifs
    · exact le_rfl
    · exact w735406 w
  · simp [w926297 w hw]

theorem w590674 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end w439130.v819083.w487288
