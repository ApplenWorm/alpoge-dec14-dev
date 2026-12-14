import P.M21329

noncomputable section
namespace w439130.V.w121505
open w351061 NumberField Height MvPolynomial Module w439130.V.w618655
open Fintype (card)

namespace w010373

private theorem w890159 (h k x : ℕ) : w719260 (h + k) x = w719260 h (w719260 k x) := by
  induction h with
  | zero => simp [w351061.w719260]
  | succ h ih => rw [Nat.add_right_comm, w351061.w719260, ih, w351061.w719260]

private theorem w834081 (h : ℕ) : Monotone (w719260 h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

private theorem w742445 (h x : ℕ) : x ≤ w719260 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

private theorem w756252 (h x : ℕ) : w719260 h x + 1 ≤ w719260 h (x + 1) := by
  induction h with
  | zero => simp [w351061.w719260]
  | succ h ih =>
    rw [w351061.w719260, w351061.w719260]
    calc 2 ^ w719260 h x + 1 ≤ 2 ^ w719260 h x * 2 := by have := Nat.one_le_two_pow (n := w719260 h x); omega
      _ = 2 ^ (w719260 h x + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ w719260 h (x + 1) := Nat.pow_le_pow_right   (by norm_num) ih

private theorem w222393 (h x : ℕ) : 2 * w719260 (h + 1) x ≤ w719260 (h + 1) (x + 1) := by
  rw [w351061.w719260, w351061.w719260]
  calc 2 * 2 ^ w719260 h x = 2 ^ (w719260 h x + 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 ^ w719260 h (x + 1) := Nat.pow_le_pow_right (by norm_num) (w756252 h x)

private def top (n d β : ℕ) : ℕ := 10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)

private theorem w554866 (n d β : ℕ) : w160121 (n + d) β ≤ w719260 5 (top n d β) := by
  unfold w160121 top
  rw [show (5 : ℕ) = 4 + 1 from rfl, w890159]
  refine w834081 4 ?_
  calc 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * (β + 1) ≤ 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * 2 ^ (β + 1) :=
        Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := (pow_add _ _ _).symm
    _ = w719260 1 (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := rfl

private theorem w340192 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    top n d (2 * (g + 1)) + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (n + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (n + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold top
  nlinarith

private theorem w367827 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    w160121 (n + d) (2 * (g + 1)) ≤ w642877 g :=
  (w554866 n d _).trans (w834081 5 (by have := w340192 hn hd; omega))

private theorem w554646 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    2 * (d * (n + 1) + w160121 (n + d) (2 * (g + 1))) ≤ w642877 g := by
  set A := top n d (2 * (g + 1)) with hA
  have hT := w554866 n d (2 * (g + 1))
  rw [← hA] at hT
  have w740289 : d * (n + 1) ≤ w719260 5 A := by
    have : d * (n + 1) ≤ A := by
      rw [hA]; unfold top
      have h1 : d * (n + 1) ≤ (n + d + 1) ^ 3 :=
        calc d * (n + 1) ≤ (n + d + 1) * (n + d + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = (n + d + 1) ^ 2 := by ring
          _ ≤ (n + d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact this.trans (w742445 5 A)
  have h4 : 4 * w719260 5 A ≤ w719260 5 (A + 2) := by
    have h1 := w222393 4 A
    have h2 := w222393 4 (A + 1)
    have h3 : 2 * w719260 5 A ≤ w719260 5 (A + 1) := h1
    have w977972 : 2 * w719260 5 (A + 1) ≤ w719260 5 (A + 2) := h2
    omega
  have hB : w719260 5 (A + 2) ≤ w642877 g := w834081 5 (w340192 hn hd)
  set T := w719260 5 A
  set S := w160121 (n + d) (2 * (g + 1))
  omega

private theorem w379076 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)), R.support ⊆ s →
      ∑ a ∈ R.support, (R.coeff a).natAbs = ∑ a ∈ s, (R.coeff a).natAbs := fun R s h =>
    Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [key (P + Q) (P.support ∪ Q.support) support_add, key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem w981166 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private theorem w115504 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    ∑ a ∈ (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).support,
      ((1 + ∑ i, X (f i) : MvPolynomial σ ℤ).coeff a).natAbs ≤ n + 1 := by
  classical
  let c : MvPolynomial σ ℤ → ℕ := fun P => ∑ a ∈ P.support, (P.coeff a).natAbs
  have hsum : c (∑ i, X (f i)) ≤ ∑ i, c (X (f i)) :=
    Finset.le_sum_of_subadditive c (by simp [c]) (w379076) _ _
  have hX : ∀ i, c (X (f i)) = 1 := fun i => by simp [c, support_X]
  have h1 : c 1 = 1 := by simp [c]
  calc c (1 + ∑ i, X (f i)) ≤ c 1 + c (∑ i, X (f i)) := w379076 _ _
    _ ≤ 1 + ∑ i, c (X (f i)) := by rw [h1]; exact Nat.add_le_add_left hsum 1
    _ = n + 1 := by simp [hX, add_comm]

private theorem w545451 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]

private theorem w004384 {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    v992012 b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) :=
  ⟨(w545451 f).trans (by omega),
    (w115504 f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩

private theorem w721313 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : v992012 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem w091847 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this

private def w514256 (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ :=
  k.elim (1 + ∑ i, X (some i)) fun i => X (some i)

private def v294300 (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ := X none - w514256 n k

private theorem w408131 {n b : ℕ} (hb : n + 2 ≤ b) (k : Option (Fin n)) : v992012 b (v294300 n k) := by
  classical
  have w795580 : (w514256 n k).totalDegree ≤ 1 := by
    cases k with
    | none => exact w545451 _
    | some i => exact (totalDegree_X _).le
  have hc : ∑ a ∈ (w514256 n k).support, ((w514256 n k).coeff a).natAbs ≤ n + 1 := by
    cases k with
    | none => exact w115504 _
    | some i => simp [w514256, support_X]
  refine ⟨(totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) (by omega)), ?_⟩
  unfold v294300
  rw [sub_eq_add_neg]
  refine (w379076 _ _).trans ?_
  rw [w981166]
  have hX : ∑ a ∈ (X none : MvPolynomial (Option (Fin n)) ℤ).support,
      ((X none : MvPolynomial (Option (Fin n)) ℤ).coeff a).natAbs = 1 := by simp [support_X]
  rw [hX]
  exact le_trans (b := b) (by omega) (Nat.lt_two_pow_self).le

private def w982453 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

private def w041116 {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

private def w768310 {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

private theorem w470418 {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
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

private theorem w623657 {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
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

private theorem w072578 {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have w713276 : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have w573381 : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq w713276]
  simp [w573381]

private def w799077 {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

private theorem w527919 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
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

private theorem w735406 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ w874488.w370835 w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

private theorem w949261 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, w982453 x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

private theorem w205434 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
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

private theorem w590674 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _


private theorem w210649 {n : ℕ} (k : Option (Fin n)) : v211985 (v294300 n) k =
    X (Sum.inr k) - k.elim (1 + ∑ i, X (Sum.inl i)) (fun i => X (Sum.inl i)) := by
  cases k <;> simp [v211985, v294300, w514256, map_sum]

private theorem w078218 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) :
    v732650 (v211985 (v294300 n)) (Sum.elim x (w982453 x))
      (fun s => Sum.elim (fun t => if s = t then (1 : F) else 0) fun k => w768310 s k) := by
  classical
  refine ⟨fun k => ?_, ?_, fun s t => rfl, fun s k => ?_⟩
  · cases k <;> simp [w210649, w982453, map_sum]
  · have hM : (Matrix.of fun i j : Option (Fin n) =>
        aeval (Sum.elim x (w982453 x)) (pderiv (Sum.inr j) (v211985 (v294300 n) i))) = 1 := by
      ext i j
      cases i <;> simp [w210649, pderiv_X, Pi.single_apply, Matrix.one_apply, map_sum, eq_comm]
    rw [hM, Matrix.det_one]
    exact one_ne_zero
  · cases k <;> simp [w210649, pderiv_X, Pi.single_apply, map_sum, Fintype.sum_sum_type,
      w768310, Finset.sum_ite_eq, Finset.filter_eq']

private theorem w586498 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : v992012 e H) (he : e ≤ e') :
    v992012 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩


private theorem w575994 {g n d : ℕ} {Y N L S T FS s c : ℝ} (hY : 0 ≤ Y) (hS1 : S ≤ n * Y)
    (hc : Y ≤ d * Real.log (n + 1) + T) (w800715 : T - N ≤ FS)
    (w974735 : FS ≤ (1 / 2 ^ (2 * (g + 1)) : ℝ) * S + (L + s)) (w755902 : (n : ℝ) * (g + 2) ≤ 2 ^ (2 * (g + 1)))
    (hs : 0 ≤ s) (hC : 2 * ((d : ℝ) * (n + 1) + s) ≤ c) :
    Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + L) + c := by
  have w463900 : Real.log (n + 1) ≤ n + 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set α : ℝ := 1 / 2 ^ (2 * (g + 1)) with w283081
  have hα0 : 0 ≤ α := by positivity
  have w470264 : α * n ≤ 1 / (g + 2) := by
    rw [w283081, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have w054423 : α * S ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w470264 hY)
  set K : ℝ := d * Real.log (n + 1) + s with w423438
  have w823810 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hK0 : 0 ≤ K := by positivity
  have w657856 : Y - 1 / (g + 2) * Y ≤ (N + L) + K := by linarith
  have w594193 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * ((N + L) + K) := by
    have w759487 : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [w759487]
    exact mul_le_mul_of_nonneg_left w657856 (by positivity)
  have w041014 : (d : ℝ) * Real.log (n + 1) ≤ d * (n + 1) := mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg d)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ c := by
    have w256002 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ ≤ 2 * ((d : ℝ) * (n + 1) + s) := by rw [w423438]; linarith
      _ ≤ c := hC
  rw [mul_add] at w594193
  linarith

end w010373

open w010373 in
theorem w635857 : w010373 := by
  intro _ hD g n hn F _ _ w418463 x
  have w822889 : g + 2 ≤ w642877 g := by
    unfold w642877
    have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact (show g + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 by linarith).trans (w742445 5 _)
  by_cases hz : ∃ k, w982453 x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    generalize w642877 g = c at w822889
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, w091847 id, w004384 (by omega) id, ?_⟩
      simpa [w982453] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, w721313 (by omega) i, by simpa [w982453] using hk⟩
  push Not at hz
  clear w822889
  have hg1 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have hsq : 2 ^ (2 * (g + 1)) = 2 ^ (g + 1) * 2 ^ (g + 1) := by rw [two_mul, pow_add]
  have w755902 : n * (g + 2) ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hn2 : n + 2 ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hQ := hD n (2 * (g + 1)) (Fin n) (Option (Fin n)) (v294300 n) (by simp) (by simp; omega) (w408131 hn2) F
    (Sum.elim x (w982453 x)) _ (w078218 x)
  clear hD
  rcases hQ with hE | w264725
  · left
    obtain ⟨H, w152520, w954584, w708344⟩ := hE
    exact ⟨H, w152520, w586498 w954584 (w367827 hn w418463), w708344⟩
  right
  obtain ⟨a, b, ha, hb, w800715⟩ := w205434 x hz
  have w974735 := w264725 (fun w => Sum.inr ∘ a w) (fun w => Sum.inr ∘ b w) ha hb
  clear w264725
  change w449595 (w015344 (w982453 x) w768310) (fun I s => w982453 x (I s)) a b ≤
    (1 / 2 ^ (2 * (g + 1)) : ℝ) * ∑ i, logHeight₁ (x i) +
      (Real.log |(discr F : ℝ)| + (w160121 (n + finrank ℚ F) (2 * (g + 1)) : ℝ)) at w974735
  have hC := w554646 hn w418463
  generalize w160121 (n + finrank ℚ F) (2 * (g + 1)) = s at hC w974735
  generalize w642877 g = c at hC ⊢
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w590674 x i
  exact w575994 (logHeight_nonneg _) hS1 (w527919 x) w800715 w974735 (by exact_mod_cast w755902)
    (Nat.cast_nonneg _) (by exact_mod_cast hC)

end w439130.V.w121505
