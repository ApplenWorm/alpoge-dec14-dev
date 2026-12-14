module
public import P.M34581

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w351061 NumberField Height MvPolynomial Module
open Fintype (card)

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

private theorem w004384 {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    v992012 b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨?_, (w115504 f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]; omega

private theorem w721313 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : v992012 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem w002415 {σ : Type} (b : ℕ) : v992012 b (1 : MvPolynomial σ ℤ) := by
  exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩

private theorem w091847 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this

private theorem w398365 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem w819350 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  refine (hG.1.iterate i) ?_
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (Nat.le_add_right i m)).trans (w398365 hG _)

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

private theorem w586498 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : v992012 e H) (he : e ≤ e') :
    v992012 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem w367827 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G ((g + 2) ^ 2) ≤ G' g := by
  have h1 : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hL.1.2 g)
  calc G ((g + 2) ^ 2) ≤ G^[2] g := hL.1.1 h1
    _ ≤ G^[99] g := w819350 hL.1 (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem w554646 {G G' : ℕ → ℕ} (hL : Lift G G') {g n : ℕ} (hn : n ≤ g) (d : ℕ) :
    2 * (d * (n + 1) + G ((g + 2) ^ 2 + d)) ≤ G' (g + d) := by
  have hG := hL.1
  have hsq : (g + d + 2) ^ 2 ≤ G (g + d) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 (g + d))
  have hb1 : (g + 2) ^ 2 + d ≤ G (g + d) := le_trans (by nlinarith) hsq
  have hb2 : G ((g + 2) ^ 2 + d) ≤ G (G (g + d)) := hG.1 hb1
  have w924906 : d * (n + 1) ≤ G (G (g + d)) :=
    le_trans (by nlinarith) (hsq.trans (w398365 hG _))
  have w604278 : 4 * G (G (g + d)) ≤ G (G (G (g + d))) := by
    set c := G (G (g + d))
    have : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans (by nlinarith) (this.trans (hG.2 c))
  calc 2 * (d * (n + 1) + G ((g + 2) ^ 2 + d)) ≤ G^[3] (g + d) := by
        change _ ≤ G (G (G (g + d))); omega
    _ ≤ G^[99] (g + d) := w819350 hG (by norm_num) _
    _ ≤ G' (g + d) := hL.2 _

private theorem w590674 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

theorem w613709 : w039142 := by
  intro G G' hL hQ g n hn F _ _ x
  have hG := hL.1
  have w839725 : g + 2 ≤ G' g := by
    have h1 : g + 2 ≤ G g := (Nat.le_self_pow (by omega) _).trans (hG.2 g)
    exact h1.trans ((w819350 hG (by norm_num : 1 ≤ 99) g).trans (hL.2 g))
  by_cases hz : ∃ k, w982453 x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, w091847 id, w004384 (by omega) id, ?_⟩
      simpa [w982453] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, w721313 (by omega) i, by simpa [w982453] using hk⟩
  push Not at hz
  have hQ' := hQ ((g + 2) ^ 2) (Fin n) Empty (Option (Fin n)) (fun e => e.elim)
    (fun k => k.elim (1 + ∑ i, X (Sum.inl i)) fun i => X (Sum.inl i)) (fun _ => 1)
    (by simp; nlinarith) (fun e => e.elim)
    (fun k => by
      cases k with
      | none => exact ⟨w004384 (by nlinarith) _, w002415 _⟩
      | some i => exact ⟨w721313 (by nlinarith) _, w002415 _⟩)
    F (Sum.elim x fun e => e.elim) (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim)
    (w982453 x) w768310
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun k => by cases k <;> simp [w982453])
    (fun s k => by
      cases k with
      | none => simp [w768310, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, Finset.filter_eq']
      | some i => simp [w768310, pderiv_X, Pi.single_apply])
  rcases hQ' with hE | w264725
  · left
    obtain ⟨H, w152520, w954584, w708344⟩ := hE
    exact ⟨H, w152520, w586498 w954584 (w367827 hL g), w708344⟩
  right
  obtain ⟨a, b, ha, hb, w800715⟩ := w205434 x hz
  have w974735 := w264725 a b ha hb
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at w974735
  set Y := logHeight (Fin.cons 1 x : Fin (n + 1) → F)
  set N := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), w874488.w370835 w
  set d := finrank ℚ F
  set L := Real.log |(discr F : ℝ)|
  have hY : 0 ≤ Y := logHeight_nonneg _
  have hN : 0 ≤ N := finsum_nonneg fun w => finsum_nonneg fun _ => w735406 w
  have w262360 : 0 ≤ L := Real.log_nonneg (by
    have := discr_ne_zero F
    exact_mod_cast Int.one_le_abs this)
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * Y := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w590674 x i
  have hc := w527919 x
  have w463900 : Real.log (n + 1) ≤ n + 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hC := w554646 hL hn d
  set C0 : ℝ := (G ((g + 2) ^ 2 + d) : ℝ) with w819175
  set α : ℝ := 1 / ((((g + 2) ^ 2 : ℕ) : ℝ) + 1) with w283081
  have hα0 : 0 ≤ α := by positivity
  have w470264 : α * n ≤ 1 / (g + 2) := by
    have hng : (n : ℝ) * (g + 2) ≤ (((g + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      have : n * (g + 2) ≤ (g + 2) ^ 2 + 1 := by nlinarith
      exact_mod_cast this
    rw [w283081, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have w054423 : α * ∑ i, logHeight₁ (x i) ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w470264 hY)
  set K : ℝ := d * Real.log (n + 1) + C0 * (1 + L) with w423438
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    positivity
  have w657856 : Y - 1 / (g + 2) * Y ≤ N + K := by
    have := hc
    linarith
  have w594193 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + K) := by
    have w759487 : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [w759487]
    exact mul_le_mul_of_nonneg_left w657856 (by positivity)
  have w041014 : (d : ℝ) * Real.log (n + 1) ≤ d * (n + 1) * (1 + L) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    nlinarith
  have w050874 : 2 * ((d : ℝ) * (n + 1) + C0) ≤ (G' (g + d) : ℝ) := by
    have := hC
    rw [w819175] ; exact_mod_cast this
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ G' (g + d) * (1 + L) := by
    have hg1 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ ≤ 2 * (((d : ℝ) * (n + 1) + C0) * (1 + L)) := by rw [w423438]; nlinarith
      _ ≤ G' (g + d) * (1 + L) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right w050874 (by linarith)
  show Y ≤ (1 + 1 / (g + 1 : ℝ)) * N + (w300917 G' g d : ℕ) * (1 + L)
  rw [w300917]
  nlinarith

end w439130.V.w618655.w798481
