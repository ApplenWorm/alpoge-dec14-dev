import Mathlib

namespace w341306.w618655.w600746
open Polynomial Height AdmissibleAbsValues
variable {K W ι : Type} [Field K] [Fintype W] [Fintype ι]

theorem v807956 (a t : W → K) (k : W → ℕ) (u : K) {q : K[X]} (e : q = ∑ w, C (a w * t w) * X ^ k w) (q0 : q ≠ 0) (z : q.eval u = 0) : ∃ l : K, l ≠ 0 ∧
    ∀ (v : AbsoluteValue K ℝ) (B M : ℝ), 0 ≤ M → (∀ f : W → K, (∀ w, v (f w) ≤ M) → v (∑ w, a w * f w) ≤ B) → (∀ w, v (t w) ≤ M) → v l * max (v u) 1 ≤ B := by
  have c : ∀ i, q.coeff i = ∑ w, if i = k w then a w * t w else 0 := fun i => by simp only [e, finset_sum_coeff, coeff_C_mul_X_pow]
  refine ⟨q.coeff q.natDegree, leadingCoeff_ne_zero.2 q0, fun v B M M0 h ht => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg'] at z
  generalize q.natDegree = n at z ⊢
  rcases le_or_gt (v u) 1 with l | l
  · rw [max_eq_right l, mul_one, c]
    refine le_of_eq_of_le (by simp only [mul_ite, mul_zero]) (h (fun w => if n = k w then t w else 0) fun w => ?_)
    split_ifs
    exacts [ht w, v.map_zero.trans_le M0]
  have p := zero_lt_one.trans l
  have u0 := pow_ne_zero n (v.pos_iff.1 p)
  rw [max_eq_left l.le, ← map_mul, (eq_div_iff u0).2 z, neg_div, neg_mul, v.map_neg]
  refine le_of_eq_of_le (congrArg v ?_) (h (fun w => if k w ∈ Finset.range n then t w * (u ^ (k w + 1) / u ^ n) else 0) fun w => ?_)
  · simp only [c, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [ite_mul, ite_div, zero_mul, zero_div, Finset.sum_ite_eq']
    split_ifs <;> ring
  · split_ifs with m
    · rw [map_mul, map_div₀, map_pow, map_pow]
      exact (mul_le_of_le_one_right (v.nonneg _) ((div_le_one (pow_pos p n)).2 (pow_le_pow_right₀ l.le (Finset.mem_range.1 m)))).trans (ht w)
    · exact v.map_zero.trans_le M0

theorem w672876 [AdmissibleAbsValues K] {l u : K} (τ : ι → K) (b : ℕ) (B : ℝ) (w702372 : l ≠ 0)
    (h : ∀ v : AbsoluteValue K ℝ, v l * max (v u) 1 ≤ Real.exp B * (∏ a, max (v (τ a)) 1) ^ b)
    (h' : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → v l * max (v u) 1 ≤ (∏ a, max (v (τ a)) 1) ^ b) :
    logHeight₁ u ≤ b * ∑ a, logHeight₁ (τ a) + totalWeight K * B := by
  have f : ∀ x : K, (Function.mulSupport fun v : nonarchAbsVal => max (v.val x) 1).Finite := fun x => by
    rcases eq_or_ne x 0 with rfl | n
    · simp
    · exact Set.Finite.subset (hasFiniteMulSupport n) fun v p q => p ((congrArg (max · 1) q).trans (max_self _))
  obtain ⟨S, hS⟩ := ((Set.Finite.union (hasFiniteMulSupport w702372) (f u)).union (Set.finite_iUnion fun a => f (τ a))).exists_finset_coe
  have e0 := product_formula w702372
  have e1 := mulHeight₁_eq u
  have e2 := fun a => mulHeight₁_eq (τ a)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) fun v m => hS.ge (.inl (.inl m))] at e0
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) fun v m => hS.ge (.inl (.inr m))] at e1
  replace e2 := fun a => (e2 a).trans (congrArg _ (finprod_eq_prod_of_mulSupport_subset _ (s := S) fun v m => hS.ge (.inr (Set.mem_iUnion.2 ⟨a, m⟩))))
  have n0 : ∀ v : AbsoluteValue K ℝ, 0 ≤ v l * max (v u) 1 := fun v => by positivity
  have a1 := Multiset.prod_map_le_prod_map₀ (s := archAbsVal) _ _ (fun v _ => n0 v) fun v _ => h v
  have a2 := Multiset.prod_map_le_prod_map₀ (s := S.1) _ _ (fun v _ => n0 v.1) fun v _ => h' v.1 (isNonarchimedean _ v.2)
  have k : mulHeight₁ u ≤ (∏ a, mulHeight₁ (τ a)) ^ b * Real.exp B ^ totalWeight K := by
    refine le_of_eq_of_le ?_ ((mul_le_mul a1 a2 (Finset.prod_nonneg fun v _ => n0 v.1) (Multiset.prod_map_nonneg fun v _ => (n0 v).trans (h v))).trans_eq ?_)
    · rw [Multiset.prod_map_mul, Multiset.prod_map_mul, mul_mul_mul_comm, e1]
      exact (one_mul _).symm.trans (congrArg (· * _) e0.symm)
    · rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate, mul_assoc, ← mul_pow, mul_comm,
        Finset.prod_congr rfl fun a _ => e2 a, Finset.prod_mul_distrib]
      congr 3
      exacts [Multiset.prod_map_prod_map _ _, Multiset.prod_map_prod_map _ _]
  refine (Real.log_le_log (mulHeight₁_pos u) k).trans_eq ?_
  rw [Real.log_mul (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun a _ => mulHeight₁_ne_zero _)) (pow_ne_zero _ (Real.exp_ne_zero B)), Real.log_pow, Real.log_pow, Real.log_exp,
    Real.log_prod fun a _ => mulHeight₁_ne_zero _]
  rfl

theorem v447657 (v : AbsoluteValue K ℝ) (a : W → ℤ) {b : ℕ} (ha : ∀ w, (a w).natAbs ≤ b) {M : ℝ} (f : W → K) (h : ∀ w, v (f w) ≤ M) :
    v (∑ w, a w * f w) ≤ Fintype.card W * (b * M) := by
  refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun w _ => ?_).trans_eq (nsmul_eq_mul _ _))
  rw [map_mul, ← v.apply_natAbs_eq]
  exact mul_le_mul ((v.apply_nat_le_self _).trans (Nat.cast_le.2 (ha w))) (h w) (v.nonneg _) (Nat.cast_nonneg b)

theorem v217460 {v : AbsoluteValue K ℝ} (n : IsNonarchimedean v) (a : W → ℤ) {M : ℝ} (M0 : 0 ≤ M) (f : W → K) (h : ∀ w, v (f w) ≤ M) : v (∑ w, a w * f w) ≤ M := by
  have c : ∀ k : ℕ, v k ≤ 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact (Nat.cast_succ (R := K) k).symm ▸ (n _ _).trans (max_le ih v.map_one.le)
  refine Finset.sum_induction _ (fun x => v x ≤ M) (fun x y p q => (n x y).trans (max_le p q)) (v.map_zero.trans_le M0) fun w _ => ?_
  rw [map_mul, ← v.apply_natAbs_eq]
  exact (mul_le_of_le_one_left (v.nonneg _) (c _)).trans (h w)

omit [Fintype ι] in
theorem ev (τ : ι → K) (u : K) (R : MvPolynomial (Option ι) ℤ) :
    (MvPolynomial.aeval (fun o : Option ι => o.elim X (C ∘ τ)) R).eval u = MvPolynomial.aeval (fun o : Option ι => o.elim u τ) R ∧
    (MvPolynomial.aeval (fun o : Option ι => o.elim X (C ∘ τ)) R).derivative.eval u = MvPolynomial.aeval (fun o : Option ι => o.elim u τ) (MvPolynomial.pderiv none R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp [a, b]
  | mul_X p i a => cases i <;> simp [a.1, a.2, add_comm, mul_comm]

theorem v044035 [NumberField K] {S : Type} [CommRing S] (φ : S →+* K[X]) (c : ℤ →+* S) (g : Option (Option ι) → S) (τ : ι → K) (u : K) (w586492 : φ (g none) = 1)
    (g1 : φ (g (some none)) = X) (g2 : ∀ i, φ (g (some (some i))) = C (τ i)) {b : ℕ} (a : (Fin b → Option (Option ι)) → ℤ) (ha : ∀ w, (a w).natAbs ≤ b) {R : S}
    (e : R = ∑ w, c (a w) * ∏ j, g (w j)) (n : φ R ≠ 0) (z : (φ R).eval u = 0) :
    logHeight₁ u ≤ b * ∑ a, logHeight₁ (τ a) + Module.finrank ℚ K * (b * (Fintype.card ι + 4)) := by
  have m : ∀ o, ∃ (t : K) (k : ℕ), φ (g o) = C t * X ^ k ∧ ∀ v : AbsoluteValue K ℝ, v t ≤ ∏ a, max (v (τ a)) 1 := by
    have o : ∀ (v : AbsoluteValue K ℝ) (s : Finset ι), 1 ≤ ∏ a ∈ s, max (v (τ a)) 1 := fun v s =>
      Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun a _ => le_max_right _ _
    rintro (_ | _ | i)
    · exact ⟨1, 0, by simp [w586492], fun v => v.map_one.trans_le (o v _)⟩
    · exact ⟨1, 1, by simp [g1], fun v => v.map_one.trans_le (o v _)⟩
    · classical
      refine ⟨τ i, 0, by simp [g2], fun v => ?_⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (o v _))
  choose t k m1 w066881 using m
  obtain ⟨l, w702372, h⟩ := v807956 (fun w => (a w : K)) (fun w => ∏ j, t (w j)) (fun w => ∑ j, k (w j)) u (by
    simp only [e, map_sum, map_mul, map_prod, m1, eq_intCast, map_intCast, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]) n z
  have p : ∀ (v : AbsoluteValue K ℝ) (w : Fin b → Option (Option ι)), v (∏ j, t (w j)) ≤ (∏ a, max (v (τ a)) 1) ^ b := fun v w => by
    rw [map_prod, ← Fin.prod_const]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun j _ => v.nonneg _) fun j _ => w066881 _ v
  rw [← NumberField.totalWeight_eq_finrank]
  refine w672876 τ b _ w702372 (fun v => h v _ _ (by positivity) (fun f q => (v447657 v a ha f q).trans ?_) (p v)) fun v r => h v _ _ (by positivity) (v217460 r a (by positivity)) (p v)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have x : ∀ y : ℝ, y ≤ Real.exp y := fun y => (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp y)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Fintype.card_option, Nat.cast_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (x _) b) (x _) (Nat.cast_nonneg b) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) b]

end w341306.w618655.w600746
