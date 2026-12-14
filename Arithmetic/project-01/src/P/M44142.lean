import Mathlib
set_option autoImplicit false

namespace w249175.P.w261498
open MvPolynomial Classical Finset
variable {k : Type} [Field k] {m : ℕ}

theorem top [Infinite k] {f : MvPolynomial (Fin (m + 1)) k} (h : f ≠ 0) : ∃ w : Fin (m + 1) → k, w 0 ≠ 0 ∧
    ∀ p : Polynomial k, (∀ t, p.eval t = eval (t • w) f) → p.coeff f.totalDegree ≠ 0 := by
  obtain ⟨a, u, e⟩ := exists_mem_eq_sup f.support (support_nonempty.2 h) fun s => s.sum fun _ e => e
  have n : homogeneousComponent f.totalDegree f ≠ 0 := fun z => mem_support_iff.1 u (by
    have := congrArg (·.coeff a) z
    simp only [coeff_homogeneousComponent] at this
    rwa [if_pos (show a.degree = f.totalDegree from e.symm)] at this)
  obtain ⟨w, hw⟩ := not_forall.1 fun q : ∀ w, eval w (X 0 * homogeneousComponent f.totalDegree f) = eval w 0 => mul_ne_zero (X_ne_zero 0) n (MvPolynomial.funext q)
  rw [map_mul, eval_X, map_zero] at hw
  refine ⟨w, left_ne_zero_of_mul hw, fun p q => ?_⟩
  obtain rfl : p = ∑ s ∈ f.support, Polynomial.monomial s.degree (eval w (monomial s (f.coeff s))) := Polynomial.funext fun t => by
    rw [q, eval_eq, Polynomial.eval_finset_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [Polynomial.eval_monomial, eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, Finsupp.prod]
    rw [mul_assoc, mul_comm (t ^ _)]
    rfl
  have := right_ne_zero_of_mul hw
  rw [homogeneousComponent_apply, map_sum, sum_filter] at this
  simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial] using this

theorem v121055 (w : Fin (m + 1) → k) (g : MvPolynomial (Fin (m + 1)) k) : ∃ P : Polynomial (MvPolynomial (Fin m) k),
    (∀ y t, (P.map (eval y)).eval t = eval (Fin.cons 0 y + t • w) g) ∧ ∀ i, P.coeff i ≠ 0 → (P.coeff i).totalDegree + i ≤ g.totalDegree := by
  obtain ⟨L, l1, w079641⟩ : ∃ L : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k, (∀ i, (L i).totalDegree ≤ 1) ∧
      ∀ y t i, eval (Fin.cons t y : Fin (m + 1) → k) (L i) = (Fin.cons 0 y + t • w : Fin (m + 1) → k) i :=
    ⟨fun i => C (if i = 0 then 0 else 1) * X i + C (w i) * X 0, fun i => (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X, le_refl]))
      ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X, le_refl]))), fun y t i => by
        induction i using Fin.cases <;> simp [mul_comm]⟩
  refine ⟨finSuccEquiv k m (∑ s ∈ g.support, C (g.coeff s) * ∏ i ∈ s.support, L i ^ s i), fun y t => ?_,
    fun i h => (totalDegree_coeff_finSuccEquiv_add_le _ i h).trans (totalDegree_finsetSum_le fun s u => (totalDegree_mul _ _).trans ?_)⟩
  · rw [← eval_eq_eval_mv_eval', eval_eq _ g]
    simp only [map_sum, map_mul, map_prod, map_pow, eval_C, w079641]
  · rw [totalDegree_C, zero_add]
    exact (totalDegree_finsetProd _ _).trans (le_trans (sum_le_sum fun i _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right (Nat.zero_le _) (l1 i))) (le_totalDegree u))

theorem w467746 {P Q : Polynomial (MvPolynomial (Fin m) k)} {D : ℕ} (a b : ℕ) (p : ∀ i, (P.coeff i).totalDegree ≤ D) (q : ∀ i, (Q.coeff i).totalDegree ≤ D) :
    (P.resultant Q a b).totalDegree ≤ (a + b) * D := by
  have e : ∀ i j, (P.sylvester Q a b i j).totalDegree ≤ D := fun i j => by
    induction j using Fin.addCases <;> simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;> simp [p, q]
  rw [Polynomial.resultant, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : k →+* MvPolynomial (Fin m) k), totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ D fun i _ => e _ _).trans_eq (by simp))

theorem w255389 [IsAlgClosed k] (m : ℕ) : ∀ (D : ℕ) (V : Finset (Fin m → k)), (∀ x, (∀ g : MvPolynomial (Fin m) k, g.totalDegree ≤ D → (∀ y ∈ V, eval y g = 0) → eval x g = 0) → x ∈ V) →
    2 * D * #V ≤ (2 * D) ^ 2 ^ m := by
  induction m with
  | zero => exact fun D V _ => by simpa using mul_le_of_le_one_right (Nat.zero_le (2 * D)) (card_le_one_of_subsingleton V)
  | succ m ih =>
    intro D V h
    have h : ∀ x ∉ V, ∃ g : MvPolynomial (Fin (m + 1)) k, g.totalDegree ≤ D ∧ (∀ y ∈ V, eval y g = 0) ∧ eval x g ≠ 0 := fun x n => by
      simpa only [not_forall, exists_prop] using mt (h x) n
    obtain ⟨x, n⟩ := Infinite.exists_notMem_finset V
    obtain ⟨f, f1, f2, w207706⟩ := h x n
    obtain ⟨w, w579066, hw⟩ := top (f := f) (by rintro rfl; exact w207706 (map_zero _))
    choose φ p1 p2 using v121055 w
    have w042049 : ∀ g i, ((φ g).coeff i).totalDegree ≤ g.totalDegree := fun g i => (eq_or_ne ((φ g).coeff i) 0).elim (fun z => by simp [z]) fun z => le_of_add_le_left (p2 g i z)
    have w182631 : ∀ g y, ((φ g).map (eval y)).natDegree ≤ g.totalDegree := fun g y => Polynomial.natDegree_map_le.trans
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => by_contra fun z => l.not_ge (le_of_add_le_right (p2 g i z)))
    have c : ∀ y, ((φ f).map (eval y)).coeff f.totalDegree ≠ 0 := fun y => by
      have a := hw ((φ f).map (eval 0)) fun t => by
        rw [p1, show (Fin.cons 0 0 : Fin (m + 1) → k) = 0 from funext fun i => by induction i using Fin.cases <;> rfl, zero_add]
      rw [Polynomial.coeff_map] at a ⊢
      have b := p2 f f.totalDegree fun z => a (by rw [z, map_zero])
      rw [totalDegree_eq_zero_iff_eq_C.1 (show ((φ f).coeff f.totalDegree).totalDegree = 0 by omega), eval_C] at a ⊢
      exact a
    have c0 : ∀ y, (φ f).map (eval y) ≠ 0 := fun y z => c y (by rw [z, Polynomial.coeff_zero])
    obtain ⟨ρ, r1, r2⟩ : ∃ ρ : (Fin (m + 1) → k) → Fin m → k, (∀ x, Fin.cons 0 (ρ x) + (x 0 / w 0) • w = x) ∧ ∀ y (t : k), ρ (Fin.cons 0 y + t • w) = y :=
      ⟨fun x i => x i.succ - x 0 / w 0 * w i.succ, fun x => funext fun i => by induction i using Fin.cases <;> simp [w579066], fun y t => funext fun i => by simp [w579066]⟩
    have w080042 : ∀ x ∈ V, x 0 / w 0 ∈ ((φ f).map (eval (ρ x))).roots := fun x u => (Polynomial.mem_roots (c0 _)).2 (by rw [Polynomial.IsRoot, p1, r1, f2 x u])
    have s1 : #V ≤ D * #(V.image ρ) := card_le_mul_card_image V D fun y _ => (card_le_card_of_injOn (t := ((φ f).map (eval y)).roots.toFinset) (fun x => x 0 / w 0)
      (fun x u => by
        obtain ⟨v, rfl⟩ := mem_filter.1 u
        exact Multiset.mem_toFinset.2 (w080042 x v)) fun x u x' u' e => by
        rw [← r1 x, ← r1 x', (mem_filter.1 u).2, (mem_filter.1 u').2, show x 0 / w 0 = x' 0 / w 0 from e]).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((w182631 f y).trans f1)))
    have s2 := ih (2 * D * D) (V.image ρ) fun y q => by_contra fun n => by
      let W : Submodule k (MvPolynomial (Fin (m + 1)) k) := restrictTotalDegree _ k D ⊓ ⨅ y ∈ V, LinearMap.ker (aeval y).toLinearMap
      have w487940 : ∀ g, g ∈ W ↔ g.totalDegree ≤ D ∧ ∀ y ∈ V, eval y g = 0 := fun g => by simp [W, mem_restrictTotalDegree, Submodule.mem_iInf]
      obtain ⟨g, hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun t : ((φ f).map (eval y)).roots.toFinset =>
        LinearMap.ker ((aeval (Fin.cons 0 y + t.1 • w : Fin (m + 1) → k)).toLinearMap ∘ₗ W.subtype)) fun t e => by
          obtain ⟨g, g1, g2, w731638⟩ := h (Fin.cons 0 y + t.1 • w) fun u => n (mem_image.2 ⟨_, u, r2 y t⟩)
          exact w731638 (e.ge (Submodule.mem_top (x := ⟨g, (w487940 g).2 ⟨g1, g2⟩⟩)))
      obtain ⟨g1, g2⟩ := (w487940 g).1 g.2
      have e : ∀ z, eval z ((φ f).resultant (φ g) f.totalDegree D) = 0 ↔ ∃ t ∈ ((φ f).map (eval z)).roots, eval (Fin.cons 0 z + t • w) g.1 = 0 := fun z => by
        rw [← Polynomial.resultant_map_map, ← Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (w182631 f z) (c z),
          Polynomial.resultant_eq_prod_eval _ _ _ ((w182631 g z).trans g1) (IsAlgClosed.splits _), mul_eq_zero, or_iff_right (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 (c0 z))),
          Multiset.prod_eq_zero_iff, Multiset.mem_map]
        simp only [p1]
      obtain ⟨t, t1, t2⟩ := (e y).1 (q _ ((w467746 _ _ (fun i => (w042049 f i).trans f1) fun i => (w042049 g i).trans g1).trans (Nat.mul_le_mul_right D (by omega))) fun z u => by
        obtain ⟨x, v, rfl⟩ := mem_image.1 u
        exact (e _).2 ⟨_, w080042 x v, by rw [r1, g2 x v]⟩)
      exact hg ⟨t, Multiset.mem_toFinset.2 t1⟩ t2
    rw [show 2 * (2 * D * D) = (2 * D) ^ 2 by ring, ← pow_mul, ← pow_succ'] at s2
    refine ((Nat.mul_le_mul_left _ s1).trans ?_).trans s2
    rw [← mul_assoc, sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

variable [IsAlgClosed k] {ι Z : Type} [Fintype ι] (x : Z → ι → k) (β e : ℕ) (K : Finset Z) (inj : ∀ a b, (∃ c : k, c ≠ 0 ∧ x a = c • x b) → a = b)
  (cut : ∀ y : ι → k, y ≠ 0 → (∀ p : (Fin β → ι) → k, (∀ a, ∑ w, p w * ∏ s, x a (w s) = 0) → ∑ w, p w * ∏ s, y (w s) = 0) → ∃ a, ∃ c : k, c ≠ 0 ∧ y = c • x a)
  (cl : ∀ b, (∀ p : (Fin e → ι) → k, (∀ a ∈ K, ∑ w, p w * ∏ s, x a (w s) = 0) → ∑ w, p w * ∏ s, x b (w s) = 0) → b ∈ K)
include inj cut cl
theorem w667821 (ε : Fin (m + 1) ≃ ι) : #{a ∈ K | x a (ε 0) ≠ 0} ≤ (2 * (e + β + 1)) ^ 2 ^ m := by
  have w942729 : ∀ (n : ℕ) (p : (Fin n → ι) → k) (c : k) (y : ι → k), ∑ w, p w * ∏ s, (c • y) (w s) = c ^ n * ∑ w, p w * ∏ s, y (w s) := fun n p c y => by
    simp [prod_mul_distrib, mul_sum, mul_left_comm]
  obtain ⟨π, a1⟩ : ∃ π : Z → Fin m → k, ∀ a, x a (ε 0) ≠ 0 → (Fin.cons 1 (π a) : Fin (m + 1) → k) ∘ ε.symm = (x a (ε 0))⁻¹ • x a :=
    ⟨fun a i => (x a (ε 0))⁻¹ * x a (ε i.succ), fun a n => funext fun i => by
      obtain ⟨i, rfl⟩ := ε.surjective i
      induction i using Fin.cases <;> simp [n]⟩
  rw [← card_image_of_injOn (f := π) fun a u b v q => inj a b ⟨x a (ε 0) * (x b (ε 0))⁻¹, mul_ne_zero (mem_filter.1 u).2 (inv_ne_zero (mem_filter.1 v).2), by
    rw [mul_smul, ← a1 b (mem_filter.1 v).2, ← q, a1 a (mem_filter.1 u).2, smul_inv_smul₀ (mem_filter.1 u).2]⟩]
  refine (Nat.le_mul_of_pos_left _ (by omega)).trans (w255389 m (e + β + 1) _ fun z q => ?_)
  have b : ∀ n ≤ e + β + 1, ∀ p : (Fin n → ι) → k, (∀ a ∈ K, ∑ w, p w * ∏ s, x a (w s) = 0) →
      ∑ w, p w * ∏ s, ((Fin.cons 1 z : Fin (m + 1) → k) ∘ ε.symm) (w s) = 0 := fun n l p v => by
    have d : ∀ (y : Fin m → k) i, eval y ((Fin.cons 1 X : Fin (m + 1) → MvPolynomial (Fin m) k) i) = (Fin.cons 1 y : Fin (m + 1) → k) i ∧
        ((Fin.cons 1 X : Fin (m + 1) → MvPolynomial (Fin m) k) i).totalDegree ≤ 1 := fun y i => by induction i using Fin.cases <;> simp
    have g : ∀ y : Fin m → k, eval y (∑ w, C (p w) * ∏ s, (Fin.cons 1 X : Fin (m + 1) → MvPolynomial (Fin m) k) (ε.symm (w s))) =
        ∑ w, p w * ∏ s, ((Fin.cons 1 y : Fin (m + 1) → k) ∘ ε.symm) (w s) := fun y => by
      simp only [map_sum, map_mul, map_prod, eval_C, (d y _).1, Function.comp_apply]
    rw [← g]
    refine q _ (totalDegree_finsetSum_le fun w _ => (totalDegree_mul _ _).trans ?_) fun y u => ?_
    · rw [totalDegree_C, zero_add]
      exact (totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ 1 fun s _ => (d z _).2).trans (by simpa using l))
    · obtain ⟨a, o, rfl⟩ := mem_image.1 u
      rw [g, a1 a (mem_filter.1 o).2, w942729, v a (mem_filter.1 o).1, mul_zero]
  obtain ⟨a, c, c0, r⟩ := cut _ (Function.ne_iff.2 ⟨ε 0, by simp⟩) fun p v => b β (by omega) p fun a _ => v a
  have o : c * x a (ε 0) = 1 := by simpa using (congrFun r (ε 0)).symm
  refine mem_image.2 ⟨a, mem_filter.2 ⟨cl a fun p v => ?_, right_ne_zero_of_mul_eq_one o⟩, funext fun i => ?_⟩
  · have := b e (by omega) p v
    rw [r, w942729] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0)
  · have := a1 a (right_ne_zero_of_mul_eq_one o)
    rw [← eq_inv_of_mul_eq_one_left o, ← r] at this
    simpa using congrFun this (ε i.succ)

theorem v044035 (ne : ∀ a, x a ≠ 0) : #K ≤ (e + β + 2) ^ 2 ^ Fintype.card ι := by
  have s : K ⊆ univ.biUnion fun i => {a ∈ K | x a i ≠ 0} := fun a u => (Function.ne_iff.1 (ne a)).elim fun i n => mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨u, n⟩⟩
  rcases h : Fintype.card ι with _ | m
  · have := Fintype.card_eq_zero_iff.1 h
    exact (card_le_card s).trans (by simp)
  have ε := (Fintype.equivFinOfCardEq h).symm
  refine ((card_le_card s).trans (card_biUnion_le_card_mul _ _ ((2 * (e + β + 1)) ^ 2 ^ m) fun i _ => by
    simpa using w667821 x β e K inj cut cl ((Equiv.swap 0 (ε.symm i)).trans ε))).trans ?_
  rw [card_univ, h, pow_succ' 2 m, pow_mul]
  refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.trans_le (Nat.lt_two_pow_self (n := 2 ^ m)).le)).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) _

end w249175.P.w261498
