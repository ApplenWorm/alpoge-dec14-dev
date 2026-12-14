import P.M86950
set_option autoImplicit false

namespace w858682.w466249
section
open Polynomial
variable {k L Γ τ : Type} [Field k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  (w573381 : ∀ n : ℕ, n ≠ 0 → v n = 1) {g : ℕ} {z : L}
include w573381
theorem w274198 {p : L[X]} (d : p.natDegree ≤ g) {y : L} (r : p.eval (y - z) = 0) {a : ℕ → L} (e : ∀ m, (derivative^[m] p).eval y = a m)
    (a0 : a 0 ≠ 0) (h : ∀ m, a m = 0 → a (m + 1) = 0) : ∃ m < g, a m ≠ 0 ∧ v (a m) ≤ v z * v (a (m + 1)) := by
  by_contra! n
  have t : ∀ m < g, v (a (m + 1)) * v z ^ (m + 1) < v (a 0) := fun m l => by
    induction m with
    | zero => rw [zero_add, pow_one, mul_comm]; exact n 0 l a0
    | succ m ih =>
      by_cases c : a (m + 1) = 0
      · rw [h _ c, map_zero, zero_mul]; exact v.pos_iff.2 a0
      · rw [pow_succ', ← mul_assoc, mul_comm _ (v z)]
        exact (mul_le_mul_left (n _ l c).le _).trans_lt (ih (by omega))
  have c : ∀ m, v ((taylor y p).coeff m) = v (a m) := fun m => by
    rw [← e, ← factorial_smul_hasseDeriv, taylor_coeff, LinearMap.smul_apply, eval_smul, nsmul_eq_mul, map_mul,
      w573381 _ m.factorial_ne_zero, one_mul]
  rw [sub_eq_neg_add, ← taylor_eval, eval_eq_sum_range' (n := g + 1) ((natDegree_taylor p y).trans_lt (by omega)), Finset.sum_range_succ',
    pow_zero, mul_one, add_eq_zero_iff_neg_eq] at r
  have := v.map_sum_lt (v.ne_zero_iff.2 a0) (s := Finset.range g) (f := fun m => (taylor y p).coeff (m + 1) * (-z) ^ (m + 1)) fun m l => by
    rw [map_mul, map_pow, v.map_neg, c]; exact t m (Finset.mem_range.1 l)
  rw [← v.map_neg, r, c] at this
  exact this.false
theorem w512699 {y : Option τ → L} (i : AlgebraicIndependent k y) {P : MvPolynomial (Option τ) k} (n : P ≠ 0) (d : P.totalDegree ≤ g)
    (r : MvPolynomial.aeval (fun o : Option τ => o.elim (y none - z) fun t => y (some t)) P = 0) :
    ∃ m < g, MvPolynomial.aeval y ((MvPolynomial.pderiv none)^[m] P) ≠ 0 ∧ v (MvPolynomial.aeval y ((MvPolynomial.pderiv none)^[m] P)) ≤
      v z * v (MvPolynomial.aeval y ((MvPolynomial.pderiv none)^[m + 1] P)) := by
  classical
  let π : MvPolynomial (Option τ) k →ₐ[k] L[X] := MvPolynomial.aeval fun o => o.elim X fun t => C (y (some t))
  have e : ∀ a Q, (π Q).eval a = MvPolynomial.aeval (fun o : Option τ => o.elim a fun t => y (some t)) Q := fun a Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [π]
    | add p q s t => simp only [map_add, eval_add, s, t]
    | mul_X p o s => rw [map_mul, map_mul, eval_mul, s]; cases o <;> simp [π]
  have f : ∀ Q, derivative (π Q) = π (MvPolynomial.pderiv none Q) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [π]
    | add p q s t => simp only [map_add, s, t]
    | mul_X p o s => rw [map_mul, derivative_mul, s, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]; cases o <;> simp [π]
  refine w274198 v w573381 (p := π P) (y := y none) ?_ ((e _ _).trans r) (fun m => ?_) (fun c => n (i.eq_zero_of_aeval_eq_zero _ c)) fun m c => by
    rw [Function.iterate_succ_apply', i.eq_zero_of_aeval_eq_zero _ c, map_zero, map_zero]
  · rw [← MvPolynomial.aeval_map_algebraMap L, ← mul_one g]
    exact MvPolynomial.aeval_natDegree_le _ ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans d) _ fun o => by
      cases o <;> simp
  · rw [← Function.Semiconj.iterate_right (fun Q => (f Q).symm) m P, e]
    exact congrArg (MvPolynomial.aeval · _) (funext fun o => by cases o <;> rfl)
end
section
open MvPolynomial
variable {k L σ : Type} [Field k] [Field L] [Algebra k L]
theorem v113546 [DecidableEq σ] (δ : Derivation k L L) {x : σ → L} (s : σ) (c : L) (h : ∀ t, δ (x t) = if t = s then c else 0)
    (Q : MvPolynomial σ k) : δ (aeval x Q) = c * aeval x (pderiv s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q a b => simp only [map_add, a, b, mul_add]
  | mul_X p o a =>
    rw [map_mul, δ.leibniz, a, pderiv_mul, map_add, map_mul, map_mul, aeval_X, h, pderiv_X, Pi.single_apply]
    split_ifs <;> simp <;> ring
theorem w117207 (s : σ) (P : MvPolynomial σ k) : (pderiv s P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m h => ?_)
  rw [pderiv_monomial]
  exact (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans (le_totalDegree h))
theorem w862568 (s : σ) (P : MvPolynomial σ k) (m : ℕ) : ((pderiv s)^[m] P).totalDegree ≤ P.totalDegree := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply']; exact (w117207 _ _).trans ih
end
open MvPolynomial w955610 w740347
theorem w761449 : w206699 := by
  intro k L _ _ _ _ _ n D y c g z t
  classical
  choose P p0 pd pr using fun j => (t j).2
  let e : ∀ j : Fin (n + 1), Option (Set.Iio j) → Fin (n + 1) := fun j o => o.elim j Subtype.val
  have le : ∀ j o, e j o ≤ j ∧ (j = e j o ↔ o = none) := fun j o => by
    rcases o with _ | o
    · exact ⟨le_rfl, iff_of_true rfl rfl⟩
    · exact ⟨o.2.le, iff_of_false o.2.ne' nofun⟩
  have w140793 : ∀ j, Function.Injective (e j) := fun j o o' h => by
    rcases o with _ | o
    · exact ((le j o').2.1 h).symm
    · rcases o' with _ | o'
      · exact (le j _).2.1 h.symm
      · exact congrArg some (Subtype.ext h)
  let a : Fin (n + 1) → ℕ → L := fun j m => aeval (y ∘ e j) ((pderiv none)^[m] (P j))
  have w526082 : ∀ f : Fin (n + 1) → ℕ, w527511 D (fun i => aeval y (rename (e i) ((pderiv none)^[f i] (P i)))) =
      ∏ i, a i (f i + 1) / a i (f i) := fun f => by
    simp only [aeval_rename]
    rw [w527511, Matrix.det_of_upperTriangular fun i j (h : j < i) => by
      rw [Matrix.of_apply, v113546 (D i) (x := y ∘ e j) none 0 fun o => (c.dual i _).trans ((if_neg ((le j o).1.trans_lt h).ne').trans
        (ite_self _).symm), zero_mul, zero_div]]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Matrix.of_apply, v113546 (D i) (x := y ∘ e i) none 1 fun o => (c.dual i _).trans (if_congr (le i o).2 rfl rfl), one_mul,
        ← Function.iterate_succ_apply' (pderiv none)]
  refine ⟨(Fintype.piFinset fun j => (Finset.range g).filter fun m => a j m ≠ 0 ∧ a j (m + 1) ≠ 0).image
    fun f i => rename (e i) ((pderiv none)^[f i] (P i)), Finset.card_image_le.trans ?_, fun u h => ?_, fun O o => ?_⟩
  · rw [Fintype.card_piFinset]
    exact (Finset.prod_le_pow_card _ _ g fun j _ => (Finset.card_filter_le _ _).trans_eq (Finset.card_range g)).trans_eq
      (by rw [Finset.card_fin])
  · obtain ⟨f, w, rfl⟩ := Finset.mem_image.1 h
    refine ⟨?_, fun i => (totalDegree_rename_le _ _).trans ((w862568 _ _ _).trans (pd i))⟩
    rw [w526082]
    simp only [Fintype.mem_piFinset, Finset.mem_filter] at w
    exact Finset.prod_ne_zero_iff.2 fun i _ => div_ne_zero (w i).2.2 (w i).2.1
  · have w573381 : ∀ m : ℕ, m ≠ 0 → O.valuation m = 1 := fun m h => by
      have b := (O.valuation_le_one_iff _).2 (o (m : k))
      have b' := (O.valuation_le_one_iff _).2 (o (m : k)⁻¹)
      rw [map_inv₀, map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 ((_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 h)))] at b'
      rw [← map_natCast (algebraMap k L)]
      exact b.antisymm b'
    choose f f1 f2 w207706 using fun j => w512699 O.valuation w573381 (z := z j) (c.tb.1.comp _ (w140793 j)) (p0 j) (pd j) (pr j)
    refine ⟨_, Finset.mem_image_of_mem _ (a := f) ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Finset.mem_filter]
      exact fun j => ⟨Finset.mem_range.2 (f1 j), f2 j, fun h => (O.valuation.pos_iff.2 (f2 j)).not_ge ((w207706 j).trans_eq
        (mul_eq_zero_of_right _ (O.valuation.zero_iff.2 h)))⟩
    rw [w526082, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.one_le_prod' fun j _ => ?_
    rw [map_div₀, ← mul_div_assoc, one_le_div₀ (O.valuation.pos_iff.2 (f2 j))]
    exact w207706 j
end w858682.w466249
