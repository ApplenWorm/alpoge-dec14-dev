import Mathlib
set_option autoImplicit false

namespace w624930
open MvPolynomial Finset
section
variable {α β : Type} {h : α → ℝ} {h' : β → ℝ} {g : α → α} {g' : β → β} {δ k : ℕ} {z : α}
def w943200 (h : α → ℝ) (g : α → α) (δ k : ℕ) (z : α) : Prop := ∃ c : ℝ, ∀ n, (k + 1) * h (g^[n] z) ≤ δ ^ n + c
theorem w943200.v480059 (m : ℕ) : w943200 h g δ k z → w943200 h g^[m] (δ ^ m) k z := fun ⟨c, a⟩ => ⟨c, fun n => by
  rw [← Function.iterate_mul, Nat.cast_pow, ← pow_mul]; exact a _⟩
variable (h0 : ∀ z, 0 ≤ h z)
include h0
theorem w943200.mono {l : ℕ} (q : k ≤ l) : w943200 h g δ l z → w943200 h g δ k z := fun ⟨c, a⟩ => ⟨c, fun n =>
  (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ q) (h0 _)).trans (a n)⟩
theorem w943200.map {Z : α → β → Prop} (st : ∀ v w, Z v w → Z (g v) (g' w)) {r : ℕ} {C : ℝ} (b : ∀ v w, Z v w → h' w ≤ r * h v + C) {w : β}
    (m : Z z w) : w943200 h g δ (r * (k + 1)) z → w943200 h' g' δ k w := fun ⟨c, a⟩ => ⟨c + (k + 1) * C, fun n => by
  have : Z (g^[n] z) (g'^[n] w) := n.rec m fun n i => by simp only [Function.iterate_succ_apply']; exact st _ _ i
  have := mul_le_mul_of_nonneg_left (b _ _ this) (show (0 : ℝ) ≤ k + 1 by positivity)
  have a := a n
  push_cast at a
  linarith [h0 (g^[n] z)]⟩
theorem w943200.next (d : 2 ≤ δ) : w943200 h g δ (δ * (k + 1)) z → w943200 h g δ k (g z) := fun ⟨c, a⟩ => ⟨c / δ, fun n => by
  have p : (0 : ℝ) < δ := Nat.cast_pos.2 (by omega)
  have a := a (n + 1)
  rw [Function.iterate_succ_apply, pow_succ] at a
  push_cast at a
  rw [← sub_le_iff_le_add', le_div_iff₀ p]
  linarith [h0 (g^[n] (g z))]⟩
omit h0 in
theorem w943200.w059429 (d : 2 ≤ δ) : w943200 h g δ 0 z → ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := fun ⟨c, a⟩ => by
  by_contra! q
  have p : (2 : ℝ) ≤ δ := by exact_mod_cast d
  have : ∀ n, 2 * δ ^ n + (h z - 2) ≤ h (g^[n] z) := fun n => n.rec (by simp) fun n i => by
    rw [Function.iterate_succ_apply', pow_succ]
    nlinarith [(q n).1, (q n).2, mul_le_mul_of_nonneg_left i (zero_le_two.trans p)]
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt c (one_lt_two.trans_le p)
  have a := a n
  push_cast at a
  linarith [this n, (q n).1]
end
theorem v892529 {k ι ι' : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [Fintype ι'] (Γ : Ideal (MvPolynomial (ι ⊕ ι') k)) {r : ℕ}
    (w575353 : r ≠ 0) (sc : ∀ (v : ι → k) (z : ι' → k) (c : k), c ≠ 0 → Γ ≤ RingHom.ker (aeval (Sum.elim v z)) →
      Γ ≤ RingHom.ker (aeval (Sum.elim (c • v) (c ^ r • z)))) (w379032 : {z : ι' → k | Γ ≤ RingHom.ker (aeval (Sum.elim 0 z))}.Finite) :
    ∃ (τ : Type) (_ : Fintype τ) (c : τ → k), c ≠ 0 ∧ ∀ (v : ι → k) (z : ι' → k), Γ ≤ RingHom.ker (aeval (Sum.elim v z)) →
      ∀ (O : ValuationSubring k) j, O.valuation (z j) ≤ (univ.sup fun p : τ × ι => O.valuation (c p.1 * v p.2)) ^ r := by
  have : ∀ j, ∃ (t : ℕ) (G : ι → MvPolynomial (ι ⊕ ι') k), X (.inr j) ^ t - ∑ l, G l * X (.inl l) ∈ Γ := fun j => by
    obtain ⟨t, m⟩ := (vanishingIdeal_zeroLocus_eq_radical (K := k) (Γ ⊔ Ideal.span (Set.range fun l => X (.inl l)))).le
      (show X (.inr j) ∈ _ from fun y h => by_contra fun z => by
        have e : Sum.elim (0 : ι → k) (y ∘ .inr) = y := funext (Sum.rec (fun l => ((aeval_X y _).symm.trans
          (h _ (Ideal.mem_sup_right (Ideal.subset_span ⟨l, rfl⟩)))).symm) fun _ => rfl)
        obtain ⟨a, b, l, q⟩ := w379032.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : k) ^ r • (y ∘ .inr)) fun n => by
          simpa using sc 0 _ _ (Nat.cast_ne_zero.2 n.succ_ne_zero) (e.symm ▸ fun P m => h P (Ideal.mem_sup_left m))
        have := mul_right_cancel₀ ((aeval_X y _).symm.trans_ne z) (congrFun q j)
        exact l.ne (Nat.succ_injective (Nat.pow_left_injective w575353 (by exact_mod_cast this))))
    obtain ⟨γ, a, β, b, e⟩ := Submodule.mem_sup.1 m
    obtain ⟨G, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 b
    exact ⟨t, G, by rwa [← e, add_sub_cancel_right]⟩
  choose t G hG using this
  refine ⟨Option (Σ p : ι' × ι, (G p.1 p.2).support), inferInstance, fun o => o.elim 1 fun u => (G u.1.1 u.1.2).coeff u.2,
    fun e => one_ne_zero (congrFun e none), fun v z h O j₀ => ?_⟩
  obtain ⟨j, -, l⟩ := univ.exists_max_image (fun j => O.valuation (z j)) ⟨j₀, mem_univ _⟩
  refine (l _ (mem_univ _)).trans ((eq_or_ne (z j) 0).elim (fun e => by rw [e, map_zero]; exact zero_le) fun z0 => ?_)
  have p := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 z0)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (z j)⁻¹ (Nat.pos_of_ne_zero w575353)
  have s := fun p => le_sup (f := fun p : Option (Σ p : ι' × ι, (G p.1 p.2).support) × ι => O.valuation
    ((p.1.elim 1 fun u => (G u.1.1 u.1.2).coeff u.2) * v p.2)) (mem_univ p)
  generalize (Finset.sup _ _ : O.ValueGroup) = S at s ⊢
  rw [← one_le_inv_mul₀ p, ← map_inv₀, ← ha, map_pow, ← mul_pow]
  refine one_le_pow₀ (not_lt.1 fun q => ?_)
  have e := RingHom.mem_ker.1 (sc v z a (fun e => inv_ne_zero z0 (by rw [← ha, e, zero_pow w575353])) h (hG j))
  simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, ha,
    inv_mul_cancel₀ z0, one_pow, sub_eq_zero] at e
  refine q.not_ge ((map_one _).ge.trans (e ▸ O.valuation.map_sum_le fun i _ => ?_))
  rw [aeval_eq_eval, eval_eq', sum_mul]
  refine O.valuation.map_sum_le fun α m => ?_
  rw [mul_right_comm, map_mul, mul_left_comm, map_mul, map_prod]
  refine (mul_le_of_le_one_right' (prod_le_one fun u _ => (map_pow _ _ _).trans_le (pow_le_one' ?_ _))).trans
    (mul_le_mul_right (s (some ⟨(j, i), α, m⟩, i)) _)
  refine u.rec (fun i => (map_mul _ _ _).trans_le (le_trans (mul_le_mul_right ?_ _) q.le)) fun i => (map_mul _ _ _).trans_le ?_
  · simpa using s (none, i)
  · rw [map_inv₀, inv_mul_le_one₀ p]
    exact l i (mem_univ i)
end w624930
