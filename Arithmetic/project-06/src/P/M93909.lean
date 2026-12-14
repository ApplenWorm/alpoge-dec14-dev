module
public import P.M61427

@[expose] public section

open Real Finset
open scoped symmDiff

namespace w461327.D

theorem w167067 (F : Finset (Finset ℕ)) (ne : F.Nonempty) (h : ∀ A ∈ F, ∀ B ∈ F, A ∆ B ∈ F) :
    ∃ T : Finset ℕ, 2 ^ T.card ≤ F.card ∧ (∀ t ∈ T, ∃ A ∈ F, t ∈ A) ∧ ∀ A ∈ F, (∀ t ∈ T, t ∉ A) → A = ∅ := by
  induction' e : F.card using Nat.strong_induction_on with n ih generalizing F
  subst e
  by_cases c : ∀ A ∈ F, A = ∅
  · exact ⟨∅, by simpa using ne, by simp, fun A a _ => c A a⟩
  push Not at c
  obtain ⟨B, b, q, hq⟩ := c
  have k : (F.filter (q ∉ ·)).card ≤ (F.filter (q ∈ ·)).card :=
    card_le_card_of_injOn (· ∆ B) (fun A a => by
      simp only [coe_filter, Set.mem_ofPred_eq] at a ⊢
      exact ⟨h A a.1 B b, by simp [mem_symmDiff, a.2, hq]⟩) (symmDiff_left_injective B).injOn
  have s := card_filter_add_card_filter_not (s := F) (q ∈ ·)
  have n : (F.filter (q ∉ ·)).Nonempty := ⟨_, mem_filter.2 ⟨h B b B b, by simp⟩⟩
  have := n.card_pos
  obtain ⟨T, t1, t2, w823203⟩ := ih _ (by omega) _ n (fun A a C c => by
    simp only [mem_filter] at a c ⊢
    exact ⟨h A a.1 C c.1, by simp [mem_symmDiff, a.2, c.2]⟩) rfl
  refine ⟨insert q T, (Nat.pow_le_pow_right two_pos (card_insert_le _ _)).trans (by omega), ?_, fun A a z => ?_⟩
  · simp only [mem_insert, forall_eq_or_imp]
    exact ⟨⟨B, b, hq⟩, fun t ht => (t2 t ht).imp fun A a => ⟨(mem_filter.1 a.1).1, a.2⟩⟩
  · exact w823203 A (mem_filter.2 ⟨a, z q (by simp)⟩) fun t ht => z t (by simp [ht])

theorem v812981 (T : Finset ℕ) (h : 0 ∉ T) : ∑ t ∈ T, (t : ℝ) ^ (-1 / 4 : ℝ) ≤ 4 / 3 * (T.card : ℝ) ^ (3 / 4 : ℝ) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert m T hm ih =>
    have n : m ∉ T := fun z => (hm m z).false
    rw [mem_insert, not_or] at h
    have l : T.card + 1 ≤ m := by
      have := card_le_card (show T ⊆ Ioo 0 m from fun t ht =>
        mem_Ioo.2 ⟨Nat.pos_of_ne_zero fun z => h.2 (z ▸ ht), hm t ht⟩)
      rw [Nat.card_Ioo] at this
      omega
    rw [sum_insert n, card_insert_of_notMem n]
    refine (add_le_add (rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.2 l) (by norm_num)) (ih h.2)).trans ?_
    have k : ∀ r : ℕ, ∃ x : ℝ, 0 ≤ x ∧ x ^ 4 = r ∧ (r : ℝ) ^ (3 / 4 : ℝ) = x ^ 3 ∧ (r : ℝ) ^ (-1 / 4 : ℝ) = x⁻¹ :=
      fun r => ⟨(r : ℝ) ^ (1 / 4 : ℝ), by positivity, by rw [← rpow_mul_natCast r.cast_nonneg]; norm_num,
        by rw [← rpow_mul_natCast r.cast_nonneg]; norm_num, by rw [← rpow_neg r.cast_nonneg]; norm_num⟩
    obtain ⟨x, x0, x1, w838305, w862646⟩ := k (T.card + 1)
    obtain ⟨y, w253539, w223984, y2, -⟩ := k T.card
    have p : 0 < x := x0.lt_of_ne' fun z => by
      rw [z] at x1; norm_num at x1; norm_cast at x1
    rw [w838305, w862646, y2, ← le_sub_iff_add_le, inv_le_iff_one_le_mul₀ p]
    push_cast at x1
    nlinarith [mul_nonneg (sq_nonneg (x - y)) (by positivity : 0 ≤ x ^ 2 + 2 * x * y + 3 * y ^ 2)]

theorem v662648 {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    (a * b / a.gcd b ^ 2).primeFactors = a.primeFactors ∆ b.primeFactors := by
  obtain ⟨g, c, d, w586492, co, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha.ne_zero))
  rw [Nat.gcd_mul_right, co, one_mul, mul_mul_mul_comm, ← sq, Nat.mul_div_cancel _ (by positivity)]
  have c0 := left_ne_zero_of_mul ha.ne_zero
  have d0 := left_ne_zero_of_mul hb.ne_zero
  have u := disjoint_left.1 (Nat.coprime_of_squarefree_mul ha).disjoint_primeFactors
  have v := disjoint_left.1 (Nat.coprime_of_squarefree_mul hb).disjoint_primeFactors
  have w := disjoint_left.1 co.disjoint_primeFactors
  ext q
  simp only [Nat.primeFactors_mul, c0, d0, w586492.ne', ne_eq, not_false_eq_true, mem_union, mem_symmDiff]
  have := @u q; have := @v q; have := @w q
  tauto

theorem w584844 : w195567 := fun s h => by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simpa using (exp_pos _).le
  obtain ⟨T, t1, t2, w823203⟩ := w167067 (s.image Nat.primeFactors) (ne.image _) (by
    simp only [forall_mem_image]
    exact fun a ha b hb => v662648 (h a ha).1 (h b hb).1 ▸ mem_image_of_mem _ ((h a ha).2 b hb))
  have inj : Set.InjOn (fun a : ℕ => a.primeFactors ∩ T) s := fun a ha b hb e => by
    have := w823203 _ (mem_image_of_mem _ ((h a ha).2 b hb)) fun t ht => by
      have := Finset.ext_iff.1 e t
      simp only [mem_inter, ht, and_true] at this
      rw [v662648 (h a ha).1 (h b hb).1, mem_symmDiff]; tauto
    rw [v662648 (h a ha).1 (h b hb).1, symmDiff_eq_empty] at this
    rw [← Nat.prod_primeFactors_of_squarefree (h a ha).1, this, Nat.prod_primeFactors_of_squarefree (h b hb).1]
  have z : 0 ∉ T := fun z => by simpa [Nat.not_prime_zero] using t2 0 z
  have c : (T.card : ℝ) ≤ 3 / 2 * (1 + log s.card) := by
    have : (2 : ℝ) ^ T.card ≤ s.card := by exact_mod_cast t1.trans card_image_le
    have := log_le_log (by positivity) this
    rw [log_pow] at this
    nlinarith [log_two_gt_d9, T.card.cast_nonneg (α := ℝ)]
  calc _ ≤ ∑ a ∈ s, ∏ t ∈ a.primeFactors ∩ T, (t : ℝ) ^ (-1 / 4 : ℝ) := sum_le_sum fun a ha => by
        rw [Real.finsetProd_rpow _ _ fun _ _ => by positivity]
        refine rpow_le_rpow_of_nonpos (prod_pos fun t ht => Nat.cast_pos.2
          (Nat.pos_of_mem_primeFactors (mem_inter.1 ht).1)) ?_ (by norm_num)
        rw [← Nat.cast_prod, Nat.cast_le]
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero (h a ha).1.ne_zero)
          ((prod_dvd_prod_of_subset _ _ _ inter_subset_left).trans a.prod_primeFactors_dvd)
    _ ≤ ∏ t ∈ T, (1 + (t : ℝ) ^ (-1 / 4 : ℝ)) := by
        rw [prod_one_add, ← sum_image (f := fun A : Finset ℕ => ∏ t ∈ A, (t : ℝ) ^ (-1 / 4 : ℝ)) inj]
        exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun _ _ => mem_powerset.2 inter_subset_right)
          fun _ _ _ => by positivity
    _ ≤ exp (∑ t ∈ T, (t : ℝ) ^ (-1 / 4 : ℝ)) := prod_one_add_le_exp_sum _ fun _ => by positivity
    _ ≤ _ := exp_le_exp.2 ((v812981 T z).trans (by
        have := rpow_le_rpow (by positivity) c (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [mul_rpow (by norm_num) (by positivity)] at this
        have := mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (x := 3 / 2) (y := 3 / 4) (by norm_num) (by norm_num))
          (by positivity : 0 ≤ (1 + log s.card) ^ (3 / 4 : ℝ))
        linarith))

end w461327.D
