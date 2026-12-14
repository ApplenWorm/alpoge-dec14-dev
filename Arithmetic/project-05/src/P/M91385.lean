module
public import P.M04600

@[expose] public section

namespace w439130.w409989.w451509

namespace w932438

private lemma w527668 {P : ℕ → Prop} {q : ℕ} (hP : ∀ m, P (m + q) ↔ P m) (a m : ℕ) :
    P (m + a * q) ↔ P m := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, ← Nat.add_assoc, hP, ih]

private lemma w128391 {P : ℕ → Prop} [DecidablePred P] {q : ℕ}
    (hP : ∀ m, P (m + q) ↔ P m) (a : ℕ) :
    ((Finset.range (a * q)).filter P).card = a * ((Finset.range q).filter P).card := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.card_filter, Nat.succ_mul, Finset.sum_range_add, ← Finset.card_filter, ih,
      Nat.succ_mul, Finset.card_filter]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.add_comm (a * q) x]
    exact if_congr (w527668 hP a x) rfl rfl

private lemma w286041 (P : ℕ → Prop) [DecidablePred P] (n k : ℕ) :
    ((Finset.range (n + k)).filter P).card ≤ ((Finset.range n).filter P).card + k := by
  rw [Finset.card_filter, Finset.sum_range_add, ← Finset.card_filter]
  refine Nat.add_le_add_left ?_ _
  calc (∑ x ∈ Finset.range k, if P (n + x) then 1 else 0) ≤ ∑ _x ∈ Finset.range k, 1 :=
        Finset.sum_le_sum fun x _ => by split_ifs <;> simp
    _ = k := by simp

private lemma w453191 (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ((Finset.Icc 1 N).filter P).card ≤ ((Finset.range (N + 1)).filter P).card ∧
      ((Finset.range (N + 1)).filter P).card ≤ ((Finset.Icc 1 N).filter P).card + 1 := by
  constructor
  · refine Finset.card_le_card (Finset.filter_subset_filter _ fun m hm => ?_)
    simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
    omega
  · calc ((Finset.range (N + 1)).filter P).card
        ≤ (insert 0 ((Finset.Icc 1 N).filter P)).card := by
          refine Finset.card_le_card fun m hm => ?_
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hm ⊢
          rcases Nat.eq_zero_or_pos m with h | h
          · exact Or.inl h
          · exact Or.inr ⟨⟨h, by omega⟩, hm.2⟩
      _ ≤ _ := Finset.card_insert_le _ _

private lemma w723559 {P : ℕ → Prop} [DecidablePred P] {q : ℕ} (hq : 0 < q)
    (hP : ∀ m, P (m + q) ↔ P m) (N : ℕ) :
    |(((Finset.Icc 1 N).filter P).card : ℝ) - (((Finset.range q).filter P).card : ℝ) / q * N| ≤
      q := by
  set c := ((Finset.range q).filter P).card
  obtain ⟨a, r, hr, rfl⟩ : ∃ a r, r < q ∧ N = a * q + r :=
    ⟨N / q, N % q, Nat.mod_lt N hq, (Nat.div_add_mod' N q).symm⟩
  have w173639 : c ≤ q := (Finset.card_filter_le _ _).trans (Finset.card_range q).le
  have hG : ((Finset.range (a * q + r + 1)).filter P).card ≤ a * c + (r + 1) := by
    have := w286041 P (a * q) (r + 1)
    rwa [w128391 hP, ← Nat.add_assoc] at this
  have hG' : a * c ≤ ((Finset.range (a * q + r + 1)).filter P).card := by
    rw [← w128391 hP]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega)))
  obtain ⟨hF, hF'⟩ := w453191 P (a * q + r)
  have w255358 : (0 : ℝ) < q := by exact_mod_cast hq
  have w751008 : (c : ℝ) / q * ((a * q + r : ℕ) : ℝ) = a * c + r * c / q := by
    push_cast; field_simp
  have hrc : (r : ℝ) * c / q ≤ r := by
    rw [div_le_iff₀ w255358]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast w173639) (by positivity)
  have w282749 : 0 ≤ (r : ℝ) * c / q := by positivity
  have e1 : ((a * c : ℕ) : ℝ) ≤ (((Finset.Icc 1 (a * q + r)).filter P).card : ℝ) + 1 := by
    exact_mod_cast hG'.trans hF'
  have e2 : (((Finset.Icc 1 (a * q + r)).filter P).card : ℝ) ≤ ((a * c : ℕ) : ℝ) + (r + 1) := by
    exact_mod_cast hF.trans hG
  have hrR : (r : ℝ) + 1 ≤ q := by exact_mod_cast hr
  push_cast at e1 e2
  rw [w751008, abs_le]
  constructor <;> linarith

end w932438

open w932438 in
theorem w631694 : w932438 := by
  classical
  intro P q hq hP N
  have w181343 : {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m} = ↑((Finset.Icc 1 N).filter P) := by
    ext m; simp [Finset.mem_Icc, and_assoc]
  have w177573 : {m : ℕ | m < q ∧ P m} = ↑((Finset.range q).filter P) := by
    ext m; simp
  rw [w181343, w177573, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have w094685 : (q : ℝ) ≤ 2 * q := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  exact (w723559 hq hP N).trans w094685

end w439130.w409989.w451509
