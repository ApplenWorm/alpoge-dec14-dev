module
public import P.M60889

@[expose] public section

namespace w439130.w409989

namespace w255803

open Finset

private lemma w068995 (y t d : ℕ) (hd : 0 < d) :
    ((Icc 1 t).filter (fun i => d ∣ y + i)).card ≤ t / d + 1 := by
  have hmaps : ∀ i ∈ (Icc 1 t).filter (fun i => d ∣ y + i),
      (y + i) / d ∈ Ioc (y / d) ((y + t) / d) := by
    intro i hi
    simp only [mem_filter, mem_Icc] at hi
    obtain ⟨⟨hi1, w571671⟩, k, hk⟩ := hi
    rw [mem_Ioc, hk, Nat.mul_div_cancel_left _ hd]
    refine ⟨?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hd]
      linarith
    · rw [Nat.le_div_iff_mul_le hd]
      linarith
  have hinj : Set.InjOn (fun i => (y + i) / d) ↑((Icc 1 t).filter (fun i => d ∣ y + i)) := by
    intro i hi j hj hij
    simp only [coe_filter] at hi hj
    have h1 := Nat.div_mul_cancel hi.2
    have h2 := Nat.div_mul_cancel hj.2
    simp only at hij
    rw [hij] at h1
    omega
  have hle := card_le_card_of_injOn _ hmaps hinj
  rw [Nat.card_Ioc] at hle
  have hlt : y + t < (y / d + t / d + 2) * d := by
    have := Nat.div_add_mod y d
    have := Nat.div_add_mod t d
    have := Nat.mod_lt y hd
    have := Nat.mod_lt t hd
    nlinarith
  have : (y + t) / d < y / d + t / d + 2 := (Nat.div_lt_iff_lt_mul hd).2 hlt
  have : y / d ≤ (y + t) / d := Nat.div_le_div_right (by omega)
  omega

private lemma w639810 (M : ℕ) (hM : 2 ≤ M) :
    ∑ m ∈ Icc 2 M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 / 4 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have key : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
      push_cast
      have hsub : 1 / (M : ℝ) - 1 / ((M : ℝ) + 1) = 1 / ((M : ℝ) * ((M : ℝ) + 1)) := by
        field_simp
        ring
      rw [hsub]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

private lemma w896643 (M : ℕ) : ∑ m ∈ Icc 2 M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 / 4 := by
  rcases lt_or_ge M 2 with h | h
  · rw [Icc_eq_empty (by omega), sum_empty]
    norm_num
  · have := w639810 M h
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

end w255803

open w255803 Finset in
theorem w033949 : w255803 := by
  intro y t _ w907166
  classical
  let P : ℕ → Prop := fun i => ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ y + i
  have w181343 : {i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ y + i} =
      ↑((Icc 1 t).filter P) := by
    ext i
    simp [P, and_assoc]
  rw [w181343, Set.ncard_coe_finset]
  have hsplit := card_filter_add_card_filter_not (s := Icc 1 t) P
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hsplit
  have hsub : (Icc 1 t).filter (fun i => ¬ P i) ⊆
      (Icc 2 (t / 10)).biUnion (fun m => (Icc 1 t).filter (fun i => m ^ 2 ∣ y + i)) := by
    intro i hi
    rw [mem_filter, mem_Icc] at hi
    obtain ⟨⟨hi1, w571671⟩, w683593⟩ := hi
    have hns := w907166 i hi1 w571671
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hpd⟩ := hns
    have w279919 : p ^ 2 ∣ y + i := by rwa [sq]
    have w167635 : 10 * p ≤ t := by
      by_contra h
      exact w683593 ⟨p, hp, by omega, w279919⟩
    rw [mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [mem_Icc, Nat.le_div_iff_mul_le (by norm_num)]
      exact ⟨hp.two_le, by omega⟩
    · rw [mem_filter, mem_Icc]
      exact ⟨⟨hi1, w571671⟩, w279919⟩
  have hR : ((Icc 1 t).filter (fun i => ¬ P i)).card ≤ ∑ m ∈ Icc 2 (t / 10), (t / m ^ 2 + 1) :=
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_biUnion_le
      _ ≤ _ := sum_le_sum fun m hm => w068995 y t (m ^ 2) (by
          rw [mem_Icc] at hm
          exact pow_pos (by omega) 2)
  have hcard : ((Icc 2 (t / 10)).card : ℝ) ≤ (t : ℝ) / 10 := by
    rw [Nat.card_Icc]
    have h1 : ((t / 10 + 1 - 2 : ℕ) : ℝ) ≤ ((t / 10 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h2 : ((t / 10 : ℕ) : ℝ) ≤ (t : ℝ) / ((10 : ℕ) : ℝ) := Nat.cast_div_le
    norm_num at h2
    linarith
  have w599816 : (((Icc 1 t).filter (fun i => ¬ P i)).card : ℝ) ≤ (t : ℝ) * (3 / 4) + (t : ℝ) / 10 :=
    calc (((Icc 1 t).filter (fun i => ¬ P i)).card : ℝ)
        ≤ ((∑ m ∈ Icc 2 (t / 10), (t / m ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hR
      _ = ∑ m ∈ Icc 2 (t / 10), (((t / m ^ 2 : ℕ) : ℝ) + 1) := by
        rw [Nat.cast_sum]
        simp only [Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ m ∈ Icc 2 (t / 10), ((t : ℝ) * (1 / (m : ℝ) ^ 2) + 1) := by
        refine sum_le_sum fun m _ => ?_
        have h := Nat.cast_div_le (α := ℝ) (m := t) (n := m ^ 2)
        rw [Nat.cast_pow] at h
        rw [mul_one_div]
        linarith
      _ = (t : ℝ) * ∑ m ∈ Icc 2 (t / 10), (1 : ℝ) / (m : ℝ) ^ 2 + ((Icc 2 (t / 10)).card : ℝ) := by
        rw [sum_add_distrib, ← mul_sum]
        simp
      _ ≤ (t : ℝ) * (3 / 4) + (t : ℝ) / 10 :=
        add_le_add (mul_le_mul_of_nonneg_left (w896643 _) (by positivity)) hcard
  have hsum : (((Icc 1 t).filter P).card : ℝ) + (((Icc 1 t).filter (fun i => ¬ P i)).card : ℝ) =
      (t : ℝ) := by exact_mod_cast hsplit
  linarith

end w439130.w409989
