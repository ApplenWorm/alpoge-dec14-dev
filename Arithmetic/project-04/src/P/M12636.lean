import P.M05259
import P.M28784

namespace w439130.w705092.Cone

open Polynomial

private lemma w771086 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Multiset R)
    (j : ℕ) : f (s.esymm j) = (s.map f).esymm j := by
  unfold Multiset.esymm
  rw [map_multiset_sum, Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun t _ => ?_
  simp [map_multiset_prod]

private lemma w944846 {L ι Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]
    [Fintype ι] (v : Valuation L Γ) (a : ι → L) (M : Γ) (hM : ∀ i, v (a i) ≤ M) (j : ℕ) :
    v ((Finset.univ.val.map a).esymm j) ≤ M ^ j := by
  rw [Finset.esymm_map_val]
  refine v.map_sum_le fun t ht => ?_
  rw [Finset.mem_powersetCard] at ht
  rw [map_prod, ← ht.2]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => hM i

private lemma w624463 {L ι Γ : Type} [Field L]
    [LinearOrderedCommGroupWithZero Γ] [Fintype ι] (v : Valuation L Γ) (a : ι → L) (i : ι) :
    ∃ j < Fintype.card ι, v (a i) ^ (j + 1) ≤ v ((Finset.univ.val.map a).esymm (j + 1)) := by
  set s := Finset.univ.val.map a
  set m := Fintype.card ι
  have hcard : s.card = m := by simp [s, m]
  by_contra! h
  have w432456 : eval (a i) (s.map fun t => X - C t).prod = 0 := by
    rw [eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a i, Multiset.mem_map_of_mem a
      (Finset.mem_univ_val i), by simp⟩)
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, hcard, Finset.sum_range_succ', eval_add, eval_finsetSum]
    at w432456
  simp only [pow_zero, Multiset.esymm_zero, map_one, one_mul, Nat.sub_zero, eval_mul, eval_pow,
    eval_neg, eval_one, eval_C, eval_X] at w432456
  have hi : v (a i) ≠ 0 := by
    intro h0
    have := h 0 (by have := Fintype.card_pos_iff.2 ⟨i⟩; omega)
    rw [h0, zero_pow (Nat.succ_ne_zero 0)] at this
    exact not_lt_zero this
  have hlt : v (∑ j ∈ Finset.range m, (-1) ^ (j + 1) * (s.esymm (j + 1) * a i ^ (m - (j + 1))))
      < v (a i) ^ m := by
    refine v.map_sum_lt (pow_ne_zero _ hi) fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [map_mul, map_mul, map_pow, map_pow, v.map_neg, map_one, one_pow, one_mul]
    calc v (s.esymm (j + 1)) * v (a i) ^ (m - (j + 1))
        < v (a i) ^ (j + 1) * v (a i) ^ (m - (j + 1)) :=
          mul_lt_mul_of_pos_right (h j hj) (pow_pos (zero_lt_iff.2 hi) _)
      _ = v (a i) ^ m := by rw [← pow_add]; congr 1; omega
  have heq : a i ^ m = -∑ j ∈ Finset.range m, (-1) ^ (j + 1) * (s.esymm (j + 1) * a i ^ (m - (j + 1))) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact w432456)
  have := congrArg v heq
  rw [v.map_neg, map_pow] at this
  rw [this] at hlt
  exact lt_irrefl _ hlt

theorem w809530 : v783835 := by
  intro L ι _ _ _ a n hn
  have hfac (k : Fin n) : (k + 1 : ℕ) * (n.factorial / (k + 1)) = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.succ_pos _) k.2)
  refine ⟨fun O => ⟨fun i => ?_, fun k => ?_⟩, fun K _ _ _ w063764 k => ?_⟩
  · obtain ⟨j, hj, hle⟩ := w624463 O.valuation a i
    refine ⟨⟨j, lt_of_lt_of_le hj hn⟩, ?_⟩
    simp only [symm, map_pow]
    calc O.valuation (a i) ^ n.factorial
        = (O.valuation (a i) ^ (j + 1)) ^ (n.factorial / (j + 1)) := by
          rw [← pow_mul, hfac ⟨j, lt_of_lt_of_le hj hn⟩]
      _ ≤ _ := pow_le_pow_left' hle _
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (a i))
      Finset.univ_nonempty
    refine ⟨i, ?_⟩
    simp only [symm, map_pow]
    calc O.valuation ((Finset.univ.val.map a).esymm (k + 1)) ^ (n.factorial / (k + 1))
        ≤ (O.valuation (a i) ^ ((k : ℕ) + 1)) ^ (n.factorial / (k + 1)) :=
          pow_le_pow_left' (w944846 _ a _ (fun j => hi j (Finset.mem_univ j)) _) _
      _ = O.valuation (a i) ^ n.factorial := by rw [← pow_mul, hfac]
  · have hfix : ∀ σ : L ≃ₐ[K] L, σ ((Finset.univ.val.map a).esymm (k + 1)) =
        (Finset.univ.val.map a).esymm (k + 1) := by
      intro σ
      obtain ⟨e, he⟩ := w063764 σ
      have := w771086 (σ : L →+* L) (Finset.univ.val.map a) (k + 1)
      simp only [RingHom.coe_coe] at this
      rw [this, Multiset.map_map]
      change (Finset.univ.val.map (σ ∘ a)).esymm _ = _
      rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    have hmem : (Finset.univ.val.map a).esymm (k + 1) ∈ (⊥ : IntermediateField K L) :=
      (InfiniteGalois.mem_bot_iff_fixed _).2 hfix
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 hmem
    exact ⟨x ^ (n.factorial / (k + 1)), by simp [symm, hx]⟩

end w439130.w705092.Cone
