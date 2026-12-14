import P.M36588

set_option autoImplicit false

namespace w018216.w052580
open Finset

theorem w526762 {r : ℕ} (g : Fin r → Fin r → ℝ) :
    ∑ i, ∑ j ∈ Ioi i, (g j i + g i j) = ∑ i, ∑ j, g j i - ∑ i, g i i := by
  rw [Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_compl_add_sum {i} fun j => g j i, sum_singleton, add_sub_cancel_right]

theorem w610667 {r : ℕ} (f : Fin r → ℝ) : ∑ i, ∑ j ∈ Ioi i, (f j + f i) = (r - 1) * ∑ i, f i := by
  rw [w526762 fun j _ => f j]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem w957761 {r : ℕ} (f : Fin r → ℝ) (hf : ∀ i, f i * f i = f i) :
    2 * ∑ i, ∑ j ∈ Ioi i, f j * f i = (∑ i, f i) ^ 2 - ∑ i, f i := by
  have := w526762 fun j i => f j * f i
  simp only [hf, ← sum_mul, ← mul_sum] at this
  rw [sq, ← this, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

variable {r m : ℕ}

def w174429 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (E : Fin (m + 3) → Fin (m + 3) → ℝ) : ℝ :=
  ∑ k, E (τ (.inl k)) (τ (.inr k))

def w189407 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (E : Fin (m + 3) → Fin (m + 3) → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, E (τ (.inl j)) (τ (.inl i)) + ∑ i, ∑ j ∈ Ioi i, E (τ (.inr j)) (τ (.inr i))

theorem w511748 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (μ : Fin (m + 3) → ℝ) :
    ∑ k, μ (τ (.inl k)) + ∑ k, μ (τ (.inr k)) = ∑ i, μ i := by
  rw [← τ.sum_comp μ, Fintype.sum_sum_type]

theorem w052545 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (μ : Fin (m + 3) → ℝ) :
    w174429 τ (fun i j => μ i + μ j) = ∑ i, μ i := by
  rw [w174429, sum_add_distrib, w511748]

theorem w643826 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (μ : Fin (m + 3) → ℝ) :
    w189407 τ (fun i j => μ i + μ j) = (r - 1) * ∑ i, μ i := by
  rw [w189407, w610667 fun k => μ (τ (.inl k)), w610667 fun k => μ (τ (.inr k)), ← mul_add, w511748]

theorem v547014 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : r + r = m + 3 := by
  simpa using Fintype.card_congr τ

def v489398 (τ₀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (p : Fin (m + 2) → Fin (m + 3)) (hi lo : Fin (m + 3) × Fin (m + 3)) :
    (Fin (m + 3) → Fin (m + 3) → ℝ) →ₗ[ℝ] ℝ where
  toFun E := 3 * w189407 τ₀ E - (r - 1) * (w174429 τ E + ∑ k, E k.succ (p k) + E 1 0 + E hi.1 hi.2 - E lo.1 lo.2)
  map_add' E E' := by
    simp only [w189407, w174429, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' c E := by
    simp only [w189407, w174429, Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
    ring

theorem w625403 (τ₀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (p : Fin (m + 2) → Fin (m + 3))
    (hi lo : Fin (m + 3) × Fin (m + 3)) (E : Fin (m + 3) → Fin (m + 3) → ℝ) : v489398 τ₀ τ p hi lo E =
      3 * w189407 τ₀ E - (r - 1) * (w174429 τ E + ∑ k, E k.succ (p k) + E 1 0 + E hi.1 hi.2 - E lo.1 lo.2) := rfl

theorem w897960 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : w189407 τ (fun _ _ => 1) = (r - 1) * r := by
  have h := w643826 τ fun _ => 1 / 2
  have hc : (r : ℝ) + r = m + 3 := by exact_mod_cast v547014 τ
  simp only [add_halves, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h]
  push_cast
  rw [← hc]
  ring

theorem w800783 (τ₀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (p : Fin (m + 2) → Fin (m + 3))
    (hi lo : Fin (m + 3) × Fin (m + 3)) : v489398 τ₀ τ p hi lo (fun _ _ => 1) = 0 := by
  have hc : (m : ℝ) = r + r - 3 := by
    have : (r : ℝ) + r = m + 3 := by exact_mod_cast v547014 τ
    linarith
  rw [w625403, w897960]
  simp only [w174429, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [hc]
  ring

theorem w000174 (hr : 1 ≤ r) (τ₀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (p : Fin (m + 2) → Fin (m + 3))
    (hi lo : Fin (m + 3) × Fin (m + 3)) (E : Fin (m + 3) → Fin (m + 3) → ℝ) (h0 : ∀ i j, 0 ≤ E i j)
    (h1 : ∀ i j, E i j ≤ 1) : v489398 τ₀ τ p hi lo E ≤ 4 * r ^ 2 := by
  have w908846 : w189407 τ₀ E ≤ w189407 τ₀ fun _ _ => 1 :=
    add_le_add (sum_le_sum fun _ _ => sum_le_sum fun _ _ => h1 _ _) (sum_le_sum fun _ _ => sum_le_sum fun _ _ => h1 _ _)
  have hcol : 0 ≤ w174429 τ E := sum_nonneg fun _ _ => h0 _ _
  have w177297 : 0 ≤ ∑ k, E k.succ (p k) := sum_nonneg fun _ _ => h0 _ _
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have := mul_le_mul_of_nonneg_left (show -1 ≤ w174429 τ E + ∑ k, E k.succ (p k) + E 1 0 + E hi.1 hi.2 - E lo.1 lo.2 by
    linarith [h0 1 0, h0 hi.1 hi.2, h1 lo.1 lo.2]) (sub_nonneg.2 hr')
  rw [w897960] at w908846
  rw [w625403]
  nlinarith

theorem v108763 {a b : ℕ} (hr : 5 ≤ r) (hab : a ≤ b + 1) (hba : b ≤ a + 1) (hs : a + b + 1 ≤ r + r) {M T P : ℝ}
    (w646646 : 0 ≤ M) (hM : (a : ℝ) + b - r ≤ M) (w404670 : 0 ≤ T) (hT : (a : ℝ) + b - 1 ≤ T) (hP1 : P ≤ 1)
    (hP : P ≤ 0 ∨ (2 ≤ a + b ∧ a + b + 2 ≤ r + r)) :
    3 * (((a : ℝ) ^ 2 - a + (b ^ 2 - b)) / 2) ≤ (r - 1) * (M + T - P) := by
  wlog h : a ≤ b generalizing a b
  · have := this (a := b) (b := a) hba hab (by omega) (by linarith) (by linarith) (hP.imp_right fun h => by omega)
      (by omega)
    linarith
  have hr' : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have key : ∀ X : ℝ, X ≤ M + T - P → (r - 1) * X ≤ (r - 1) * (M + T - P) := fun X hX =>
    mul_le_mul_of_nonneg_left hX (by linarith)
  obtain rfl | rfl : b = a ∨ b = a + 1 := by omega
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · have := key 0 (by linarith [hP.resolve_right (by omega)])
      simpa using this
    · have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hb2 : (b : ℝ) + 1 ≤ r := by exact_mod_cast (show b + 1 ≤ r by omega)
      by_cases hc : 2 * (b : ℝ) ≤ r
      · nlinarith [key (2 * b - 2) (by linarith)]
      · nlinarith [key (4 * b - r - 2) (by linarith)]
  · push_cast at hM hT ⊢
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have w158765 : (a : ℝ) + 1 ≤ r := by exact_mod_cast (show a + 1 ≤ r by omega)
    rcases hP with hP | hP
    · by_cases hc : 2 * (a : ℝ) + 1 ≤ r
      · nlinarith [key (2 * a) (by linarith)]
      · nlinarith [key (4 * a + 1 - r) (by linarith)]
    · have w350689 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      have w773225 : (a : ℝ) + 2 ≤ r := by exact_mod_cast (show a + 2 ≤ r by omega)
      by_cases hc : 2 * (a : ℝ) + 1     ≤ r
      · nlinarith [key (2 * a - 1) (by  linarith)]
      · nlinarith [key (4 * a - r) (by  linarith)]

theorem w643238 (hr : 5 ≤ r) (τ₀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (p : Fin (m + 2) → Fin (m + 3))
    (hi lo : Fin (m + 3) × Fin (m + 3)) (S : Finset (Fin (m + 3)))
    (bal : ∀ k l, ¬ (τ₀ (.inl k) ∈ S ↔ τ₀ (.inr k) ∈ S) → ¬ (τ₀ (.inl l) ∈ S ↔ τ₀ (.inr l) ∈ S) → k = l)
    (par : ∀ k : Fin (m + 2), k.succ ∈ S → ∀ j ∈ S, j < k.succ → p k ∈ S) (inf : 0 ∈ S → ∀ j ∈ S, j = 0)
    (hlo : lo.1 ≠ lo.2) (hhi : hi.1 ≠ 0 ∧ hi.2 ≠ 0) :
    v489398 τ₀ τ p hi lo (fun i j => (if i ∈ S then 1 else 0) * (if j ∈ S then 1 else 0)) ≤ 0 := by
  set χ : Fin (m + 3) → ℝ := fun i => if i ∈ S then 1 else 0 with hχ
  have h0 : ∀ i, 0 ≤ χ i := fun i => by simp only [hχ]; split_ifs <;> norm_num
  have h1 : ∀ i, χ i ≤ 1 := fun i => by simp only [hχ]; split_ifs <;> norm_num
  have hsq : ∀ i, χ i * χ i = χ i := fun i => by simp only [hχ]; split_ifs <;> norm_num
  set A := univ.filter fun k => τ₀ (.inl k) ∈ S with hA
  set B := univ.filter fun k => τ₀ (.inr k) ∈ S with hB
  have ha : ∑ k, χ (τ₀ (.inl k)) = A.card := by simp [hχ, hA]
  have hb : ∑ k, χ (τ₀ (.inr k)) = B.card := by simp [hχ, hB]
  have hS : ∑ i, χ i = S.card := by simp [hχ]
  have hs : (A.card : ℝ) + B.card = S.card := by rw [← ha, ← hb, w511748, hS]
  have hs' : A.card + B.card = S.card := by exact_mod_cast hs
  have hn := v547014 τ
  have hab : A.card ≤ B.card + 1 := by
    have : (A \ B).card ≤ 1 := card_le_one.2 fun k hk l hl => by
      simp only [hA, hB, mem_sdiff, mem_filter, mem_univ, true_and] at hk hl
      exact bal k l (by tauto) (by tauto)
    have := card_le_card_sdiff_add_card (s := A) (t := B)
    omega
  have hba : B.card ≤ A.card + 1 := by
    have : (B \ A).card ≤ 1 := card_le_one.2 fun k hk l hl => by
      simp only [hA, hB, mem_sdiff, mem_filter, mem_univ, true_and] at hk hl
      exact bal k l (by tauto) (by tauto)
    have := card_le_card_sdiff_add_card (s := B) (t := A)
    omega
  have hcompl : ∀ U : Finset (Fin (m + 3)), (∀ i ∈ U, i ∉ S) → S.card + U.card ≤ m + 3 := fun U hU => by
    have := card_le_univ (S ∪ U)
    rwa [card_union_of_disjoint (disjoint_right.2 hU), Fintype.card_fin] at this
  have hlt : S.card + 1 ≤ m + 3 := by
    by_cases h : 0 ∈ S
    · exact hcompl {1} fun i hi hiS => by
        rw [mem_singleton.1 hi] at hiS
        exact absurd (inf h _ hiS) (by simp)
    · exact hcompl {0} fun i hi => by rwa [mem_singleton.1 hi]
  have hM : (S.card : ℝ) - r ≤ ∑ k, χ (τ (.inl k)) * χ (τ (.inr k)) := by
    have : ∑ k : Fin r, (χ (τ (.inl k)) + χ (τ (.inr k)) - 1) ≤ ∑ k, χ (τ (.inl k)) * χ (τ (.inr k)) :=
      sum_le_sum fun k _ => by nlinarith [h1 (τ (.inl k)), h1 (τ (.inr k))]
    rwa [sum_sub_distrib, sum_add_distrib, w511748, hS, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at this
  have w404670 : 0 ≤ ∑ k : Fin (m + 2), χ k.succ * χ (p k) := sum_nonneg fun k _ => mul_nonneg (h0 _) (h0 _)
  have hT : (S.card : ℝ) - 1 ≤ ∑ k : Fin (m + 2), χ k.succ * χ (p k) := by
    rcases S.eq_empty_or_nonempty with hE | w713276
    · rw [hE, card_empty, Nat.cast_zero]
      rw [hE] at hχ
      linarith
    · have hsum : ∑ i, (χ i - if i = S.min' w713276 then 1 else 0) = S.card - 1 := by
        rw [sum_sub_distrib, hS]; simp
      have hz : (χ 0 - if 0 = S.min' w713276 then 1 else 0) ≤ 0 := by
        by_cases h : 0 ∈ S
        · rw [if_pos (inf h _ (S.min'_mem w713276)).symm]; linarith [h1 0]
        · simp only [hχ, if_neg h]; split_ifs <;> norm_num
      have hk : ∀ k : Fin (m + 2), (χ k.succ - if k.succ = S.min' w713276 then 1 else 0) ≤ χ k.succ * χ (p k) := fun k => by
        by_cases h : k.succ = S.min' w713276
        · rw [if_pos h]; linarith [h1 k.succ, mul_nonneg (h0 k.succ) (h0 (p k))]
        · by_cases w302204 : k.succ ∈ S
          · have := par k w302204 _ (S.min'_mem w713276) (lt_of_le_of_ne (S.min'_le _ w302204) (Ne.symm h))
            simp [hχ, h, this]
          · simp [hχ, h, w302204]
      rw [← hsum, Fin.sum_univ_succ]
      linarith [sum_le_sum fun k (_ : k ∈ univ) => hk k]
  have hP : χ lo.1 * χ lo.2 - χ hi.1 * χ hi.2 ≤ 0 ∨ (2 ≤ A.card + B.card ∧ A.card + B.card + 2 ≤ r + r) := by
    by_cases hl : lo.1 ∈ S ∧ lo.2 ∈ S
    · by_cases hh : hi.1 ∈ S ∧ hi.2 ∈ S
      · left; simp [hχ, hl.1, hl.2, hh.1, hh.2]
      · have w753407 : 0 ∉ S := fun h => hlo ((inf h _ hl.1).trans (inf h _ hl.2).symm)
        have h2 : 1 < S.card := one_lt_card.2 ⟨_, hl.1, _, hl.2, hlo⟩
        obtain ⟨i, w802658, hiS⟩ : ∃ i, i ≠ 0 ∧ i ∉ S := by
          rcases not_and_or.1 hh with h | h
          exacts [⟨_, hhi.1, h⟩, ⟨_, hhi.2, h⟩]
        have := hcompl {i, 0} fun j hj => by
          rcases mem_insert.1 hj with rfl | hj
          · exact hiS
          · rwa [mem_singleton.1 hj]
        rw [card_pair w802658] at this
        right; omega
    · left
      have : χ lo.1 * χ lo.2 = 0 := by
        rcases not_and_or.1 hl with h | h <;> simp [hχ, h]
      linarith [mul_nonneg (h0 hi.1) (h0 hi.2)]
  have w150941 := v108763 hr hab hba (by omega) (sum_nonneg fun k _ => mul_nonneg (h0 _) (h0 _)) (hs ▸ hM) w404670 (hs ▸ hT)
    (by nlinarith [mul_nonneg (h0 hi.1) (h0 hi.2), h0 lo.1, h1 lo.1, h0 lo.2, h1 lo.2]) hP
  have hl := w957761 (fun k => χ (τ₀ (.inl k))) fun _ => hsq _
  have hr' := w957761 (fun k => χ (τ₀ (.inr k))) fun _ => hsq _
  rw [ha] at hl
  rw [hb] at hr'
  have h5 : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have w754179 := mul_nonneg (show (0 : ℝ) ≤ r - 1 by linarith) (mul_nonneg (h0 1) (h0 0))
  change 3 * (∑ i, ∑ j ∈ Ioi i, χ (τ₀ (.inl j)) * χ (τ₀ (.inl i)) + ∑ i, ∑ j ∈ Ioi i, χ (τ₀ (.inr j)) * χ (τ₀ (.inr i))) -
    (r - 1) * (∑ k, χ (τ (.inl k)) * χ (τ (.inr k)) + ∑ k : Fin (m + 2), χ k.succ * χ (p k) + χ 1 * χ 0 +
      χ hi.1 * χ hi.2 - χ lo.1 * χ lo.2) ≤ 0
  linarith

end w018216.w052580
