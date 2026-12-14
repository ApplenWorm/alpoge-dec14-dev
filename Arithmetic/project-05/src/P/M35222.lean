module
public import P.M28414

@[expose] public section

noncomputable section
namespace w439130.w859866

namespace w053390

theorem w457583 (P : ℕ → Prop) [DecidablePred P] (η : ℝ) (l₀ M : ℕ)
    (hP : ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η →
      ¬ (P m ∧ P (m + s) ∧ P (m + t)))
    {a L : ℕ} (ha : M ≤ a) (hPa : P a) (hL : (L : ℝ) ≤ (a : ℝ) ^ η) :
    {m ∈ Finset.Icc a (a + L) | P m}.card ≤ 2 * (l₀ + 1) := by
  classical
  set W := {m ∈ Finset.Icc a (a + L) | P m} with w591657
  by_cases w965006 : ∃ b, b ∈ W ∧ a + l₀ < b
  · obtain ⟨w994756, hb⟩ := Nat.find_spec w965006
    set b := Nat.find w965006
    have w577920 := Finset.mem_Icc.1 (Finset.mem_filter.1 w994756).1
    have hsub : W ⊆ Finset.Icc a (a + l₀) ∪ Finset.Icc b (b + l₀) := by
      intro m hm
      have hm' := Finset.mem_filter.1 hm
      have w438260 := Finset.mem_Icc.1 hm'.1
      simp only [Finset.mem_union, Finset.mem_Icc]
      by_cases h1 : m ≤ a + l₀
      · exact Or.inl ⟨w438260.1, h1⟩
      · right
        have w367314 : b ≤ m := Nat.find_min' w965006 ⟨hm, by omega⟩
        refine ⟨w367314, ?_⟩
        by_contra h2
        apply hP a (b - a) (m - a) ha (by omega) (by omega)
        · calc ((m - a : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : m - a ≤ L)
            _ ≤ _ := hL
        · refine ⟨hPa, ?_, ?_⟩
          · rw [show a + (b - a) = b by omega]; exact (Finset.mem_filter.1 w994756).2
          · rw [show a + (m - a) = m by omega]; exact hm'.2
    calc W.card ≤ (Finset.Icc a (a + l₀) ∪ Finset.Icc b (b + l₀)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc a (a + l₀)).card + (Finset.Icc b (b + l₀)).card := Finset.card_union_le _ _
      _ = 2 * (l₀ + 1) := by simp only [Nat.card_Icc]; omega
  · simp only [not_exists, not_and, not_lt] at w965006
    calc W.card ≤ (Finset.Icc a (a + l₀)).card := by
          apply Finset.card_le_card
          intro m hm
          have := Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1
          exact Finset.mem_Icc.2 ⟨this.1, w965006 m hm⟩
      _ ≤ 2 * (l₀ + 1) := by simp only [Nat.card_Icc]; omega

theorem w247638 (P : ℕ → Prop) [DecidablePred P] (η : ℝ) (l₀ M : ℕ) (hη : 0 < η)
    (hP : ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η →
      ¬ (P m ∧ P (m + s) ∧ P (m + t)))
    {lo L X : ℕ} (hM : M ≤ lo) (hL : (L : ℝ) ≤ (lo : ℝ) ^ η) :
    ∀ n lo' : ℕ, lo ≤ lo' → X + 1 ≤ lo' + n * (L + 1) →
      {m ∈ Finset.Icc lo' X | P m}.card ≤ 2 * (l₀ + 1) * n := by
  intro n
  induction n with
  | zero =>
    intro lo' _ hX
    rw [Finset.Icc_eq_empty (by omega)]
    simp
  | succ n ih =>
    intro lo' hlo hX
    set T := {m ∈ Finset.Icc lo' X | P m} with w954161
    rcases T.eq_empty_or_nonempty with hT | hT
    · rw [hT]; simp
    set a := T.min' hT
    have w404379 : a ∈ T := T.min'_mem hT
    have haI := Finset.mem_Icc.1 (Finset.mem_filter.1 w404379).1
    have w364312 : (L : ℝ) ≤ (a : ℝ) ^ η :=
      hL.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : lo ≤ a)) hη.le)
    have hsub : T ⊆ {m ∈ Finset.Icc a (a + L) | P m} ∪ {m ∈ Finset.Icc (a + L + 1) X | P m} := by
      intro m hm
      have ham : a ≤ m := T.min'_le m hm
      have hm' := Finset.mem_filter.1 hm
      have w438260 := Finset.mem_Icc.1 hm'.1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      by_cases h : m ≤ a + L
      · exact Or.inl ⟨⟨ham, h⟩, hm'.2⟩
      · exact Or.inr ⟨⟨by omega, w438260.2⟩, hm'.2⟩
    have h1 := w457583 P η l₀ M hP (a := a) (L := L) (by omega) (Finset.mem_filter.1 w404379).2 w364312
    have h2 := ih (a + L + 1) (by omega) (by rw [Nat.succ_mul] at hX; omega)
    calc T.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 * (l₀ + 1) + 2 * (l₀ + 1) * n := Nat.add_le_add h1 h2
      _ = 2 * (l₀ + 1) * (n + 1) := by ring

theorem w897679 {η : ℝ} (hη : 0 < η) (w527486 : η ≤ 1 / 2) {X : ℕ} (hX : 2 ≤ X) :
    (X : ℝ) ^ η ≤ 2 * ((X / 2 : ℕ) : ℝ) ^ η := by
  have h4 : (X : ℝ) ≤ 4 * ((X / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : X ≤ 4 * (X / 2))
  have w110434 : (4 : ℝ) ^ η ≤ 2 := by
    calc (4 : ℝ) ^ η ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) w527486
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
  calc (X : ℝ) ^ η ≤ (4 * ((X / 2 : ℕ) : ℝ)) ^ η :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h4 hη.le
    _ = (4 : ℝ) ^ η * ((X / 2 : ℕ) : ℝ) ^ η := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ 2 * ((X / 2 : ℕ) : ℝ) ^ η := by
        gcongr

theorem w444319 {η : ℝ} (w527486 : η ≤ 1 / 2) (X : ℕ) :
    ((X / 2 : ℕ) : ℝ) ^ (1 - η) ≤ 3 / 4 * (X : ℝ) ^ (1 - η) := by
  have hY : ((X / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * X := by
    have := Nat.cast_div_le (α := ℝ) (m := X) (n := 2)
    push_cast at this
    linarith
  have w117673 : (1 / 2 : ℝ) ^ (1 - η) ≤ 3 / 4 := by
    calc (1 / 2 : ℝ) ^ (1 - η) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = √(1 / 2) := (Real.sqrt_eq_rpow _).symm
      _ ≤ 3 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  calc ((X / 2 : ℕ) : ℝ) ^ (1 - η) ≤ ((1 / 2 : ℝ) * X) ^ (1 - η) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hY (by linarith)
    _ = (1 / 2 : ℝ) ^ (1 - η) * (X : ℝ) ^ (1 - η) := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ 3 / 4 * (X : ℝ) ^ (1 - η) := by gcongr

theorem w934627 (P : ℕ → Prop) [DecidablePred P] (η : ℝ) (l₀ M : ℕ) (hη : 0 < η)
    (w527486 : η ≤ 1 / 2)
    (hP : ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η →
      ¬ (P m ∧ P (m + s) ∧ P (m + t)))
    {X : ℕ} (hX : 2 * M + 2 ≤ X) :
    ({m ∈ Finset.Icc (X / 2 + 1) X | P m}.card : ℝ) ≤ 5 * (2 * (l₀ + 1) : ℕ) * (X : ℝ) ^ (1 - η) := by
  set Y := X / 2 with w850221
  set L := ⌊(Y : ℝ) ^ η⌋₊ with w842274
  set K := 2 * (l₀ + 1) with w423438
  have w437185 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hL : (L : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) ^ η :=
    (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : Y ≤ Y + 1)) hη.le)
  set n := (X + 1) / (L + 1) + 1 with w955801
  have hcover : X + 1 ≤ (Y + 1) + n * (L + 1) := by
    have h1 := Nat.div_add_mod (X + 1) (L + 1)
    have h2 := Nat.mod_lt (X + 1) (by omega : 0 < L + 1)
    have h3 : n * (L + 1) = (L + 1) * ((X + 1) / (L + 1)) + (L + 1) := by rw [w955801]; ring
    omega
  have hcard := w247638 P η l₀ M hη hP (lo := Y + 1) (L := L) (X := X) (by omega) hL n
    (Y + 1) le_rfl hcover
  have w396579 : ((Y : ℝ) ^ η) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have w117673 := w897679 hη w527486 (X := X) (by omega)
  have w728137 : (X : ℝ) ^ (1 - η) * (X : ℝ) ^ η = X := by
    rw [← Real.rpow_add w437185]; simp
  have w313712 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - η) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith)
  have hq : (((X + 1) / (L + 1) : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ (1 - η) := by
    have w445726 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    calc (((X + 1) / (L + 1) : ℕ) : ℝ) ≤ ((X + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ 4 * (X : ℝ) ^ (1 - η) := by
        push_cast
        rw [div_le_iff₀ w445726]
        have hX1 : ((X : ℝ) + 1) ≤ 2 * X := by
          have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
          linarith
        have hpos : 0 ≤ (X : ℝ) ^ (1 - η) := by positivity
        nlinarith
  calc ({m ∈ Finset.Icc (Y + 1) X | P m}.card : ℝ) ≤ ((K * n : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (K : ℝ) * (((X + 1) / (L + 1) : ℕ) : ℝ) + K := by rw [w955801]; push_cast; ring
    _ ≤ (K : ℝ) * (4 * (X : ℝ) ^ (1 - η)) + K * (X : ℝ) ^ (1 - η) := by
        have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
        gcongr
        nlinarith
    _ = 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by ring

end w053390

open w053390 in
theorem w741768 : w053390 := by
  intro P η l₀ M hη w527486 hP
  classical
  set K := 2 * (l₀ + 1) with w423438
  set X₀ := 2 * M + 2 with w947529
  refine ⟨20 * (K : ℝ) + 2 * X₀, fun X => ?_⟩
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    have hC : (0 : ℝ) ≤ 20 * (K : ℝ) + 2 * X₀ := by positivity
    rcases Nat.eq_zero_or_pos X with rfl | hpos
    · have h0 : (1 - η) ≠ 0 := by linarith
      simp [Real.zero_rpow h0]
    have w313712 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - η) :=
      Real.one_le_rpow (by exact_mod_cast hpos) (by linarith)
    by_cases hX : X < X₀
    · have h1 : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ X := by
        have : {m ∈ Finset.Icc 1 X | P m}.card ≤ X :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      have h2 : (X : ℝ) ≤ X₀ := by exact_mod_cast hX.le
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have w966046 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
      nlinarith
    · replace hX := not_lt.1 hX
      have hY : X / 2 < X := Nat.div_lt_self hpos (by norm_num)
      have hsplit : {m ∈ Finset.Icc 1 X | P m} ⊆
          {m ∈ Finset.Icc 1 (X / 2) | P m} ∪ {m ∈ Finset.Icc (X / 2 + 1) X | P m} := by
        intro m hm
        have hm' := Finset.mem_filter.1 hm
        have w438260 := Finset.mem_Icc.1 hm'.1
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        by_cases h : m ≤ X / 2
        · exact Or.inl ⟨⟨w438260.1, h⟩, hm'.2⟩
        · exact Or.inr ⟨⟨by omega, w438260.2⟩, hm'.2⟩
      have w800715 := ih (X / 2) hY
      have w974735 := w934627 P η l₀ M hη w527486 hP (X := X) hX
      have w117673 := w444319 w527486 X
      have hcard : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤
          {m ∈ Finset.Icc 1 (X / 2) | P m}.card + {m ∈ Finset.Icc (X / 2 + 1) X | P m}.card := by
        exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      have w966046 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
      have w462571 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - η) := by positivity
      calc ({m ∈ Finset.Icc 1 X | P m}.card : ℝ)
          ≤ (20 * (K : ℝ) + 2 * X₀) * ((X / 2 : ℕ) : ℝ) ^ (1 - η) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            linarith
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (3 / 4 * (X : ℝ) ^ (1 - η)) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            gcongr
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (X : ℝ) ^ (1 - η) := by nlinarith

end w439130.w859866
