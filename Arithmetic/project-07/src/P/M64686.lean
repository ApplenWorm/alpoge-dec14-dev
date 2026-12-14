module
public import P.M88718

@[expose] public section

namespace w439130.v648205.w626428

namespace w426076

lemma w197978 {X : ℝ} (hX : 0 ≤ X) :
    ((Finset.Icc (1 : ℤ) (⌊X⌋₊ : ℤ)).card : ℝ) ≤ X := by
  rw [Int.card_Icc]
  simpa using Nat.floor_le hX

lemma w007105 {n : ℤ} {X : ℝ} (h1 : 1 ≤ n) (hX : (n : ℝ) ≤ X) :
    n ∈ Finset.Icc (1 : ℤ) (⌊X⌋₊ : ℤ) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ n)
  refine Finset.mem_Icc.2 ⟨h1, ?_⟩
  exact Nat.cast_le.2 (Nat.le_floor (by exact_mod_cast hX))

lemma w922187 {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * Y ^ 3 ∧ (z.2 : ℝ) ≤ Y ^ 3 ∧
      ((z.1 : ℝ) ≤ Y ^ 2 ∨ (z.2 : ℝ) ≤ Y ^ 2)) :
    (T.card : ℝ) ≤ (1 + B) * Y ^ 5 := by
  have hsub : T ⊆ (Finset.Icc (1 : ℤ) (⌊Y ^ 2⌋₊ : ℤ) ×ˢ Finset.Icc (1 : ℤ) (⌊Y ^ 3⌋₊ : ℤ)) ∪
      (Finset.Icc (1 : ℤ) (⌊B * Y ^ 3⌋₊ : ℤ) ×ˢ Finset.Icc (1 : ℤ) (⌊Y ^ 2⌋₊ : ℤ)) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4, h5 | h5⟩ := hT z hz
    · exact Finset.mem_union_left _
        (Finset.mem_product.2 ⟨w007105 h1 h5, w007105 h2 h4⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.2 ⟨w007105 h1 h3, w007105 h2 h5⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_product] at hc
  have hc' := (Nat.cast_le (α := ℝ)).2 hc
  push_cast at hc'
  have w594193 : 0 ≤ Y ^ 2 := by positivity
  have w625366 : 0 ≤ Y ^ 3 := by positivity
  calc (T.card : ℝ) ≤ _ := hc'
    _ ≤ Y ^ 2 * Y ^ 3 + B * Y ^ 3 * Y ^ 2 :=
        add_le_add
          (mul_le_mul (w197978 w594193) (w197978 w625366) (Nat.cast_nonneg _) w594193)
          (mul_le_mul (w197978 (by positivity)) (w197978 w594193)
            (Nat.cast_nonneg _) (by positivity))
    _ = (1 + B) * Y ^ 5 := by ring

lemma w257891 {f : w260135} {i : Fin 2} (h : 2 ≤ f.degreeOf i) :
    ∃ m ∈ f.support, 2 ≤ m i := by
  rw [MvPolynomial.degreeOf_eq_sup] at h
  exact (Finset.le_sup_iff (by decide)).1 h

lemma w373225 {f : w260135} (h : 3 ≤ f.totalDegree) :
    ∃ m ∈ f.support, 3 ≤ m 0 + m 1 := by
  rw [MvPolynomial.totalDegree] at h
  obtain ⟨m, hm, h3⟩ := (Finset.le_sup_iff (by decide)).1 h
  refine ⟨m, hm, ?_⟩
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h3

lemma w579911 {a b W : ℝ} {i j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hj : 2 ≤ j)
    (h : a ^ i * b ^ j ≤ W) : b ^ 2 ≤ W :=
  calc b ^ 2 ≤ b ^ j := pow_le_pow_right₀ hb hj
    _ ≤ a ^ i * b ^ j := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
    _ ≤ W := h

lemma w034137 {a b W : ℝ} {i j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hij : 3 ≤ i + j)
    (h : a ^ i * b ^ j ≤ W) : min a b ^ 3 ≤ W := by
  have ht : 1 ≤ min a b := le_min ha hb
  have w846707 : 0 ≤ min a b := zero_le_one.trans ht
  calc min a b ^ 3 ≤ min a b ^ (i + j) := pow_le_pow_right₀ ht hij
    _ = min a b ^ i * min a b ^ j := pow_add _ _ _
    _ ≤ a ^ i * b ^ j := mul_le_mul (pow_le_pow_left₀ w846707 (min_le_left _ _) _)
        (pow_le_pow_left₀ w846707 (min_le_right _ _) _) (by positivity) (by positivity)
    _ ≤ W := h

lemma w806283 {a Y : ℝ} {n k : ℕ} (ha : 0 ≤ a) (hY : 0 ≤ Y) (hn : n ≠ 0)
    (h : a ^ n ≤ Y ^ (k * n)) : a ≤ Y ^ k := by
  rw [pow_mul] at h
  exact (pow_le_pow_iff_left₀ ha (by positivity) hn).1 h

end w426076

open w426076 in
theorem w073891 : w359544 := by
  intro f S hdom hpos w446516 w717103 w869464
  obtain ⟨c, hc, hdom⟩ := hdom
  obtain ⟨m₁, hm₁, w114733⟩ := w257891 w717103
  obtain ⟨m₃, w881370, w833293⟩ := w373225 w446516
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : ℤ × ℤ) (Y : ℝ), 0 ≤ Y → ((z.1 : ℚ), (z.2 : ℚ)) ∈ S →
      (z.2 : ℝ) ≤ Y ^ 3 → (∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ Y ^ 6) →
      (z.1 : ℝ) ≤ B * Y ^ 3 := by
    rcases w869464 with h0 | ⟨A, hA⟩
    · obtain ⟨m₀, hm₀, w298948⟩ := w257891 h0
      refine ⟨1, zero_le_one, fun z Y hY hz _ w295639 => ?_⟩
      obtain ⟨h1, h2⟩ := hpos _ hz
      dsimp only at h1 h2
      have w860464 : (1 : ℝ) ≤ z.1 := by exact_mod_cast (show (0 : ℤ) < z.1 by exact_mod_cast h1)
      have h2' : (1 : ℝ) ≤ z.2 := by exact_mod_cast (show (0 : ℤ) < z.2 by exact_mod_cast h2)
      have hsq := w579911 h2' w860464 w298948 ((mul_comm _ _).le.trans (w295639 m₀ hm₀))
      rw [one_mul]
      exact w806283 (by linarith) hY two_ne_zero hsq
    · refine ⟨|(A : ℝ)|, abs_nonneg _, fun z Y hY hz hz2 _ => ?_⟩
      have h := (Rat.cast_le (K := ℝ)).2 (hA _ hz)
      push_cast at h
      have h2 : (0 : ℝ) < z.2 := by
        have := (hpos _ hz).2
        dsimp only at this
        exact_mod_cast this
      calc (z.1 : ℝ) ≤ A * z.2 := h
        _ ≤ |(A : ℝ)| * z.2 := mul_le_mul_of_nonneg_right (le_abs_self _) h2.le
        _ ≤ |(A : ℝ)| * Y ^ 3 := mul_le_mul_of_nonneg_left hz2 (abs_nonneg _)
  set K : ℝ := max 1 (1 / (c : ℝ))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨1, 1 / 6, (1 + B) * K ^ (5 / 6 : ℝ), one_ne_zero, by norm_num, fun N hN T hT => ?_⟩
  have w595136 : 0 ≤ N := zero_le_one.trans hN
  have hKN : 0 ≤ K * N := by positivity
  set Y : ℝ := (K * N) ^ (1 / 6 : ℝ) with w850221
  have hY : 0 ≤ Y := Real.rpow_nonneg hKN _
  have w536333 : Y ^ 6 = K * N := by
    rw [w850221, ← Real.rpow_natCast, ← Real.rpow_mul hKN]
    norm_num
  have w384043 : Y ^ 5 = K ^ (5 / 6 : ℝ) * N ^ (5 / 6 : ℝ) := by
    rw [w850221, ← Real.rpow_natCast, ← Real.rpow_mul hKN, ← Real.mul_rpow (by positivity) w595136]
    norm_num
  have w167635 : ∀ z ∈ T, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * Y ^ 3 ∧ (z.2 : ℝ) ≤ Y ^ 3 ∧
      ((z.1 : ℝ) ≤ Y ^ 2 ∨ (z.2 : ℝ) ≤ Y ^ 2) := by
    intro z hz
    obtain ⟨w055033, -, w830813⟩ := hT z hz
    obtain ⟨h1, h2⟩ := hpos _ w055033
    dsimp only at h1 h2
    have w645714 : 1 ≤ z.1 := by exact_mod_cast (show (0 : ℤ) < z.1 by exact_mod_cast h1)
    have h2i : 1 ≤ z.2 := by exact_mod_cast (show (0 : ℤ) < z.2 by exact_mod_cast h2)
    have w860464 : (1 : ℝ) ≤ z.1 := by exact_mod_cast w645714
    have h2' : (1 : ℝ) ≤ z.2 := by exact_mod_cast h2i
    have w295639 : ∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ Y ^ 6 := by
      intro m hm
      have h := (Rat.cast_le (K := ℝ)).2 (hdom _ w055033 m hm)
      change _ ≤ ((|val f z| : ℚ) : ℝ) at h
      push_cast at h
      rw [abs_of_pos (by linarith : (0 : ℝ) < z.1), abs_of_pos (by linarith : (0 : ℝ) < z.2)] at h
      rw [w536333]
      have hle : (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ N / c := by
        rw [le_div_iff₀ hc']
        linarith
      calc (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ N / c := hle
        _ = (1 / c) * N := by ring
        _ ≤ K * N := mul_le_mul_of_nonneg_right (le_max_right _ _) w595136
    have hz2 : (z.2 : ℝ) ≤ Y ^ 3 :=
      w806283 (by linarith) hY two_ne_zero
        (by simpa using w579911 w860464 h2' w114733 (w295639 m₁ hm₁))
    have w159613 : min (z.1 : ℝ) z.2 ≤ Y ^ 2 :=
      w806283 (by positivity) hY three_ne_zero
        (by simpa using w034137 w860464 h2' w833293 (w295639 m₃ w881370))
    exact ⟨w645714, h2i, hB z Y hY w055033 hz2 w295639, hz2, min_le_iff.1 w159613⟩
  calc (T.card : ℝ) ≤ (1 + B) * Y ^ 5 := w922187 hB0 hY T w167635
    _ = (1 + B) * K ^ (5 / 6 : ℝ) * N ^ (1 - 1 / 6 : ℝ) := by
      rw [w384043]
      norm_num
      ring

end w439130.v648205.w626428
