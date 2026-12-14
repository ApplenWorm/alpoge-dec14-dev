import P.M03498
import P.M70313

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def w551191 (a b c m x : ℝ) : ℝ :=
  m ^ 2 * a + 2 * m * (2 * x - m) * b + (2 * x - m) ^ 2 * c

lemma w709390 (a b c m : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, w551191 a b c m j =
      n * m ^ 2 * a + 2 * m * b * (n * (n - 1) - n * m) +
        c * (2 * (n - 1) * n * (2 * n - 1) / 3 - 2 * m * n * (n - 1) + n * m ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [w551191]
    push_cast
    ring

lemma w220262 (a b c : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), w551191 a b c m j =
      (m + 1) * m * (m * (a + c / 3) + 2 * c / 3) := by
  rw [w709390]; push_cast; ring

lemma w451930 (a b c m x : ℝ) (hx0 : 0 ≤ x) (hxm : x ≤ m) :
    w551191 a b c m x ≤ m ^ 2 * (|a| + 2 * |b| + |c|) := by
  have hd : |2 * x - m| ≤ m := abs_le.2 ⟨by linarith, by linarith⟩
  have w469865 : (2 * x - m) ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h1 : m ^ 2 * a ≤ m ^ 2 * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) (sq_nonneg m)
  have h2 : (2 * x - m) * b ≤ m * |b| :=
    calc (2 * x - m) * b ≤ |(2 * x - m) * b| := le_abs_self _
      _ = |2 * x - m| * |b| := abs_mul _ _
      _ ≤ m * |b| := mul_le_mul_of_nonneg_right hd (abs_nonneg b)
  have h2' : 2 * m * ((2 * x - m) * b) ≤ 2 * m * (m * |b|) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h3 : (2 * x - m) ^ 2 * c ≤ m ^ 2 * |c| :=
    calc (2 * x - m) ^ 2 * c ≤ (2 * x - m) ^ 2 * |c| :=
          mul_le_mul_of_nonneg_left (le_abs_self c) (sq_nonneg _)
      _ ≤ m ^ 2 * |c| := mul_le_mul_of_nonneg_right w469865 (abs_nonneg c)
  unfold w551191
  linarith

lemma w497421 (F : ℝ → ℝ) (q m : ℕ) (h : q ≤ m) :
    ∑ j ∈ Finset.range (m - q + 1), F ((m : ℝ) - j) =
      ∑ i ∈ Finset.Ico q (m + 1), F i := by
  refine Finset.sum_nbij' (fun j => m - j) (fun i => m - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    omega
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    rw [Nat.cast_sub (by omega)]

lemma w242037 (a c K N : ℝ) (h3 : 0 < 3 * a + c) :
    ∃ m : ℕ, 0 < m ∧ N ≤ m ∧
      K * (m : ℝ) ^ 2 < (m + 1) * m * (m * (a + c / 3) + 2 * c / 3) := by
  have he : 0 < a + c / 3 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max N ((|K| + |c| + 1) / (a + c / 3)))
  have hmN : N ≤ m := (le_max_left _ _).trans hm.le
  have w895501 : (|K| + |c| + 1) / (a + c / 3) < m := (le_max_right _ _).trans_lt hm
  have hpos : (0 : ℝ) < (|K| + |c| + 1) / (a + c / 3) := div_pos (by positivity) he
  have hm1 : (0 : ℝ) < m := hpos.trans w895501
  refine ⟨m, by exact_mod_cast hm1, hmN, ?_⟩
  rw [div_lt_iff₀ he] at w895501
  have hc := neg_abs_le c
  have hc0 := abs_nonneg c
  have hK := le_abs_self K
  have hB : |K| + 1 ≤ m * (a + c / 3) + 2 * c / 3 := by linarith
  have hB0 : 0 ≤ m * (a + c / 3) + 2 * c / 3 := by linarith [abs_nonneg K]
  have w304552 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  calc K * (m : ℝ) ^ 2 < (|K| + 1) * (m : ℝ) ^ 2 := by nlinarith
    _ ≤ (m * (a + c / 3) + 2 * c / 3) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hB w304552.le
    _ ≤ (m + 1) * m * (m * (a + c / 3) + 2 * c / 3) := by nlinarith [mul_nonneg hm1.le hB0]

lemma w597859 (C : ℝ) (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    C * (m + 1) * (k + 1) ≤ 4 * |C| * (m : ℝ) ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w815056 : (k : ℝ) ≤ m := by exact_mod_cast hk
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : C * (m + 1) * (k + 1) ≤ |C| * ((m + 1) * (k + 1)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 : ((m : ℝ) + 1) * (k + 1) ≤ 4 * m ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m + 1) (sub_nonneg.2 w815056),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * m + 1) (sub_nonneg.2 hm1)]
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
  linarith

theorem w128818 : w625959 := by
  intro a b c u v C h3 hu hvu
  have hs1 : ∀ m j : ℝ, m ^ 2 * a + 2 * 1 * m * (2 * j - m) * b + (2 * j - m) ^ 2 * c =
      w551191 a b c m j := fun m j => by unfold w551191; ring
  have w344415 : ∀ m j : ℝ, m ^ 2 * a + 2 * -1 * m * (2 * j - m) * b + (2 * j - m) ^ 2 * c =
      w551191 a b c m (m - j) := fun m j => by unfold w551191; ring
  rcases le_or_gt 0 v with w573381 | w573381
  · obtain ⟨m, hm0, hmN, w459353⟩ := w242037 a c (4 * |C|) (C / (u - v)) h3
    refine ⟨m, m, hm0, le_rfl, 1, Or.inl rfl, fun j hj => ?_, ?_⟩
    · have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj
      have huv : 0 < u - v := by linarith
      have hC : C ≤ m * (u - v) := by rwa [div_le_iff₀ huv] at hmN
      nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) w573381]
    · simp only [hs1]
      rw [w220262]
      exact (w597859 C m m hm0 le_rfl).trans_lt w459353
  · have hw : 0 < -v := by linarith
    obtain ⟨g, hg⟩ : ∃ g : ℕ, C ≤ g * -v := ⟨⌈C / -v⌉₊, by
      have := Nat.le_ceil (C / -v); rwa [div_le_iff₀ hw] at this⟩
    obtain ⟨m, hm0, -, w459353⟩ :=
      w242037 a c (g * (|a| + 2 * |b| + |c|) + 8 * |C|) 0 h3
    have hex : ∃ i : ℕ, (m : ℝ) * u + (2 * i - m) * v < C := by
      obtain ⟨i, hi⟩ := exists_nat_gt ((m * u - C - m * v) / (2 * -v))
      rw [div_lt_iff₀ (by linarith)] at hi
      exact ⟨i, by linarith⟩
    classical
    set p := Nat.find hex with hp
    have w840784 : ∀ j < p, C ≤ (m : ℝ) * u + (2 * j - m) * v := fun j hj =>
      not_lt.1 (Nat.find_min hex hj)
    have hpn : (m : ℝ) * u + (2 * p - m) * v < C := Nat.find_spec hex
    have hB : ∀ i : ℕ, p + g ≤ i → C ≤ -(m : ℝ) * u + (m - 2 * i) * v := by
      intro i hi
      have hi' : ((p + g : ℕ) : ℝ) ≤ i := by exact_mod_cast hi
      push_cast at hi'
      nlinarith [mul_nonneg (sub_nonneg.2 hi') hw.le]
    set p' := min p (m + 1) with hp'
    set q' := min (p + g) (m + 1) with hq'
    have hpq : p' ≤ q' := by omega
    have hqm : q' ≤ m + 1 := by omega
    have w328243 : q' - p' ≤ g := by omega
    have w554030 := Finset.sum_range_add_sum_Ico (fun j : ℕ => w551191 a b c m j) hpq
    have w319856 := Finset.sum_range_add_sum_Ico (fun j : ℕ => w551191 a b c m j) hqm
    rw [w220262] at w319856
    have hmid : ∑ j ∈ Finset.Ico p' q', w551191 a b c m j ≤
        g * ((m : ℝ) ^ 2 * (|a| + 2 * |b| + |c|)) := by
      calc _ ≤ ∑ j ∈ Finset.Ico p' q', (m : ℝ) ^ 2 * (|a| + 2 * |b| + |c|) :=
            Finset.sum_le_sum fun j hj => by
              rw [Finset.mem_Ico] at hj
              exact w451930 a b c m j (Nat.cast_nonneg j)
                (by exact_mod_cast (by omega : j ≤ m))
        _ = ((q' - p' : ℕ) : ℝ) * ((m : ℝ) ^ 2 * (|a| + 2 * |b| + |c|)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ g * ((m : ℝ) ^ 2 * (|a| + 2 * |b| + |c|)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast w328243) (by positivity)
    have hsum : 8 * |C| * (m : ℝ) ^ 2 < ∑ j ∈ Finset.range p', w551191 a b c m j +
        ∑ j ∈ Finset.Ico q' (m + 1), w551191 a b c m j := by
      nlinarith
    have w906346 := mul_nonneg (abs_nonneg C) (sq_nonneg (m : ℝ))
    rcases lt_or_ge (4 * |C| * (m : ℝ) ^ 2) (∑ j ∈ Finset.range p', w551191 a b c m j)
      with h1 | h1
    · have hp0 : 1 ≤ p' := by
        rcases Nat.eq_zero_or_pos p' with h | h
        · rw [h, Finset.sum_range_zero] at h1; linarith
        · exact h
      refine ⟨m, p' - 1, hm0, by omega, 1, Or.inl rfl, fun j hj => ?_, ?_⟩
      · have := w840784 j (by omega); linarith
      · simp only [hs1]
        rw [Nat.sub_add_cancel hp0]
        exact (w597859 C m (p' - 1) hm0 (by omega)).trans_lt h1
    · have h2 : 4 * |C| * (m : ℝ) ^ 2 <
          ∑ j ∈ Finset.Ico q' (m + 1), w551191 a b c m j := by
        linarith
      have hq : q' ≤ m := by
        by_contra hq
        rw [show q' = m + 1 by omega, Finset.Ico_self, Finset.sum_empty] at h2
        linarith
      refine ⟨m, m - q', hm0, by omega, -1, Or.inr rfl, fun j hj => ?_, ?_⟩
      · have := hB (m - j) (by omega)
        rw [Nat.cast_sub (by omega)] at this
        linarith
      · simp only [w344415]
        rw [w497421 (w551191 a b c m) q' m hq]
        exact (w597859 C m (m - q') hm0 (by omega)).trans_lt h2

end w439130.w893729.w657597
