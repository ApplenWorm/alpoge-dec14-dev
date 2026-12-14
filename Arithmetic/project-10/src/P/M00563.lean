module

public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991 Finset Real

private def w033555 (m : ℕ) (q : ℤ × ℤ) : ℕ × ℕ :=
  ((q.1 % (m : ℤ)).toNat, (q.2 % (m : ℤ)).toNat)

private theorem w989077 {m a : ℕ} (ha : a < m) (x : ℤ) :
    (x % (m : ℤ)).toNat = a ↔ x ≡ a [ZMOD m] := by
  have h0 : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (by omega)
  have ha' : (a : ℤ) < m := by exact_mod_cast ha
  rw [Int.ModEq, Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ a) ha']
  omega

private theorem w526171 {m : ℕ} (hm : 0 < m) (q : ℤ × ℤ) :
    w033555 m q ∈ range m ×ˢ range m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg q.1 hm'.ne'
  have h2 := Int.emod_lt_of_pos q.1 hm'
  have h3 := Int.emod_nonneg q.2 hm'.ne'
  have h4 := Int.emod_lt_of_pos q.2 hm'
  simp only [w033555, mem_product, mem_range]
  omega

private theorem w691413 {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ range m ×ˢ range m)
    (q : ℤ × ℤ) : w033555 m q = p ↔ q.1 ≡ p.1 [ZMOD m] ∧ q.2 ≡ p.2 [ZMOD m] := by
  rw [mem_product, mem_range, mem_range] at hp
  rw [w033555, Prod.ext_iff, w989077 hp.1, w989077 hp.2]

private theorem w282883 {n : ℕ} {X V : ℝ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hV0 : 0 ≤ V)
    (hV : V ≤ n * X) :
    16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * (X ^ 2) ^ (-(1 : ℝ) / 6)) ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have w966046 : 0 < X := zero_lt_one.trans_le hX
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w462571 : ∀ r : ℝ, (X ^ 2) ^ r = X ^ (2 * r) := fun r => by
    rw [← rpow_natCast, ← rpow_mul w966046.le]; norm_num
  rw [w462571, w462571]
  have hXe : 0 ≤ X ^ ((2 : ℝ) / 3) := rpow_nonneg w966046.le _
  have h1 : X ^ (2 * ((1 : ℝ) / 3)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    rw [show 2 * ((1 : ℝ) / 3) = 2 / 3 by norm_num]
    exact le_mul_of_one_le_left hXe hn1
  have h2 : V ^ ((1 : ℝ) / 2) ≤ n * X ^ ((2 : ℝ) / 3) := by
    calc V ^ ((1 : ℝ) / 2) ≤ (n * X) ^ ((1 : ℝ) / 2) := rpow_le_rpow hV0 hV (by norm_num)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := mul_rpow (by positivity) w966046.le
      _ ≤ (n : ℝ) ^ (1 : ℝ) * X ^ ((2 : ℝ) / 3) :=
          mul_le_mul (rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (rpow_le_rpow_of_exponent_le hX (by norm_num)) (rpow_nonneg w966046.le _) (by positivity)
      _ = n * X ^ ((2 : ℝ) / 3) := by rw [rpow_one]
  have h3 : V * X ^ (2 * (-(1 : ℝ) / 6)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    have hsplit : X ^ ((2 : ℝ) / 3) = X * X ^ (2 * (-(1 : ℝ) / 6)) := by
      rw [← rpow_one_add' w966046.le (by norm_num)]; norm_num
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV (rpow_nonneg w966046.le _)
  linarith

private noncomputable def w758772 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  w824164 n p.1 p.2 *
    (w191135 * (w828620 f n p.1 p.2 * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2)

private theorem w109411 (w725415 : w018133) (hper : w102463)
    (w700477 : w612830) {f : ℕ → ℤ → ℤ → ℕ} (hf : w551861 f) {n : ℕ} {X : ℝ}
    (hn : 1 ≤ n) (w755849 : (n : ℝ) ≤ X) {U : Finset (ℤ × ℤ)}
    (hU : ∀ q ∈ U, w160820 q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2)
    (w040044 : ∀ q : ℤ × ℤ, w160820 q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
      ((|w160820 q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U)
    {p : ℕ × ℕ} (hp : p ∈ range (n ^ 6) ×ˢ range (n ^ 6)) :
    |∑ q ∈ U with w033555 (n ^ 6) q = p, w838486 f X n q.1 q.2 - w758772 f X n p| ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 1 ≤ X := hn1.trans w755849
  have w966046 : 0 < X := zero_lt_one.trans_le hX
  have w205491 : ∀ q ∈ {q ∈ U | w033555 (n ^ 6) q = p},
      w824164 n q.1 q.2 = w824164 n p.1 p.2 ∧
      (w824164 n p.1 p.2 ≠ 0 → w828620 f n q.1 q.2 = w828620 f n p.1 p.2) := by
    intro q hq
    rw [mem_filter, w691413 hp] at hq
    have h := hper f hf n q.1 q.2 p.1 p.2 (by exact_mod_cast hq.2.1) (by exact_mod_cast hq.2.2)
    exact ⟨h.1, fun hs => h.2 (h.1 ▸ hs)⟩
  rcases eq_or_ne (w824164 n p.1 p.2) 0 with hs | hs
  · have w579418 : ∑ q ∈ U with w033555 (n ^ 6) q = p, w838486 f X n q.1 q.2 = 0 :=
      sum_eq_zero fun q hq => by simp [w838486, (w205491 q hq).1, hs]
    rw [w579418, w758772, hs]
    simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity
  set v := w828620 f n p.1 p.2
  have w573381 := (w700477 f n p.1 p.2).2 hn
  set S := {q ∈ U | w033555 (n ^ 6) q = p ∧ ((|w160820 q.1 q.2| : ℤ) : ℝ) ≤ v * X}
  have hsum : ∑ q ∈ U with w033555 (n ^ 6) q = p, w838486 f X n q.1 q.2 =
      w824164 n p.1 p.2 * (S.card : ℝ) := by
    rw [card_filter, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun q hq => ?_
    by_cases hqp : w033555 (n ^ 6) q = p
    · have hq' : q ∈ {q ∈ U | w033555 (n ^ 6) q = p} := mem_filter.2 ⟨hq, hqp⟩
      simp only [hqp, true_and, w838486, (w205491 q hq').1, (w205491 q hq').2 hs, w869347]
      split_ifs <;> simp
    · simp [hqp]
  have hS : ∀ q : ℤ × ℤ, q ∈ S ↔ w160820 q.1 q.2 ≠ 0 ∧
      ((|w160820 q.1 q.2| : ℤ) : ℝ) ≤ v * X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 ∧
      q.1 ≡ p.1 [ZMOD (n ^ 6 : ℕ)] ∧ q.2 ≡ p.2 [ZMOD (n ^ 6 : ℕ)] := by
    intro q
    rw [mem_filter, w691413 hp]
    constructor
    · rintro ⟨hq, w005232, hD⟩
      exact ⟨(hU q hq).1, hD, (hU q hq).2, w005232⟩
    · rintro ⟨hD0, hD, hA, w005232⟩
      refine ⟨w040044 q hD0 hA (hD.trans ?_), w005232, hD⟩
      exact mul_le_mul_of_nonneg_right w573381.2 w966046.le
  have w677867 : v * X ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (w573381.2.trans w755849) w966046.le
  have w810971 := w725415 (v * X) (X ^ 2) (mul_pos w573381.1 w966046) w677867 (one_le_pow₀ hX) (n ^ 6)
    (Nat.one_le_iff_ne_zero.2 (by positivity)) p.1 p.2 S hS
  have hs1 : |(w824164 n p.1 p.2 : ℝ)| ≤ 1 := by exact_mod_cast (w700477 f n p.1 p.2).1
  rw [hsum, w758772, ← mul_sub, abs_mul]
  calc |(w824164 n p.1 p.2 : ℝ)| *
        |(S.card : ℝ) - w191135 * (v * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2|
      ≤ 1 * (16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + (v * X) ^ ((1 : ℝ) / 2) +
          v * X * (X ^ 2) ^ (-(1 : ℝ) / 6))) :=
        mul_le_mul hs1 w810971 (abs_nonneg _) zero_le_one
    _ ≤ 48 * n * X ^ ((2 : ℝ) / 3) := by
        rw [one_mul]
        exact w282883 hn hX (mul_pos w573381.1 w966046).le
          (mul_le_mul_of_nonneg_right w573381.2 w966046.le)

theorem w741003 : w075487 := by
  intro w725415 hper w700477 f hf n X hn w755849 U hU w040044
  have hm : 0 < n ^ 6 := by positivity
  have w966046 : 0 ≤ X := (Nat.cast_nonneg n).trans w755849
  have w137697 : w191135 * w571709 f n * X ^ ((5 : ℝ) / 6) =
      ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6), w758772 f X n p := by
    rw [sum_product, w571709, w483467]
    simp only [w758772, mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_rpow ((w700477 f n a b).2 hn).1.le w966046]
    ring
  rw [w137697, ← sum_fiberwise_of_maps_to (fun q _ => w526171 hm q), ← sum_sub_distrib]
  calc |∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
        (∑ q ∈ U with w033555 (n ^ 6) q = p, w838486 f X n q.1 q.2 -
          w758772 f X n p)|
      ≤ ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
          |∑ q ∈ U with w033555 (n ^ 6) q = p, w838486 f X n q.1 q.2 -
            w758772 f X n p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ range (n ^ 6) ×ˢ range (n ^ 6), 48 * (n : ℝ) * X ^ ((2 : ℝ) / 3) :=
        sum_le_sum fun p hp => w109411 w725415 hper w700477 hf hn w755849 hU w040044 hp
    _ = 48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
        rw [sum_const, card_product, card_range, nsmul_eq_mul]
        push_cast
        ring

end w387988.w007212
