module
public import P.M84578

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w361931

theorem w123161 : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), w535905 C cp ϑ A₁ a x η n m L side →
    1 ≤ v989661 a x * w927159 A₁ x * v551004 C A₁ a x * w570428 C A₁ a x ∧
      ((v989661 a x * w927159 A₁ x * v551004 C A₁ a x * w570428 C A₁ a x : ℕ) : ℝ) ≤ x ^ w656684 C A₁ a := by
  intro C cp ϑ A₁ a
  refine ⟨2, ?_⟩
  intro x hx η n m L side h
  have hC : 1 ≤ C := h.w524779
  have hA : 20 ≤ A₁ := h.w042738
  have hxpos : 0 < x := by linarith
  have hx0 : 0 ≤ x := hxpos.le
  have hx1 : 1 ≤ x := by linarith
  set b := v799560 a with w749989
  set K := w219224 C A₁ with w347109
  have hb : 6 ≤ b := by
    simp only [w749989, v799560]
    linarith [le_max_right a 4]
  have w465650 : 30 ≤ K := by
    simp only [w347109, w219224]
    omega
  have hKr : (30 : ℝ) ≤ K := by exact_mod_cast w465650
  set s := C * b * (K : ℝ) ^ 3 with w333378
  have w053404 : (27000 : ℝ) ≤ (K : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) hKr 3
    norm_num at this
    linarith
  have w226309 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w791419 : 25 * b ≤ b * (K : ℝ) ^ 3 := by nlinarith
  have hs1 : b * 25 ≤ s := by
    have : b * (K : ℝ) ^ 3 ≤ C * (b * (K : ℝ) ^ 3) := le_mul_of_one_le_left (by positivity) hC
    rw [w333378]
    nlinarith
  have w344415 : b * K * K * C ≤ s := by
    calc b * K * K * C = (C * b) * (K : ℝ) ^ 2 := by ring
      _ ≤ (C * b) * (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left w226309 (by positivity)
      _ = s := by rw [w333378]
  have hs0 : 0 ≤ s := by rw [w333378]; positivity
  set w := x ^ s with w032782
  have hw1 : 1 ≤ w := Real.one_le_rpow hx1 hs0
  have hw0 : 0 ≤ w := by linarith
  set v := (x ^ A₁) ^ 2 with w895335
  have hv1 : 1 ≤ v := one_le_pow₀ (Real.one_le_rpow hx1 (by linarith))
  have w961853 : 0 ≤ v := by linarith
  have e1 : w999873 a x ^ 25 = x ^ (b * ((25 : ℕ) : ℝ)) := by
    simp only [w999873, ← w749989]
    rw [Real.rpow_mul_natCast hx0]
  have w694113 : w545642 C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ)) := by
    simp only [w545642, w897044, w999873, ← w749989, ← w347109]
    rw [Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0]
  have w033666 : w747401 C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ) * ((30 * K : ℕ) : ℝ)) := by
    rw [show w747401 C A₁ a x = w545642 C A₁ a x ^ (30 * K) from rfl, w694113, ← Real.rpow_mul_natCast hx0]
  have w543890 : 0 < w545642 C A₁ a x := by rw [w694113]; exact Real.rpow_pos_of_pos hxpos _
  have w347378 : 0 < w747401 C A₁ a x := by rw [w033666]; exact Real.rpow_pos_of_pos hxpos _
  have w125698 : w545642 C A₁ a x ^ C = x ^ (b * K * K * C) := by rw [w694113, ← Real.rpow_mul hx0]
  have w098982 : w545642 C A₁ a x ^ (25 * C) = x ^ (b * K * K * C * ((25 : ℕ) : ℝ)) := by
    rw [w694113, ← Real.rpow_mul hx0]
    congr 1
    push_cast
    ring
  have w112537 : w747401 C A₁ a x ^ C = w ^ 30 := by
    rw [w033666, ← Real.rpow_mul hx0, w032782, ← Real.rpow_mul_natCast hx0]
    congr 1
    rw [w333378]
    push_cast
    ring
  have h3C : w545642 C A₁ a x ^ C ≤ w := by
    rw [w125698, w032782]
    exact Real.rpow_le_rpow_of_exponent_le hx1 w344415
  have w034911 : 0 ≤ w545642 C A₁ a x ^ C := Real.rpow_nonneg w543890.le _
  have w143865 : (v989661 a x : ℝ) ≤ 2 * w := by
    have hy0 : 0 ≤ w999873 a x ^ 25 := by rw [e1]; positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : w999873 a x ^ 25 ≤ w := by
      rw [e1, w032782]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    simp only [v989661]
    linarith
  have w528198 : (w927159 A₁ x : ℝ) ≤ 2 * v := by
    have e : (x ^ (-A₁))⁻¹ ^ 2 = v := by rw [w895335, Real.rpow_neg hx0, inv_inv]
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (x ^ (-A₁))⁻¹ ^ 2 by positivity)
    simp only [w927159]
    rw [e] at hc ⊢
    linarith
  have hn1 : (v551004 C A₁ a x : ℝ) ≤ 2 * w ^ 25 := by
    have hy0 : 0 ≤ w545642 C A₁ a x ^ (25 * C) := Real.rpow_nonneg w543890.le _
    have hc := Nat.ceil_lt_add_one hy0
    have hy : w545642 C A₁ a x ^ (25 * C) ≤ w ^ 25 := by
      rw [w098982, w032782, ← Real.rpow_mul_natCast hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; nlinarith)
    have w798050 : 1 ≤ w ^ 25 := one_le_pow₀ hw1
    simp only [v551004]
    linarith
  have w258206 : (0 : ℝ) ≤ v551004 C A₁ a x := Nat.cast_nonneg _
  have hn2 : (w570428 C A₁ a x : ℝ) ≤ 442 * w ^ 60 := by
    have hB0 : 0 ≤ 10 * (w545642 C A₁ a x ^ C * v551004 C A₁ a x) + w747401 C A₁ a x ^ C := by
      have := Real.rpow_nonneg w347378.le C
      positivity
    have hB : 10 * (w545642 C A₁ a x ^ C * v551004 C A₁ a x) + w747401 C A₁ a x ^ C ≤ 21 * w ^ 30 := by
      have h1 : w545642 C A₁ a x ^ C * v551004 C A₁ a x ≤ w * (2 * w ^ 25) := mul_le_mul h3C hn1 w258206 hw0
      have h2 : w ^ 26 ≤ w ^ 30 := pow_le_pow_right₀ hw1 (by norm_num)
      have e : w * (2 * w ^ 25) = 2 * w ^ 26 := by ring
      rw [w112537]
      linarith
    have hsq : (10 * (w545642 C A₁ a x ^ C * v551004 C A₁ a x) + w747401 C A₁ a x ^ C) ^ 2 ≤ 441 * w ^ 60 := by
      calc (10 * (w545642 C A₁ a x ^ C * v551004 C A₁ a x) + w747401 C A₁ a x ^ C) ^ 2 ≤ (21 * w ^ 30) ^ 2 :=
            pow_le_pow_left₀ hB0 hB 2
        _ = 441 * w ^ 60 := by ring
    have hc := Nat.ceil_lt_add_one (sq_nonneg (10 * (w545642 C A₁ a x ^ C * v551004 C A₁ a x) + w747401 C A₁ a x ^ C))
    have w038015 : 1 ≤ w ^ 60 := one_le_pow₀ hw1
    simp only [w570428]
    linarith
  have hpos : ∀ y : ℝ, 0 < y → 0 < ⌈y⌉₊ := fun y hy => Nat.ceil_pos.2 hy
  refine ⟨?_, ?_⟩
  · have p0 : 0 < v989661 a x := hpos _ (by rw [e1]; exact Real.rpow_pos_of_pos hxpos _)
    have p1 : 0 < w927159 A₁ x := hpos _ (by have := Real.rpow_pos_of_pos hxpos (-A₁); positivity)
    have p2 : 0 < v551004 C A₁ a x := hpos _ (Real.rpow_pos_of_pos w543890 _)
    have w042049 : 0 < w570428 C A₁ a x := hpos _ (by
      have := Real.rpow_pos_of_pos w347378 C
      have := Real.rpow_nonneg w543890.le C
      positivity)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p0 p1) p2) w042049
  · have w188036 : x ^ w656684 C A₁ a = w ^ 200 * v * x ^ 20 := by
      have e : w656684 C A₁ a = s * ((200 : ℕ) : ℝ) + A₁ * ((2 : ℕ) : ℝ) + 1 * ((20 : ℕ) : ℝ) := by
        simp only [w656684, ← w749989, ← w347109]
        rw [w333378]
        push_cast
        ring
      rw [e, Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0,
        Real.rpow_mul_natCast hx0, Real.rpow_one]
    have w804507 : (0 : ℝ) ≤ v989661 a x := Nat.cast_nonneg _
    have w532320 : (0 : ℝ) ≤ w927159 A₁ x := Nat.cast_nonneg _
    have w504513 : (0 : ℝ) ≤ w570428 C A₁ a x := Nat.cast_nonneg _
    push_cast
    calc (v989661 a x : ℝ) * w927159 A₁ x * v551004 C A₁ a x * w570428 C A₁ a x
        ≤ (2 * w) * (2 * v) * (2 * w ^ 25) * (442 * w ^ 60) := by
          apply mul_le_mul _ hn2 w504513 (by positivity)
          apply mul_le_mul _ hn1 w258206 (by positivity)
          exact mul_le_mul w143865 w528198 w532320 (by positivity)
      _ = 3536 * w ^ 86 * v := by ring
      _ ≤ x ^ 20 * w ^ 200 * v := by
          have h1 : w ^ 86 ≤ w ^ 200 := pow_le_pow_right₀ hw1 (by norm_num)
          have h2 : (3536 : ℝ) ≤ x ^ 20 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 20)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) w961853
      _ = x ^ w656684 C A₁ a := by rw [w188036]; ring

end w920300.v599355.w148757.w361931
