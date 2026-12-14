import P.M33178
import P.M08536

section

namespace w403962.w820376.w552837
open w439130 NumberField

theorem w459610 : w096169 := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₁, h₂, h₃⟩
  refine ⟨S, o, o', h₁, hG.trans h₂, fun C hC =>
      ⟨fun q h => (h₃ C hC).1 q fun a => ?_, fun h => (h₃ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, h⟩ := h a
  exact ⟨c, hc, fun l => h (f l)⟩

theorem w239210 (d n L : ℕ) : L + 1 ≤ w476793 d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem w213570 {b : ℕ} (hb : 16 ≤ b) : w759676.w393822.w888053 b ≤ b ^ 16 := by
  have p : ∀ {i j : ℕ}, i ≤ j → b ^ i ≤ b ^ j := Nat.pow_le_pow_right (by omega)
  have h : w759676.w393822.w888053 b = b ^ 8 + 3 * b ^ 7 + 5 * b ^ 6 + 10 * b ^ 5 + 5 *
      b ^ 4 + 6 *
      b ^ 3 + 2 * b ^ 2 + 4 * b ^ 1 := by
    simp only [w759676.w393822.w888053, w759676.w393822.w074487,
        w759676.w393822.w249736, w759676.w393822.w227166,
        w759676.w393822.w774553]
    ring
  have w376869 : 16 ^ 8 * b ^ 8 ≤ b ^ 16 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 8)).trans_eq
      (by ring)
  have := p (by norm_num : 7 ≤ 8)
  have := p (by norm_num : 6 ≤ 8)
  have := p (by norm_num : 5 ≤ 8)
  have := p (by norm_num : 4 ≤ 8)
  have := p (by norm_num : 3 ≤ 8)
  have := p (by norm_num : 2 ≤ 8)
  have := p (by norm_num : 1 ≤ 8)
  omega

theorem w113920 : w631774 := by
  intro hD w512847 hM hS d n F _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have pos : ∀ s L, 0 < v088870 d n s L := by
    rintro (_ | s) L
    exacts [Nat.succ_pos _, Nat.pow_pos (Nat.succ_pos _)]
  have w731930 : ∀ {L L' : ℕ}, L ≤ L' → 2 ^ 2 ^ L ≤ 2 ^ 2 ^ L' := fun h =>
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)
  have w641148 : ∀ L : ℕ, L < 2 ^ 2 ^ L := fun L => Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
  have w279962 : 0 ≤ w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (w293640 x₀) (div_nonneg
        (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
      (Nat.cast_nonneg d))
  have C0 : (0 : ℝ) ≤ w735854 d n := Nat.cast_nonneg _
  have hC : (w735854 d n : ℝ) ≤ w351061.ht x₀ := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d) := by
      positivity
    linarith
  have hY : w351061.ht x₀ / (n + 2) ≤ w351061.ht x₀ - w351061.w647290
      x₀ - Real.log |(discr F : ℝ)| / d := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : (n + 2) / (n + 1) * (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d) ≤ w351061.ht x₀ := by
      rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have w920414 : ∀ s r L X : ℕ, s + r = d → d + n + 2 ≤ L → 2 ≤ X →
      w759676.v750023 X (2 ^ 2 ^ L) s r (w759676.w913974 d x₀) → v088870 d n s L * Real.log X
          ≤ w351061.ht x₀ →
          False := by
    intro s
    induction s with
    | zero =>
      intro r L X hr hL hX S w513829
      obtain rfl : r = d := by omega
      exact (w512847 X _ r F x₀ hd hX (by have := w641148 L; omega) S).not_ge w513829
    | succ s ih =>
      intro r L X hr hL hX S w513829
      rw [v088870] at w513829
      have w828684 := pos s (w476793 d n L + 6)
      have hL' := w239210 d n L
      have step := hS d n L (2 * v088870 d n s (w476793 d n L + 6)) X
          (s + 1) r F x₀ S hd h0 h1 hr s.succ_pos hX hL hY
      have next := ih (r + 1) (w476793 d n L + 6)
      generalize v088870 d n s (w476793 d n L + 6) = Q at w513829 w828684 step next
      generalize w476793 d n L = L' at w513829 hL' step next
      have w702372 : 0 ≤ Real.log X := Real.log_natCast_nonneg X
      have low : ∀ {a : ℕ}, a ≤ (4 * Q + 2) ^ 2 ^ 2 ^ L' → a * Real.log X ≤ w351061.ht x₀ := fun h =>
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) w702372).trans w513829
      obtain ⟨X', w477127, hX1, hX2⟩ := w759676.w095991.w894557 (J := w351061.ht x₀) w828684 hX
          (by
        exact_mod_cast low (a := 4 * Q) ((Nat.le_add_right _ 2).trans
            (Nat.le_self_pow (by positivity) _)))
      have hX' := hX.trans w477127
      have e1 : 2 ^ 2 ^ (L' + 1) = 2 ^ 2 ^ L' * 2 ^ 2 ^ L' := by rw [pow_succ, pow_mul, sq]
      have w456038 := w641148 L'
      have hrel : w759676.w739731 X' (2 ^ 2 ^ (L' + 1)) S.v812463 :=
        hM.2 _ _ _ _ _ _ hX' le_rfl (by
          rw [e1]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
          (w759676.w095991.w076696 s.succ_pos (by omega) hX' hX2
              (step (low (Nat.pow_le_pow_left (by omega) _))))
      obtain ⟨S', hS'⟩ := hM.1 _ _ _ _ _ _ _ _ S hX w477127 (w731930 (by omega : L ≤ L' + 1))
      obtain ⟨S''⟩ := hD X' _ s r d _ S' hr hX' (by have := w641148 (L' + 1); omega) (hS' ▸ hrel)
      obtain ⟨S₃, -⟩ := hM.1 _ _ _ (2 ^ 2 ^ (L' + 6)) _ _ _ _ S'' hX' le_rfl
        ((w213570 (w731930 (by omega : 2 ≤ L' + 1))).trans (by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right two_pos
              (by rw [show L' + 6 = L' + 1 + 5 by ring, pow_add _ _ 5]; omega)))
      exact next X' (by omega) (by omega) hX' S₃ hX1
  refine w920414 d 0 _ 2 rfl le_rfl le_rfl (w759676.w095991.v317341 _ _) (le_trans ?_ hC)
  exact mul_le_of_le_one_right C0 (by push_cast; linarith [Real.log_two_lt_d9])

theorem w809075 {d n L : ℕ} (hL : d + 2 ≤ L) : w476793 d n L + 6 ≤
    (d + 3).factorial ^ 75 * (n + 2) * L := by
  have w182488 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  rw [w476793, w289288, w006416]
  generalize (d + 3).factorial = f at w182488
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) w182488]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left w182488 18)
  have h3 : 0 < (f ^ 19) ^ 3 * (n + 2) * L := Nat.mul_pos (by positivity) (by omega)
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + 6 := by gcongr; omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) := by linarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

theorem w200403 (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    v088870 d n s L ≤ 2 ^ 2 ^ 2 ^ (((d + 3).factorial ^ 75 * (n + 2)) ^ s * L + s + 1) := by
  have w160042 : 0 < (d + 3).factorial ^ 75 * (n + 2) := by positivity
  have step := fun L => w809075 (d := d) (n := n) (L := L)
  generalize (d + 3).factorial ^ 75 * (n + 2) = A at w160042 step
  induction s with
  | zero =>
    intro L hL
    have h : 16 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (n := 2) two_pos
        (Nat.pow_le_pow_right (n := 2) two_pos (by omega : 2 ≤ L))
    have h' : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
    rw [v088870, w759676.w218129, pow_zero, one_mul]
    calc _ ≤ (2 ^ 2 ^ L) ^ 3 := by nlinarith [Nat.mul_le_mul_left (2 ^ 2 ^ L * 2 ^ 2 ^ L) h]
      _ ≤ 2 ^ 2 ^ (L + 2) := by
        rw [← pow_mul, pow_add 2 L]
        exact Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h')
  | succ s ih =>
    intro L hL
    have h₁ := w239210 d n L
    have h₂ := ih (w476793 d n L + 6) (by omega)
    have h₃ : A ^ s * (w476793 d n L + 6) ≤ A ^ (s + 1) * L := by
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (step L hL)
    have h₄ : w476793 d n L + 6 ≤ A ^ s * (w476793 d n L + 6) :=
        Nat.le_mul_of_pos_left _ (by positivity)
    rw [v088870]
    generalize v088870 d n s (w476793 d n L + 6) = Q at h₂
    generalize A ^ s * (w476793 d n L + 6) = E at h₂ h₃ h₄
    generalize w476793 d n L = L' at h₄
    have h₅ : 4 ≤ 2 ^ 2 ^ (E + s + 1) :=
      Nat.pow_le_pow_right (n := 2) two_pos
          (Nat.pow_le_pow_right (n := 2) two_pos (by omega : 1 ≤ E + s + 1))
    have h₆ : 2 ^ L' < 2 ^ (E + s + 1) := Nat.pow_lt_pow_right one_lt_two (by omega)
    have h₇ : 0 < 2 ^ 2 ^ 2 ^ (E + s + 1) := by positivity
    calc _ ≤ (2 ^ (2 ^ 2 ^ (E + s + 1) + 3)) ^ 2 ^ 2 ^ L' :=
          Nat.pow_le_pow_left (by rw [pow_add _ _ 3]; omega) _
      _ ≤ (2 ^ 2 ^ (2 ^ (E + s + 1) + 1)) ^ 2 ^ 2 ^ L' :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (by rw [pow_succ 2 (2 ^ _)]; omega)) _
      _ ≤ 2 ^ 2 ^ 2 ^ (E + s + 1 + 1) := by
        rw [← pow_mul, ← pow_add, pow_succ 2 (E + s + 1)]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
      _ ≤ _ := Nat.pow_le_pow_right two_pos
          (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))

theorem w753731 : w792729 := fun d n => by
  refine (w200403 d n d _ (by omega)).trans
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)))
  have f : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  change _ ≤ (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)
  generalize (d + 3).factorial = g at f
  have w586492 : 0 < g := by omega
  have w160042 : 0 < (g ^ 75 * (n + 2)) ^ d := by positivity
  calc _ ≤ (g ^ 75 * (n + 2)) ^ d * (d + n + 2 + d + 1) := by nlinarith
    _ ≤ (g ^ 75 * (n + 2)) ^ d * (g * (n + 2)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = g ^ (75 * d + 1) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w586492 (by omega))

end w403962.w820376.w552837
