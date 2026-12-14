module
public import P.M15122
import P.M35996

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V.w618655 w387988.w233111 w387988.w897473

theorem w331796 {G : ℕ → ℕ} (hG : w767388 G) {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    n * G (2 * n + r + 6) + 2 * n + 4 ≤ G^[99] (n + r) ∧
    G n ^ (2 * (2 * n + r + 7)) * n * 16 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤ G^[99] (n + r) ∧
    2 * (2 * n + r + 7) * G n + n + 1 ≤ G^[99] (n + r) := by
  obtain ⟨-, -, -, hmono, w252694, -⟩ := w174552 G hG
  obtain ⟨b, hb⟩ : ∃ b, b = n + r := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * n + r + 7 := ⟨_, rfl⟩
  rw [← hb, ← ha]
  have w102386 : G (2 * n + r + 6) ≤ G a := hG.1 (by omega)
  have up : ∀ {x : ℕ} (i j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b :=
    fun i j hx hij => hx.trans (hmono i j b b hij le_rfl)
  have w143865 : n ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hsq : 2 * b + 7 ≤ (b + 2) ^ 2 := by nlinarith
  have w350689 : a ≤ G^[1] b := by
    rw [Function.iterate_one]
    calc a ≤ 2 * b + 7 := by omega
      _ ≤ (b + 2) ^ 2 := hsq
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  have w875819 : G n ≤ G^[3] b := up 1 3 (w252694 0 b n n w143865 w143865).2.2.2.2.2 (by omega)
  have w773225 : a ≤ G^[3] b := up 1 3 w350689 (by omega)
  have hn3 : n ≤ G^[3] b := up 0 3 w143865 (by omega)
  have w292498 : G a ≤ G^[3] b := up 2 3 (w252694 1 b a a w350689 w350689).2.2.2.2.2 (by omega)
  have w536068 : 2 * a ≤ G^[4] b := by rw [two_mul]; exact (w252694 3 b a a w773225 w773225).1
  refine ⟨?_, ?_, ?_⟩
  · have h1 : n * G a ≤ G^[4] b := (w252694 3 b n _ hn3 w292498).2.1
    have h2 : n * G a + a ≤ G^[5] b := (w252694 4 b _ a h1 (up 3 4 w773225 (by omega))).1
    calc n * G (2 * n + r + 6) + 2 * n + 4 ≤ n * G a + a := by
          have := Nat.mul_le_mul_left n w102386; omega
      _ ≤ G^[5] b := h2
      _ ≤ G^[99] b := up 5 99 le_rfl (by omega)
  · have h1 : G n ^ (2 * a) ≤ G^[5] b := (w252694 4 b _ _ (up 3 4 w875819 (by omega)) w536068).2.2.1
    have h2 : G n ^ (2 * a) * n ≤ G^[6] b := (w252694 5 b _ _ h1 (up 3 5 hn3 (by omega))).2.1
    have h3 : G n ^ (2 * a) * n * (2 * a) ≤ G^[7] b := (w252694 6 b _ _ h2 (up 4 6 w536068 (by omega))).2.1
    have h4 : a * G a ≤ G^[4] b := (w252694 3 b _ _ w773225 w292498).2.1
    have h5 : 2 * (a * G a) ≤ G^[5] b := by rw [two_mul]; exact (w252694 4 b _ _ h4 h4).1
    have w911673 : 2 ^ (2 * (a * G a)) ≤ G^[7] b := up 6 7 (w252694 5 b _ _ h5 h5).2.2.2.1 (by omega)
    have h7 : G n ^ (2 * a) * n * (2 * a) * 2 ^ (2 * (a * G a)) ≤ G^[8] b := (w252694 7 b _ _ h3 w911673).2.1
    have w444877 : 3 ^ (a * G a) ≤ 2 ^ (2 * (a * G a)) := by
      rw [pow_mul (2 : ℕ) 2 (a * G a)]; exact Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) _
    calc G n ^ (2 * a) * n * 16 * 3 ^ (a * G a)
        ≤ G n ^ (2 * a) * n * (2 * a) * 2 ^ (2 * (a * G a)) := by
          gcongr; omega
      _ ≤ G^[8] b := h7
      _ ≤ G^[99] b := up 8 99 le_rfl (by omega)
  · have h1 : 2 * a * G n ≤ G^[5] b := (w252694 4 b _ _ w536068 (up 3 4 w875819 (by omega))).2.1
    have h2 : 2 * a * G n + a ≤ G^[6] b := (w252694 5 b _ _ h1 (up 3 5 w773225 (by omega))).1
    calc 2 * a * G n + n + 1 ≤ 2 * a * G n + a := by omega
      _ ≤ G^[6] b := h2
      _ ≤ G^[99] b := up 6 99 le_rfl (by omega)

end w387988.Integral
