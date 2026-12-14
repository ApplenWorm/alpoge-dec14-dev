import P.M51156
import P.M64282

noncomputable section
namespace w439130.w777336
open w351061 w439130.V.w121505 w007911

namespace w260776

theorem w559141 {a b L : ℕ} (hb : b + 2 ≤ size L) : w127987 a b + 2 ≤ size (L + (10 ^ 5 * (a + 1) + 1)) := by
  rw [w127987]
  generalize 10 ^ 5 * (a + 1) = E
  change b + 2 ≤ 2 ^ 2 ^ L at hb
  change (b + 2) ^ 2 ^ E + 2 ≤ 2 ^ 2 ^ (L + (E + 1))
  have h1 : (b + 2) ^ 2 ^ E ≤ 2 ^ 2 ^ (L + E) :=
    calc (b + 2) ^ 2 ^ E ≤ (2 ^ 2 ^ L) ^ 2 ^ E := Nat.pow_le_pow_left hb _
      _ = 2 ^ 2 ^ (L + E) := by rw [← pow_mul, ← pow_add]
  have h2 : 2 ≤ 2 ^ 2 ^ (L + E) := Nat.le_self_pow (by positivity) 2
  have h3 : 2 ^ 2 ^ (L + (E + 1)) = 2 ^ 2 ^ (L + E) * 2 ^ 2 ^ (L + E) := by
    rw [← pow_add, ← two_mul, ← pow_succ', Nat.add_assoc]
  rw [h3]
  generalize 2 ^ 2 ^ (L + E) = v at h1 h2 ⊢
  nlinarith

theorem w324033 {f : ℕ → ℕ} {s : ℕ} (hf : ∀ b L, b + 2 ≤ size L → f b + 2 ≤ size (L + s)) :
    ∀ (m : ℕ) {b L : ℕ}, b + 2 ≤ size L → f^[m] b + 2 ≤ size (L + m * s)
  | 0, b, L, hb => by rw [Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero]; exact hb
  | m + 1, b, L, hb => by
    rw [Function.iterate_succ_apply, Nat.add_mul, Nat.one_mul, Nat.add_comm (m * s) s, ← Nat.add_assoc]
    exact w324033 hf m (hf b L hb)

theorem w327556 (g : ℕ) : g + 2 ≤ size g := by
  change g + 2 ≤ 2 ^ 2 ^ g
  have h1 : g < 2 ^ g := Nat.lt_two_pow_self
  have h2 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  exact (Nat.succ_le_of_lt h2).trans (Nat.pow_le_pow_right (by norm_num) h1)

end w260776

open w260776 in
theorem w576690 : w777336.w260776 := by
  intro g
  generalize hK : 99 ^ 9 * (2 * (g + 1) + 1) = K
  intro G
  show ((w127987 (g + 1))^[K])^[(2 * (w127987 (g + 1))^[K] ((w127987 (g + 1))^[K] g) + 1) *
    (w127987 (g + 1))^[K] g] g ≤ size (depth g)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  obtain ⟨s, hs⟩ : ∃ s, 10 ^ 5 * (g + 1 + 1) + 1 = s := ⟨_, rfl⟩
  have w424931 : ∀ b L, b + 2 ≤ size L → w127987 (g + 1) b + 2 ≤ size (L + s) := by
    intro b L hb
    rw [← hs]
    exact w559141 hb
  have w960908 : g + (K + K) * s + 5 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    rw [← hK, ← hs]
    nlinarith [Nat.zero_le (g * g)]
  have hg0 := w327556 g
  have hP : (w127987 (g + 1))^[K + K] g ≤ w719260 2 (g + (K + K) * s) := by
    have := w324033 w424931 (K + K) hg0
    exact (by omega : (w127987 (g + 1))^[K + K] g ≤ size (g + (K + K) * s))
  have hKs : K * s ≤ (K + K) * s := Nat.mul_le_mul_right s (Nat.le_add_right K K)
  have hQ : (w127987 (g + 1))^[K] g ≤ w719260 2 (g + (K + K) * s) := by
    have := w324033 w424931 K hg0
    exact (by omega : (w127987 (g + 1))^[K] g ≤ size (g + K * s)).trans (w124848 2 (by omega))
  generalize (w127987 (g + 1))^[K + K] g = P at hP ⊢
  generalize (w127987 (g + 1))^[K] g = Q at hQ ⊢
  have h3 := w324033 w424931 (K * ((2 * P + 1) * Q)) hg0
  have w717890 : P + P ≤ w719260 2 (g + (K + K) * s + 1) := w518564 hP hP (by omega) (by omega)
  have w322482 : 2 * P + 1 ≤ w719260 2 (g + (K + K) * s + 2) := by
    rw [two_mul]
    exact w676935 w717890 (by omega)
  have hN : (2 * P + 1) * Q ≤ w719260 2 (g + (K + K) * s + 3) := w383766 w322482 hQ (by omega) (by omega)
  have hD : K * s ≤ w719260 2 (g + (K + K) * s) := w768498 (by omega)
  have w393929 : K * ((2 * P + 1) * Q) * s ≤ w719260 2 (g + (K + K) * s + 4) := by
    rw [show K * ((2 * P + 1) * Q) * s = (2 * P + 1) * Q * (K * s) by ring]
    exact w383766 hN hD (by omega) (by omega)
  have h4 : g + K * ((2 * P + 1) * Q) * s ≤ w719260 2 (10 ^ 24 * (g + 2) ^ 2) :=
    w518564 (w768498 (Nat.le_add_right g ((K + K) * s))) w393929 (by omega) (by omega)
  exact (Nat.le_add_right _ 2).trans (h3.trans (w124848 2 h4))

end w439130.w777336
