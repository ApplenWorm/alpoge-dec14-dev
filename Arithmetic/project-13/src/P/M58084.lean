import P.M15747
import Mathlib.Tactic.Linarith

namespace w439130.w078010

private theorem w335010 {y : ℕ} (hy : 1 ≤ y) : 3 * y + 3 + 2 ≤ (y + 2) ^ 2 := by
  nlinarith

private theorem w932518 {y : ℕ} (hy : 1 ≤ y) (E : ℕ) :
    (3 * y + 3 + 2) ^ (6 * E) ≤ (y + 2) ^ (12 * E) := by
  calc (3 * y + 3 + 2) ^ (6 * E) ≤ ((y + 2) ^ 2) ^ (6 * E) :=
        Nat.pow_le_pow_left (w335010 hy) _
    _ = (y + 2) ^ (12 * E) := by rw [← pow_mul]; congr 1; ring

theorem w336920 {y : ℕ} (hy : 1 ≤ y) :
    (3 * y + 3 + 2) ^ (6 * 10 ^ 18) ≤ (y + 2) ^ (2 * 10 ^ 19) := by
  rw [show (2 : ℕ) * 10 ^ 19 = 20 * 10 ^ 18 by norm_num]
  generalize 10 ^ 18 = E
  exact (w932518 hy E).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem w372013 {T g A : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A) :
    w529892 T g ≤ (g + 2) ^ (A + 2) := by
  unfold w529892
  have h1 : T * (g + 1) ≤ (g + 2) ^ (A + 1) := by
    rw [pow_succ]; exact Nat.mul_le_mul hT (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ (g + 2) (A + 1)]
  generalize (g + 2) ^ (A + 1) = P at h1 h2 ⊢
  nlinarith

private theorem w900850 {T g n A : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A)
    (hn : n ≤ g) :
    w201044 T g n + 2 ≤ (g + 2) ^ (A + 7) := by
  unfold w201044
  have hm : n * g + g + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h1 : w529892 T g * (n * g + g + 1) ≤ (g + 2) ^ (A + 4) := by
    rw [show A + 4 = (A + 2) + 2 by omega, pow_add]
    exact Nat.mul_le_mul (w372013 hT hA) hm
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [show A + 7 = (A + 4) + 3 by omega, pow_add]
  generalize w529892 T g * (n * g + g + 1) = s at h1
  generalize (g + 2) ^ (A + 4) = P at h1 h2 ⊢
  nlinarith [Nat.mul_le_mul_left g h1, Nat.zero_le (P * g ^ 3), Nat.zero_le (P * g ^ 2),
    Nat.zero_le (P * g)]

private theorem w757471 {T g n A : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A) (hn : n ≤ g) :
    g + n + g + w529892 T g + 2 ≤ (g + 2) ^ (A + 7) := by
  have ht := w372013 hT hA
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (g + 2) ^ (A + 2) * 2 ≤ (g + 2) ^ (A + 7) := by
    rw [show A + 7 = (A + 2) + 5 by omega, pow_add (g + 2) (A + 2) 5]
    exact Nat.mul_le_mul_left _
      ((show 2 ≤ 2 ^ 5 by norm_num).trans (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 5))
  nlinarith

private theorem w342134 {T g n len A L : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A)
    (hn : n ≤ g) (hlen : len ≤ L) :
    w308124 T g n len ≤ ((g + 2) ^ (A + 7)) ^ (10 * (L + 1)) := by
  unfold w308124
  have hD : 1 ≤ (g + 2) ^ (A + 7) := Nat.one_le_pow _ _ (by omega)
  calc ((g + n + g + w529892 T g + 2) * (w201044 T g n + 2) ^ len) ^ 10
        ≤ ((g + 2) ^ (A + 7) * ((g + 2) ^ (A + 7)) ^ len) ^ 10 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul (w757471 hT hA hn)
          (Nat.pow_le_pow_left (w900850 hT hA hn) _)) _
    _ = ((g + 2) ^ (A + 7)) ^ (10 * (len + 1)) := by
        rw [← pow_succ', ← pow_mul, mul_comm]
    _ ≤ ((g + 2) ^ (A + 7)) ^ (10 * (L + 1)) := Nat.pow_le_pow_right hD (by omega)

private theorem w317243 {T g n len A L : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A)
    (hg : 1 ≤ g) (hn : n ≤ g) (hlen : len ≤ L) :
    w089089 T g n len + 2 ≤ (g + 2) ^ ((A + 7) * (30 * (L + 1) + 1)) := by
  unfold w089089
  have hc := w342134 hT hA hn hlen
  have ht := w372013 hT hA
  have h7 : (g + 2) ^ (A + 2) ≤ (g + 2) ^ (A + 7) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 7) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 3 ≤ (g + 2) ^ (A + 7) := le_trans (by nlinarith) hsq
  rw [pow_mul]
  generalize (g + 2) ^ (A + 7) = D at hc h7 hsq h3 ⊢
  have hc3 : w308124 T g n len ^ 3 ≤ D ^ (30 * (L + 1)) := by
    rw [show 30 * (L + 1) = 10 * (L + 1) * 3 by ring, pow_mul]
    exact Nat.pow_le_pow_left hc 3
  have hU : D ≤ D ^ (30 * (L + 1)) := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ (30 * (L + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ D (30 * (L + 1))]
  generalize D ^ (30 * (L + 1)) = U at hc3 hU ⊢
  nlinarith

private theorem w988879 {A E X y : ℕ} (hA : A ≤ 12 * E) (hE : 2 ≤ E)
    (hX : X ≤ (y + 2) ^ (12 * E)) :
    A + (A + 7) * (30 * (y + 1) + 1) * X ≤ (y + 2) ^ (20 * E) := by
  have hS : 1 ≤ (y + 2) ^ (12 * E) := Nat.one_le_pow _ _ (by omega)
  have w462571 : 1024 * E ≤ (y + 2) ^ (E + 10) := by
    calc 1024 * E ≤ 1024 * 2 ^ E := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
      _ = 2 ^ (E + 10) := by rw [pow_add]; ring
      _ ≤ (y + 2) ^ (E + 10) := Nat.pow_le_pow_left (by omega) _
  have w619423 : (y + 2) ^ (E + 10) * (y + 2) ≤ (y + 2) ^ (8 * E) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (y + 2) ^ (20 * E) = (y + 2) ^ (8 * E) * (y + 2) ^ (12 * E) := by
    rw [← pow_add]; congr 1; ring
  have hQ : (A + 7) * (30 * (y + 1) + 1) ≤ 19 * E * (31 * (y + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hsplit]
  generalize (y + 2) ^ (12 * E) = S at hX hS ⊢
  generalize (y + 2) ^ (E + 10) = R at w462571 w619423
  generalize (y + 2) ^ (8 * E) = V at w619423 ⊢
  have h1 : (A + 7) * (30 * (y + 1) + 1) * X ≤ 19 * E * (31 * (y + 2)) * S := Nat.mul_le_mul hQ hX
  have h2 : 1024 * E * (y + 2) ≤ V := le_trans (Nat.mul_le_mul_right _ w462571) w619423
  have h3 : 1024 * E * (y + 2) * S ≤ V * S := Nat.mul_le_mul_right _ h2
  nlinarith [Nat.zero_le (E * y * S), Nat.zero_le (E * S)]

private theorem w124847 {T g n len y K E : ℕ} (hT : T ≤ (2 * g + 6) ^ K)
    (hK1 : 1 ≤ K) (hK : K ≤ 6 * E) (hE : 2 ≤ E) (hn : n ≤ y) (hlen : len ≤ y) (hy : y ≤ g)
    (hy1 : 1 ≤ y) :
    T * (w089089 T g n len + 2) ^ ((3 * y + 3 + 2) ^ (6 * E)) ≤
      (g + 2) ^ ((y + 2) ^ (20 * E)) := by
  have hg : 1 ≤ g := hy1.trans hy
  have hT' : T ≤ (g + 2) ^ (2 * K) := by
    refine hT.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hk := w317243 hT' (by omega) hg (hn.trans hy) hlen
  have hX := w932518 hy1 E
  have w354342 := w988879 (A := 2 * K) (by omega) hE hX
  calc T * (w089089 T g n len + 2) ^ ((3 * y + 3 + 2) ^ (6 * E))
        ≤ (g + 2) ^ (2 * K) *
            ((g + 2) ^ ((2 * K + 7) * (30 * (y + 1) + 1))) ^ ((3 * y + 3 + 2) ^ (6 * E)) :=
        Nat.mul_le_mul hT' (Nat.pow_le_pow_left hk _)
    _ = (g + 2) ^ (2 * K + (2 * K + 7) * (30 * (y + 1) + 1) * (3 * y + 3 + 2) ^ (6 * E)) := by
        rw [← pow_mul, ← pow_add]
    _ ≤ (g + 2) ^ ((y + 2) ^ (20 * E)) := Nat.pow_le_pow_right (by omega) w354342

theorem w614152 {T g n len y : ℕ} (hT : T ≤ (2 * g + 6) ^ 11 ^ 18) (hn : n ≤ y)
    (hlen : len ≤ y) (hy : y ≤ g) (hy1 : 1 ≤ y) :
    T * (w089089 T g n len + 2) ^ ((3 * y + 3 + 2) ^ (6 * 10 ^ 18)) ≤
      (g + 2) ^ ((y + 2) ^ (2 * 10 ^ 19)) := by
  have hK1 : 1 ≤ (11 : ℕ) ^ 18 := by norm_num
  have hK : (11 : ℕ) ^ 18 ≤ 6 * 10 ^ 18 := by norm_num
  have hE : 2 ≤ (10 : ℕ) ^ 18 := by norm_num
  rw [show (2 : ℕ) * 10 ^ 19 = 20 * 10 ^ 18 by norm_num]
  generalize 11 ^ 18 = K at hT hK1 hK
  generalize 10 ^ 18 = E at hK hE ⊢
  exact w124847 hT hK1 hK hE hn hlen hy hy1

end w439130.w078010
