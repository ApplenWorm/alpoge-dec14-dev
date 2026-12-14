module
public import P.M65273
public import P.M98151

@[expose] public section

namespace w387988.w703637

open Polynomial Finset w387988

def w841495 {σ : Type*} (e H : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ e ∧ ∀ s, |P.coeff s| ≤ (H : ℤ)

def w123754 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      v084879 (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1))
        (fun L => L / d + C f.natDegree H d n)

def w924002 (n e H : ℕ) : ℕ := 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H)

def w133703 (e : ℕ) : ℕ := 2 * e * e + e

def w760634 (n e H : ℕ) : ℕ :=
  ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H) ^ (2 * e + 1)

def w700048 (e : ℕ) : ℕ := w133703 e + e

def w140487 (n e H : ℕ) : ℕ := (e + 1) ^ n * H * w760634 n e H

def w986041 (s e : ℕ) : ℕ := s * w133703 e

def w599867 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H => H
  | s + 1, n, e, H =>
    (w133703 e + 1) ^ n * w760634 n e (w924002 (n + 1) e H) *
        w599867 s n e (w924002 (n + 1) e H) + H

def w272659 (n e : ℕ) : ℕ := 2 ^ n * (e + 1)

def w558849 (n E w619460 e a : ℕ) : ℕ :=
  w619460 + 2 * e * w272659 n E + w272659 n E + 2 * e * ((a + 1) * (E + 1) + 1)

def w425729 (n E w619460 a z : ℕ) : ℕ := z ^ (a + 1) + (E + 1) ^ n * w619460 * 2 ^ E + 1

def w707188 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H, _ => H
  | n + 1, s, e, H, a =>
    w707188 n (s * (e + 1)) e H a +
      s * w558849 n (w986041 s e) (w599867 s n e H) e a

def w957334 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | n + 1, s, e, H, a, z =>
    w957334 n (s * (e + 1)) e H a z +
      w425729 n (w986041 s e) (w599867 s n e H) a z

def w945748 (r A : ℕ) : ℕ := r + 1 + A

def w620742 (r A : ℕ) : ℕ := 2 * r ^ 2 * (2 + A)

def w202822 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (s J : ℕ) : ℕ := C J (J ^ J) s 0 + J * J

def w841892 (r A a : ℕ) : ℕ :=
  r * (2 * r * (a + 1) * (3 * (w945748 r A + w945748 1 2) + w620742 r A + 1))

def w355191 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) : ℕ :=
  3 ^ (4 + 2 * J * J + ∑ s ∈ range (r + 1), w202822 C s J) + (J + 1) ^ (2 * (a + 1))

def w870271 (r b : ℕ) : ℕ := 18 * (r + 1) * (b + 1)

def w265559 (r A a b : ℕ) : ℕ := 6 * w841892 r A a * (b + 1) + 1

def w675055 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r A a b z : ℕ) : ℕ :=
  w355191 C r a (w265559 r A a b) + z ^ (2 * (a + 1)) +
    (6 * (b + 1) * (w841892 r A a + r * w265559 r A a b)) ^ (a + 1) +
    w265559 r A a b

def w060991 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, H, _, _ => H
  | n + 1, e, H, a, b =>
    w060991 n e (w924002 (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * w707188 (n + 1) 2 e (w924002 (n + 1) e H) a +
      4 * (b + 1) * w707188 (n + 1) 2 (w700048 e)
        (w140487 n e (w924002 (n + 1) e H)) a +
      w870271 e (4 * b + 3)

def w315261 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | n + 1, e, H, a, b =>
    w315261 C n e (w924002 (n + 1) e H) a (4 * b + 3) +
      w957334 (n + 1) 2 e (w924002 (n + 1) e H) a (w060991 (n + 1) e H a b) +
      w957334 (n + 1) 2 (w700048 e) (w140487 n e (w924002 (n + 1) e H)) a
        (w060991 (n + 1) e H a b) +
      w675055 C e (e + 1) a (4 * b + 3) (w060991 (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * w924002 (n + 1) e H + 2

def w934461 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (n e H k a b : ℕ) : ℕ :=
  w315261 C n e H a (3 * b + 2) +
    (6 * n * (b + 1) * 4 ^ (k * w060991 n e H a (3 * b + 2)) + 1) ^ (a + 1)

end w387988.w703637
