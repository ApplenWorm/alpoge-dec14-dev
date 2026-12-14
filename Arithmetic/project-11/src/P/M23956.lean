import P.M06879
import P.M11504
import P.M84161
import P.M22662

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w403962
open w357961 w357961.w075803 w357961.w075803.w700974

structure w799988 (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  w115411 : Real.log J ≤ t
  w310904 : 20 ≤ J
  w376248 : 20 ≤ b
  w959163 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  w972475 : t ^ C ≤ J
  w845750 : t ^ (10 * (b + 30)) ≤ J

structure w453574 {A : v746865} (d : v622112 A) (n : ℕ) where
  w156421 : ℕ
  w108272 : ℕ
  w888671 : ℝ
  scale : ℝ
  w872210 : d.w339979 w888671
  w865349 : w799988 n w156421 w108272 w888671 scale (Real.log scale)
  w515110 : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  w530544 : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  w647818 : w556548 d w156421 w108272 scale
    (w757148 (1 / 2) (v066965 scale) (Real.log scale ^ w156421)) w515110
  w453731 : ∀ P : Nat.Primes, scale ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * scale ^ 10 →
    w560388.w480668.w703644 (v066965 scale)
      (w757148 (1 / 2) (v066965 scale) (Real.log scale ^ w156421))
      (w682037 w156421 scale) (w530544 P) (w515110 P)

namespace w453574
variable {A : v746865} {d : v622112 A} {n : ℕ}

def w954426 (W : w453574 d n) : ℝ := Real.log W.scale

def w847019 (W : w453574 d n) : Finset ℝ :=
  w757148 (1 / 2) (v066965 W.scale) (Real.log W.scale ^ W.w156421)

end w453574

def w654617 : ℝ := 10 ^ 30

def w251257 {A : v746865} (d : v622112 A) (n : ℕ) : Filter (w453574 d n) :=
  Filter.principal {W | w654617 ≤ W.w954426}

class w729094 (Q x : ℝ) (w : outParam ℤ) : Prop where
  abs_le : |x| ≤ Q ^ w

def w515762 (J : ℝ) : Finset Nat.Primes :=
  ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

namespace w453574
variable {A : v746865} {d : v622112 A} {n : ℕ} (W : w453574 d n)

def w854715 : ℕ := ⌊W.w954426 ^ (W.w156421 + 5)⌋₊

def w355152 : ℝ := 3 / √W.w954426

def w192396 : ℝ :=
  2 * W.w954426 ^ 2 * (W.w954426 ^ (W.w156421 + W.w108272) +
    2 * W.w888671 * W.w954426 ^ (2 * W.w156421 + 10))

def w262189 : ℝ := 2 * W.w954426 ^ 2 * (3 + 2 * W.w954426 ^ (W.w156421 - 5))

def w199728 : ℝ := √(2 * n) * v066965 W.scale * (w682037 W.w156421 W.scale : ℝ)

def w249695 (k : ℕ) (s : ℝ) : ℝ := v066965 W.scale * (n * w927159 W.scale W.w847019) +
  2 * n * k * (2 + 2 * n + n * s) * (W.w847019.card + 1) ^ 2 *
    (w682037 W.w156421 W.scale : ℝ) ^ 2 / ⌈W.scale ^ 10⌉₊

end w453574

end w403962
