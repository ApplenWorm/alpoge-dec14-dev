module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w607049

namespace w618655

def w673006 (m : ℕ) : ℕ := (m + 2) ^ ((m + 2) ^ (m + 2))

theorem w046375 (m : ℕ) : m ≤ w673006 m :=
  calc m ≤ m + 2 := by omega
    _ ≤ (m + 2) ^ ((m + 2) ^ (m + 2)) := Nat.le_self_pow (pow_pos (by omega) _).ne' _

def w742150 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (G (w673006 m)))

def w294428 (G : ℕ → ℕ) (m : ℕ) : ℕ := 8 * (m + 1) ^ 3 * (w742150 G m + 1)

def w322070 (G : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (m d : ℕ) : ℕ :=
  4 * (m + 1) ^ 3 * (w742150 G m + 1) * (C (w294428 G m) d + (w742150 G m + m + 2) ^ 2 * (d + 1))

def w988167 (g : ℕ) : ℕ := (g + 2) ^ 2

def w394852 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (w294428 G m) + G (max (w673006 m) (G (w673006 m)))

end w618655

end w387988.w607049
