module

public import P.M00513
public import P.M48164

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w811983

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

def w210353 (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : w228079 r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def w122678 {sc : w816080} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (g α)) :
    w889322 w (∀ α, ZMod (Q α)) :=
  w889322.v361912 fun α => w889322.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).tow223076.tow889322

def w334957 (P : Nat.Primes) (n : ℕ) (a : Φ → w228079 r) (E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : v617641) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then w381257 Finset.univ fun φ => w497057 (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

def w922794 (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : w131897 → ∀ α : Φ × Fin (r + 1), ZMod (Q α)) :
    (w.core P).W'.M.F :=
  w381257 (Finset.range r) (fun i => w851296 (w.core P).W' fun o => w242337 i (A o)) ⊞₂
    ρ₀ • w851296 (w.core P).W' A

end w920300.v173046.w811983
