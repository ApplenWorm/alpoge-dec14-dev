import P.M38924

namespace w595962

open NumberField Height Matrix Module w807688

variable {g : ℕ}

noncomputable def w252331 (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def w450381 (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ (L : w870640) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), w252331 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

def w893818 (R : List (List ℤ)) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ c c', ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧
  l.foldr (fun (a : ℤ) s => a + w252331 Ω c / w252331 Ω c' * s) 0 = 0

def w148009 (P : ℕ → ℕ → Prop) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : w870640) [NumberField K] (A : w589644 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ w300491 A σ),
    P (dim A) (finrank ℚ K) → finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : w793557 K) (E : v200799 w), n < E.p → w966096 A w) → w236420 (U := U) t u →
    ∃ (Ω : Matrix (Fin (8 * dim A)) (Fin (8 * dim A)) ℂ) (N : Matrix _ (Fin (dim A)) ℂ) (Q : Matrix _ _ ℂ),
      w242173.K.w421579 Ω ∧ (∀ z, u (Q *ᵥ N *ᵥ z) = u z) ∧
      (∀ m : _ ⊕ Fin (8 * dim A) → ℤ, u (Q *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ z, u z = 0 ↔ ∃ m : _ ⊕ Fin (8 * dim A) → ℤ, N *ᵥ z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      w450381 (H n) Ω ∧ w893818 (R n) Ω

def w301524 : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : w870640) [NumberField K] (A : w589644 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ w300491 A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ), finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : w793557 K) (E : v200799 w), n < E.p → w966096 A w) → w236420 (U := U) t u → w242173.K.w421579 Ω → N.det ≠ 0 →
    (∀ z, u (N *ᵥ z) = 0 → ∃ m : _ ⊕ Fin (dim A) → ℤ, z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim A) → ℤ, n.factorial • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    w450381 (H n) Ω ∧ w893818 (R n) Ω

def w074437 : Prop :=
  (w791771 → ∀ g d, w148009 fun g' d' => g' = g ∧ d' ≤ d) ∧ (w377807 → w148009 fun _ _ => True) ∧
    ∀ M C, w490655 → Computable M → Computable₂ C → w528229 M C → w301524

end w595962
