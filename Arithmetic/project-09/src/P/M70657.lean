module
public import P.M34407

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

def w358923 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K),
  (w854558 g y a → w854558 g y (-a) ∧ w854558 (2 * g) y a⁻¹) ∧ (∀ i, w854558 1 y (y i)) ∧
    ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (g + 1) y (m : K)

def w774416 : Prop := ∀ (E : w198150) (g : ℕ) (a : E.K), w854558 g E.y a →
  ∃ (c : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), v992012 g c ∧ aeval E.y c ≠ 0 ∧ W.Monic ∧
    w596923 (g * g) W ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y c * a) = 0

def w373506 : Prop := ∀ {τ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial τ ℤ)) (s : ℕ),
  (∀ i j, v992012 s (M i j)) → w596923 ((Fintype.card ι + s + 1) ^ 2) M.charpoly

def w466299 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ))
  (α β : K), V.Monic → W.Monic → w596923 n V → w596923 n W → V.eval₂ (aeval y).toRingHom α = 0 →
    W.eval₂ (aeval y).toRingHom β = 0 → ∃ (N : ℕ) (S P : Matrix (Fin N) (Fin N) (MvPolynomial τ ℤ)), N ≤ n ^ 2 ∧
      (∀ i j, v992012 (2 * n) (S i j) ∧ v992012 (2 * n) (P i j)) ∧
      S.charpoly.eval₂ (aeval y).toRingHom (α + β) = 0 ∧ P.charpoly.eval₂ (aeval y).toRingHom (α * β) = 0

def w517305 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (s : ℕ) (c : MvPolynomial τ ℤ)
  (W : Polynomial (MvPolynomial τ ℤ)) (x : K), v992012 s c → aeval y c ≠ 0 → W.Monic → w596923 s W →
    W.eval₂ (aeval y).toRingHom (aeval y c * x) = 0 → w854558 ((s + 2) ^ 2) y x

def w431754 : Prop :=
  w358923 → w774416 → w373506 → w466299 → w517305 → w567249

end w439130.V.w618655.v074912
