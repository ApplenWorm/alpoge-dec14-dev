module
public import P.M43313

@[expose] public section

noncomputable section

namespace w439130.w408040.w064542

open MvPolynomial

def w193435 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : v329938 ρ) (n : ℕ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b : Fin (r + 1)) (a : Fin s.N),
    (w043340 s z y b a).IsHomogeneous s.m

def w682428 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : v329938 ρ), s.w504273 g → ∀ (L : Type) [Field L] [Algebra F L] (n : ℕ) (z : Fin (r + 1) → L)
    (y : Fin n → Fin (r + 1) → L) (b : Fin (r + 1)) (t : Fin n → L), (∀ j, v732650 ρ z (y j)) → aeval z g ≠ 0 →
    z b ≠ 0 → w078202 z y ≠ 0 → (∀ a, aeval (Sum.elim z (∑ j, t j • y j)) (s.σ a b) = 0) → t = 0

def w613989 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : v329938 ρ), s.w504273 g → ∀ (n : ℕ) (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
    w979090 r j * rename Sum.inl g * w819356 n b * w078202 (w819356 n) w459249 I ∈
      (w733341 s n b).radical

def w929294 : Prop := w682428 → w613989

def w301606 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : v329938 ρ) (n : ℕ), 0 < n →
    (∀ (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
      w979090 r j * rename Sum.inl g * w819356 n b * w078202 (w819356 n) w459249 I ∈
        (w733341 s n b).radical) →
    ∃ N₀ : ℕ, ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, v732650 ρ z (y j)) →
      eval z g ≠ 0 → z b ≠ 0 → w078202 z y ≠ 0 → ∀ q : MvPolynomial (Fin n) F, q.IsHomogeneous N₀ →
        q ∈ Ideal.span (Set.range (w043340 s z y b))

def w823247 : Prop := w270381 → w301606

def w492136 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : v329938 ρ) (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (G : Matrix (Fin n) (Fin n) F)
    (c : Fin n → F) (b : Fin (r + 1)), (∀ j, v732650 ρ z (y j)) →
    (∀ a, w043340 s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (w043340 s z y b a)) ∧
      ∀ p, w352313 z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (w352313 z y p)

end w439130.w408040.w064542
