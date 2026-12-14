import P.M45309

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def v804745 (S : Set R) (y : R⸨X⸩) : Prop := ∀ n, y.coeff n ∈ S

def w799828 (S : Set R) (k M : ℕ) (y : R⸨X⸩) : Prop := ∀ w : ℕ, w ≤ M → y.coeff ((w : ℤ) - k) ∈ S

def small (g : ℕ) : ℕ := ((4 * g + 2) ^ 4).factorial

def w147810 (g : ℕ) (S : Finset ℕ) : Prop := S.card = g ∧ ∀ i ∈ S, 1 ≤ i ∧ i < 2 * g

def w569116.w635591 (C : w569116 R g) (Φ : R⸨X⸩ → R⸨X⸩) (S : Finset ℕ) : R :=
  (Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.w658876) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))).det

def w707149 (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := MvPolynomial.aeval ![y, z] F = 0 ∧
  ∀ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def v524605 (g : ℕ) (A : Subalgebra R R⸨X⸩) (y : ℕ → R⸨X⸩) : Prop := y (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), y j ∈ A ∧ w371391 j (y j)

def w658334 : Prop := ∀ (R : Type) [CommRing R] (μ : Rˣ) (u : R⸨X⸩), u.coeff 1 = μ → (∀ n < 1, u.coeff n = 0) →
  ∃! Φ, w575226 μ Φ ∧ Φ (single 1 1) = u

def w857110 : Prop := ∀ (R : Type) [CommRing R], w575226 (1 : Rˣ) AlgEquiv.refl ∧ ∀ μ : Rˣ,
  (∃ Φ, w575226 μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧ ∀ Φ, w575226 μ Φ → w575226 μ⁻¹ Φ.symm ∧
    (∀ ν Ψ, w575226 ν Ψ → w575226 (μ * ν) (Φ.trans Ψ)) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), ∃ Φ', w575226 (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) ∧
    ∀ I : Ideal R, v804745 I (Φ (single 1 1) - single 1 1) → ∀ y, v804745 I (Φ y - y) ∧
      v804745 (I ^ 2 : Ideal R) (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y)

def v375591 : Prop := ∀ (R : Type) [CommRing R] (a : ℕ) (y : R⸨X⸩), 0 < a → IsUnit (a : R) → w371391 a y →
  ∃! Φ, w575226 1 Φ ∧ Φ y = single (-(a : ℤ)) 1

def w589792 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : w569116 R g), C.v225906 →
  (∀ y : R⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l) ∧ (∀ j ≥ 2 * g, w371391 j (C.f j)) ∧
  (∀ C' : w569116 R g, C'.v225906 → C'.w658876 = C.w658876 → C'.ring = C.ring → C' = C) ∧
  C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) ∧
  (∀ μ : Rˣ, ∃ C' Φ, C'.v225906 ∧ C.w644832 μ C' ∧ C.v463352 C' μ Φ ∧ (∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧
    C'.v511422 = C.v511422 ∧ (C.v645707 → C'.v645707) ∧ (C.v307400 → C'.v307400)) ∧
  (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).v225906 ∧ (C.map ρ).v511422 = ρ C.v511422 ∧
    (C.v645707 → (C.map ρ).v645707) ∧ (∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring) ∧
    ∀ C' μ Φ Φ', C'.v225906 → C.v463352 C' μ Φ → w575226 (Units.map (ρ : R →* R') μ) Φ' →
      (∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) → (C.map ρ).v463352 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ') ∧
  ∀ (R₀ : Type) [CommRing R₀] (ρ : R₀ →+* R), Function.Injective ρ → (∀ j w, C.c j w ∈ ρ.range) →
    ∃ C₀ : w569116 R₀ g, C₀.v225906 ∧ C₀.map ρ = C ∧ (C.v645707 → C₀.v645707) ∧ (C.v307400 → C₀.v307400)

def w618230 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : w569116 R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ),
  C.v225906 → w575226 μ Φ → w147810 g S → (IsUnit (C.w635591 Φ S) ↔ ∃ C' : w569116 R g, C'.v225906 ∧ C'.w658876 = S ∧ C.v463352 C' μ Φ)

def w715122 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (A : Subalgebra K K⸨X⸩),
  ((∀ f ∈ A, f.order ≤ 0) → {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g →
    ∃ C : w569116 K g, C.v225906 ∧ C.v307400 ∧ C.ring = A) ∧
  ∀ C : w569116 K g, C.v225906 → C.ring = A → (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g ∧
    ∀ (a : ℕ) (y : A), w371391 a y.1 → 0 < a → Module.Finite (Algebra.adjoin K {y}) A ∧
      Module.finrank (Algebra.adjoin K {y}) A = a

def v425403 : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → w371391 a y →
  w371391 b z → (∀ F F', w707149 a b y z F → w707149 a b y z F' → F = F') ∧
  (∀ F (S : Subring R), w707149 a b y z F → w799828 S a (a * b) y → w799828 S b (a * b) z → ∀ m, F.coeff m ∈ S) ∧
  (∀ F G, w707149 a b y z F → MvPolynomial.aeval ![y, z] G = 0 → F ∣ G) ∧
  ∀ (g : ℕ) (C : w569116 R g), IsDomain R → C.v225906 → y ∈ C.ring → z ∈ C.ring → ∃ F, w707149 a b y z F

def Pair : Prop := ∀ (R : Type) [CommRing R] (S : Subring R) (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R),
  0 < a → IsUnit (a : S) → w371391 a y → w371391 b z → w707149 a b y z F → (∀ m, F.coeff m ∈ S) → v804745 S y →
    v804745 S z

def w934272 : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (a b : ℕ) (y z : E⸨X⸩)
  (F : MvPolynomial (Fin 2) E) (B : ℝ), 0 < a → 0 < b → a.Coprime b → w371391 a y → w371391 b z →
  w707149 a b y z F → 0 < B → (∀ w : ℕ, v (y.coeff ((w : ℤ) - a)) ≤ B ^ w) →
  (∀ w ≤ a * b, v (z.coeff ((w : ℤ) - b)) ≤ B ^ w) → ∀ w : ℕ,
    (1 ≤ v a → v (z.coeff ((w : ℤ) - b)) ≤ (B * 2 ^ 2 ^ (a * b + 5)) ^ w) ∧
    (IsNonarchimedean v → v (z.coeff ((w : ℤ) - b)) * v a ^ (2 * w) ≤ B ^ w)

def w363542 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (S : Subring R) (g : ℕ) (C : w569116 R g), 0 < g →
  IsUnit (small g : S) → C.v225906 →
  (∀ y, v524605 g C.ring y → (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), w799828 S j ((4 * g + 2) ^ 2) (y j)) →
    (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), v804745 S (y j)) ∧ ∀ h ∈ C.ring, (∀ n < -(2 * g : ℤ), h.coeff n = 0) →
      w799828 S (2 * g) (2 * g * (2 * g + 1)) h → v804745 S h) ∧
  (C.v645707 → (∀ p ∈ w740608 g, C.c p.1 p.2 ∈ S) → ∀ j w, C.c j w ∈ S)

def w275657 : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (g : ℕ) (C : w569116 E g), 0 < g →
  C.v225906 → C.v645707 → (∀ p ∈ w767092 g, v (C.c p.1 p.2) ≤ 1) → ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ,
    ((∀ a : ℕ, 0 < a → 1 ≤ v a) → v (C.c j w) ≤ (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ w) ∧
    (IsNonarchimedean v → v (C.c j w) * v (small g) ^ (2 * w) ≤ 1)

end w439130.w705092.w541206
