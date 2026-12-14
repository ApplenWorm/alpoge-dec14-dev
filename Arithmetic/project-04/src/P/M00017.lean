import Mathlib

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206

structure w569116 (R : Type) [CommRing R] (g : ℕ) where
  w658876 : Finset ℕ
  f : ℕ → R⸨X⸩

namespace w569116
variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : w569116 R g)

def c (j : ℕ) (w : ℤ) : R := (C.f j).coeff (w - j)

def ring : Subalgebra R R⸨X⸩ := Algebra.adjoin R (Set.range C.f)

structure v225906 : Prop where
  card : C.w658876.card = g
  range : ∀ i ∈ C.w658876, 1 ≤ i ∧ i < 2 * g
  one : C.f 0 = 1
  zero : ∀ j ∈ C.w658876, C.f j = 0
  w730648 : ∀ j ∉ C.w658876, ∀ i ∉ C.w658876, (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0
  mul : ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f)

def map (ρ : R →+* R') : w569116 R' g := ⟨C.w658876, fun j => (C.f j).map ρ⟩

def w644832 (μ : Rˣ) (C' : w569116 R g) : Prop := C'.w658876 = C.w658876 ∧ ∀ j w, C'.c j w = (μ ^ w : Rˣ) * C.c j w

def v307400 : Prop := ∀ j, ∀ w < 0, C.c j w = 0

def top : ℕ := C.w658876.sup id

def v645707 : Prop := C.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ h < 2 * g, h ∉ C.w658876 → (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ)) = 0

def v137121 (i : ℕ) (y : R⸨X⸩) : R := y.coeff (-(i : ℤ)) - ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))

def v511422 : R := (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.w658876} => C.v137121 C.top (HahnSeries.single
  (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1)))).det

end w569116

variable {R : Type} [CommRing R] {g : ℕ}

def w371391 (k : ℕ) (y : R⸨X⸩) : Prop := y.coeff (-(k : ℤ)) = 1 ∧ ∀ n < -(k : ℤ), y.coeff n = 0

def w575226 (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop := ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
  (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n

def w569116.v463352 (C C' : w569116 R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  w575226 μ Φ ∧ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring

def w569116.w839332 (C : w569116 R g) : Prop := ∃ T : R⸨X⸩, w371391 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ C.ring

def w740608 (g : ℕ) : Finset (ℕ × ℤ) := Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(2 * g : ℤ)) ((4 * g + 2) ^ 2)

def w767092 (g : ℕ) : Finset (ℕ × ℤ) := Finset.Icc (2 * g) (4 * g + 1) ×ˢ Finset.Icc (1 : ℤ) ((4 * g + 2) ^ 2)

end w439130.w705092.w541206
