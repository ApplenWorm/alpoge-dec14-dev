import P.M62457
import P.M75772
import P.M61882

namespace w595962

open w242173.K w123946 Matrix w807688 NumberField Height Module CategoryTheory

def w502703 {g : ℕ} {ι : Type} (F : ι → V (Fin g) → ℂ) (a : V (Fin g)) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ι → L),
    v760179 i y (F · (j • a)) → logHeight y ≤ finrank ℚ L * ((η + ε) * j ^ 2)

noncomputable def w871485 {g : ℕ} (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : w529675 (Fin g) N) (a : V (Fin g)) : ℂ :=
  v779970 N Ω ((N : ℝ) • a) b

namespace w544855

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : w544855 g k Γ)

noncomputable def v610481 : AddSubgroup (V (Fin g)) := X.lattice.map w313896.toAddMonoidHom

def w581457 (σ : Γ) (a a' : V (Fin g)) : Prop := ∀ r ≠ 0, Even r → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
  w463289 X.Ω X.lattice (r ^ 2) F → w463289 X.Ω X.lattice (r ^ 2) F' →
    w276763 σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' a'

def w847327 (a : V (Fin g)) : Prop := ∀ σ, X.w581457 σ a a

def w746031 (σ : Γ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ ∀ l, w276763 σ.1 (X.action σ) (F l) (d • F l)

structure w731894 (r : ℕ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop where
  ne_zero : r ≠ 0
  even : Even r
  form : ∀ l, w463289 X.Ω X.lattice (r ^ 2) (F l)
  w990904 : ∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ σ ∈ H, X.w746031 σ F

def w914227 (a : V (Fin g)) (η : ℝ) : Prop := 0 ≤ η ∧ ∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ),
  X.w731894 r F → w502703 F a (r ^ 2 * η)

structure Hom (Y : w544855 g' k' Γ) (X : w544855 g k Γ) where
  w129731 : w811617 (Fin g') →ₗ[ℚ] w811617 (Fin g)
  real : V (Fin g') →ₗ[ℝ] V (Fin g)
  w871221 : ∀ a, real (v382633 a) = v382633 (w129731 a)
  linear : ∃ N : Matrix (Fin g) (Fin g') ℂ, ∀ a, w443008 X.Ω (real a) = N *ᵥ w443008 Y.Ω a
  lattice : ∀ a ∈ Y.lattice, w129731 a ∈ X.lattice
  action : ∀ σ (a a' : w811617 (Fin g')), Y.action σ a = a' → X.action σ (w129731 a) = w129731 a'

variable {X} in
structure Hom.v917309 {Y : w544855 g' k' Γ} (φ : Hom Y X) : Prop where
  isometry : ∀ a b, sym (φ.real a) (φ.real b) = sym a b
  reflects : ∀ a, φ.w129731 a ∈ X.lattice → a ∈ Y.lattice

def w141148 (r : ℕ) (a : V (Fin g)) : Prop :=
  ∀ F, w463289 X.Ω X.lattice (r ^ 2) F → (∀ j : ℕ, F (j • a) = 0) → F = 0

def w644599 (σ : Γ) (p : ℕ) : Prop := ∀ (n : ℕ) y, ¬ p ∣ n → n • y = 0 → X.action σ y = y

def w751840 (S : Finset ℕ) : Prop := ∀ (e : w340002 →+* ℂ) (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p) (σ : Γ)
  (γ : RingAut w340002), p ∉ S → (∀ z, σ.1 (e z) = e (γ z)) → w963085 ι 1 γ → X.w644599 σ p

structure w623600 (D : ℕ) (H : ℝ) : Prop where
  w071700 : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    v760179 i y (w071700 8 X.Ω) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H
  w473136 : ∃ S, X.w751840 S ∧ 1 + ∑ p ∈ S, Real.log p ≤ H

def v728938 (a : V (Fin g)) (B : ℕ) (η : ℝ) : Prop := ∃ ν, 0 < ν ∧ ν ≤ B ∧ (ν • a ∈ X.v610481 ∨ ∃ g' ≤ g, ∃ k' ≤ B,
  ∃ (Y : w544855 g' k' Γ) (φ : Hom Y X) (b : _), φ.v917309 ∧ ν • a - φ.real b ∈ X.v610481 ∧ Y.w623600 B (B * η))

end w544855

structure w890608 {K : w870640} {A : w589644 K} {σ : K →+* ℂ} {m g : ℕ} (c : w874488 A.X (Fin m))
    (u : (Fin g → ℂ) →+ w300491 A σ) (k : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  cover : V (Fin g) →+ w300491 A σ
  form : Fin m → V (Fin g) → ℂ
  w499241 : w421579 Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  w673644 : ∀ a, cover a = u (linear *ᵥ w443008 Ω a)
  kernel : ∀ a, cover a = 0 → ∃ l, a = w502884 l
  exponent : ∀ l, cover (k • w502884 l) = 0
  w817967 : ∀ a, c.w375031 (cover a).v207258 (form · a)
  w357069 : ∀ i, w750543 Ω 1 (form i)
  periodic : ∀ l, cover l = 0 → ∃ χ : ℂ, ∀ i, v159054 1 l (form i) = χ • form i

namespace w890608

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {m g k : ℕ} {c : w874488 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ w300491 A (e.comp (algebraMap K w340002))} (Z : w890608 c u k)

def v586606 (i : Fin 4 → Fin m) (a : V (Fin g)) : ℂ :=
  Z.form (i 0) a * Z.form (i 1) (-a) * (Z.form (i 2) a * Z.form (i 3) (-a))

def w492574 (σ : RingAut ℂ) (a a' : V (Fin g)) : Prop := (Z.cover a').v207258 = w756521 (σ : ℂ →+* ℂ) ≫ (Z.cover a).v207258

structure w408901 (X : w544855 g k (v050344 (e '' K))) : Prop where
  period : X.Ω = Z.Ω
  periods : ∀ a, a ∈ X.v610481 ↔ Z.cover a = 0
  action : ∀ σ (a a' : w811617 (Fin g)), X.action σ a = a' ↔ Z.w492574 σ.1 (v382633 a) (v382633 a')

def w992691 (P : w300491 A (RingHom.id K)) (a : V (Fin g)) : Prop :=
  (Z.cover a).v207258 = w756521 (e.comp (algebraMap K w340002)) ≫ P.v207258

end w890608

section Bounds

open Finset

def w874027 (g k d : ℕ) : ℕ := (d * w933826 g k (2 * w493923 g)).factorial

variable (e C : ℕ → ℕ → ℕ)

def w632187 (g N d : ℕ) : ℕ := ((List.range (d + 1)).map fun t => w820816 (e t) g N (w971962 g N d)).sum +
  (1 + w166684 (3 ^ (1 + w336552 e C g N d * 2 + 4 ^ g * d + d)))

def w899227 (d t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  (w632187 e C g (2 * w493923 g) (w874027 g k d) + 2) * (2 * w493923 g) ^ 2).factorial

def w189785 (d t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * w493923 g
  let D := w874027 g k d
  (w436066 D + 2 * 64 ^ g + 2) * (((16 * (N * k) ^ 2) ^ g) ^ 2 + (4 ^ g * D + 2) * w145952 e C g N D) *
    (D * N ^ 2) + D

def w505802 (d G : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let δ := (w486558 (G + x.1 + w899227 e C d (G + x.1))).factorial
  (x.1 * x.1 * δ, x.2.1 * δ, x.2.2 + x.1 + x.2.1 + x.2.1 ^ 2 * w189785 e C d (G + x.1))

def w527032 (G d : ℕ) : ℕ := ((w505802 e C d G)^[G + 1] (1, 1, 1)).2.2

def w011735 (g d : ℕ) : ℕ := 128 * (d + 1) * w527032 e C (8 * g) d

end Bounds

end w595962
