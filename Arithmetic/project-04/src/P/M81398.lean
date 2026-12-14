module
public import P.M22300

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

noncomputable def w793944 {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) (x : k) : k :=
  x + ∑ t ∈ s, (c t / (x - a t) ^ 2 + d t / (x - a t))

noncomputable def w787782 {ι k : Type*} [Field k] (a : ι → k) (s : Finset ι) : k[X] :=
  ∏ t ∈ s, (X - C (a t)) ^ 2

noncomputable def w488802 {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) : k[X] :=
  X * w787782 a s + ∑ t ∈ s, (C (c t) + C (d t) * (X - C (a t))) *
    ∏ u ∈ s.erase t, (X - C (a u)) ^ 2

structure w812824 {A K : Type*} [AddCommGroup A] [Field K] (N : AddSubgroup A) (g₂ g₃ : K)
    (X Y : A → K) : Prop where
  w482450 : ∀ a ∉ N, Y a ^ 2 = 4 * X a ^ 3 - g₂ * X a - g₃
  neg : ∀ a ∉ N, X (-a) = X a ∧ Y (-a) = -Y a
  periodic : ∀ a b, a - b ∈ N → X a = X b ∧ Y a = Y b
  add : ∀ a b, a ∉ N → b ∉ N → a + b ∉ N → X a ≠ X b →
    X (a + b) = ((Y a - Y b) / (X a - X b)) ^ 2 / 4 - X a - X b ∧
      Y (a + b) = -(Y a + (Y a - Y b) / (X a - X b) * (X (a + b) - X a))
  double : ∀ a ∉ N, a + a ∉ N →
    X (a + a) = ((12 * X a ^ 2 - g₂) / (2 * Y a)) ^ 2 / 4 - 2 * X a ∧
      Y (a + a) = -(Y a + (12 * X a ^ 2 - g₂) / (2 * Y a) * (X (a + a) - X a))
  fibre : ∀ a b, a ∉ N → b ∉ N → X a = X b → a - b ∈ N ∨ a + b ∈ N
  w755921 : ∀ a ∉ N, Y a = 0 ↔ a + a ∈ N

def w059957 (M : PeriodPair) (m : ℕ) : AddSubgroup ℂ :=
  M.lattice.toAddSubgroup.comap (AddMonoidHom.mulLeft (m : ℂ))

def w476777 (M : PeriodPair) (m : ℕ) : AddSubgroup (w059957 M m) :=
  M.lattice.toAddSubgroup.comap (w059957 M m).subtype

noncomputable def w322010 (M : PeriodPair) (K : Subfield ℂ) (m : ℕ) (a : w059957 M m) : K :=
  if h : M.weierstrassP a ∈ K then ⟨_, h⟩ else 0

noncomputable def w915742 (M : PeriodPair) (K : Subfield ℂ) (m : ℕ) (a : w059957 M m) : K :=
  if h : M.derivWeierstrassP a ∈ K then ⟨_, h⟩ else 0

end w387988.v622112
