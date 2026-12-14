import Mathlib

noncomputable section

namespace w439130.w902588.v581810

open Module
open scoped Classical

variable {k A V B ι : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V] {r : ℕ}

def w989995 (E : A →ₗ[k] V) : Prop := Module.Finite k (LinearMap.range E)

def w555425 (E : End k A) : k :=
  LinearMap.trace k (LinearMap.range E) (E.restrict fun x _ => LinearMap.mem_range_self E x)

def w491305 (p : A →ₗ[k] V) (s : V →ₗ[k] A) : Prop := w989995 (.id - s ∘ₗ p) ∧ w989995 (.id - p ∘ₗ s)

def w678457 (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T : End k A) (U : End k V) : k :=
  w555425 ((.id - s ∘ₗ p) ∘ₗ T) + w555425 (p ∘ₗ T ∘ₗ s - U)

def w571971 (j : ℕ) : ℤ := -((j : ℤ) + 1)

def w108676 (n : ℤ) : ℤ := 6 * n ^ 2 - 6 * n + 1

variable (k A B) in
structure w911996 where
  c : B → ℤ → A →ₗ[k] k
  t : B → ℤ → A
  fin : ∀ f, (Function.support fun x : B × ℕ => c x.1 (w571971 x.2) f).Finite
  dual : ∀ β i j, c β i (t β j) = if i = j then 1 else 0

namespace w911996
variable (Y : w911996 k A B)

def w455305 : A →ₗ[k] B × ℕ →₀ k where
  toFun f := .ofSupportFinite _ (Y.fin f)
  map_add' f g := by ext x; simp [Finsupp.ofSupportFinite_coe]
  map_smul' a f := by ext x; simp [Finsupp.ofSupportFinite_coe]

theorem w612512 (f : A) (x : B × ℕ) : Y.w455305 f x = Y.c x.1 (w571971 x.2) f := rfl

def G (β : B) (i : ℤ) (f : A) : Prop := ∀ l < i, Y.c β l f = 0

def m (T : End k A) (β : B) (j l : ℤ) : k := Y.c β j (T (Y.t β l))

def w683382 (T : End k A) : End k (B × ℕ →₀ k) :=
  Finsupp.linearCombination k fun x => (Y.w455305 (T (Y.t x.1 (w571971 x.2)))).filter fun y => y.1 = x.1

def v918804 (s : (B × ℕ →₀ k) →ₗ[k] A) (T : End k A) : k := w678457 Y.w455305 s T (Y.w683382 T)

def w533285 (T : End k A) (D : Finset B) (N : ℕ) : Prop :=
  (∀ β i f, Y.G β i f → Y.G β (i - N) (T f)) ∧ ∀ β ∉ D, ∀ f, Y.G β 0 f → Y.G β 0 (T f)

structure v719381 (n : ℤ) (T : End k A) (α : B → ℤ → k) : Prop where
  w173384 : ∃ D N, Y.w533285 T D N
  entry : ∀ β j l, Y.m T β j l = α β (j - l + 1) * ((l + n * (j - l + 1) : ℤ) : k)
  fin : (Function.support fun x : B × ℕ => α x.1 (w571971 x.2)).Finite

structure w198344 (n : ℤ) (w982008 : Finset B) (Γ : Submodule k A) (π : ι → B) (D : Finset ι) (e : ι → ℕ → A)
    (q : Fin r → A) : Prop where
  pos : 1 ≤ n
  inj : Set.InjOn π D
  off : ∀ x ∈ D, π x ∉ w982008
  low : ∀ f, (∀ β ∈ w982008, Y.G β (1 - n) f) → f ∈ Γ
  up : ∀ f ∈ Γ, ∀ β ∈ w982008, Y.G β (-n) f
  free : LinearIndependent k q
  span : ∀ f, f ∈ Submodule.span k (Set.range q) ↔ f ∈ Γ ∧ ∀ β ∉ w982008, Y.G β 0 f
  pole : ∀ x ∈ D, ∀ j, e x j ∈ Γ ∧ ∀ β ∉ w982008, ∀ i, Y.c β (w571971 i) (e x j) = if β = π x ∧ i = j then 1 else 0
  approx : ∀ v : B × ℕ →₀ k, ∃ f, ∀ y : B × ℕ, y.1 ∉ D.image π → Y.w455305 f y = v y

end w911996

def w692588 (α α' : B → ℤ → k) : k := ∑ᶠ x : B × ℕ,
  ((x.2 : k) ^ 3 - x.2) * (α x.1 (1 - x.2) * α' x.1 (1 + x.2) - α' x.1 (1 - x.2) * α x.1 (1 + x.2))

def w725249 (c : ι → ℤ → A → k) (T : A → A) (n : ℤ) (a : ι → k) (D : Finset ι) (N : ℕ) (e : ι → ℕ → A)
    (q : Fin r → A) (τ : k) : Prop := ∃ m : Matrix (Fin r) (Fin r) k,
  (∀ i, T (q i) = ∑ j, m i j • q j + ∑ x ∈ D, ∑ j ∈ Finset.range N, c x (w571971 j) (T (q i)) • e x j) ∧
    τ = m.trace + ∑ x ∈ D, ∑ j ∈ Finset.range N, (c x (w571971 j) (T (e x j)) - a x * ((w571971 j + n : ℤ) : k))

def w041631 (k : Type) {A : Type} [Field k] [AddCommGroup A] [Module k A] {r : ℕ} (q : Fin r → A)
    (W : Submodule k A) : Prop := LinearIndependent k q ∧ Submodule.span k (Set.range q) = W

end w439130.w902588.v581810
