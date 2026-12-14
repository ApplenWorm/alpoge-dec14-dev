import P.M07527

noncomputable section

namespace w439130.w902588.v581810

open Module
open scoped Classical

set_option linter.unusedVariables false

def w980313 : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V],
  (∀ E E' : A →ₗ[k] V, w989995 E → w989995 E' → w989995 (E + E') ∧ w989995 (E - E')) ∧
  (∀ (W : Type) [AddCommGroup W] [Module k W] (E : A →ₗ[k] V) (E' : V →ₗ[k] W),
    w989995 E ∨ w989995 E' → w989995 (E' ∘ₗ E)) ∧
  (∀ (E E' : End k A) (a : k), w989995 E → w989995 E' →
    w555425 (E + E') = w555425 E + w555425 E' ∧ w555425 (E - E') = w555425 E - w555425 E' ∧ w555425 (a • E) = a * w555425 E) ∧
  (∀ (u : A →ₗ[k] V) (v : V →ₗ[k] A), w989995 u → w555425 (u ∘ₗ v) = w555425 (v ∘ₗ u)) ∧
  (∀ (r : ℕ) (q : Fin r → A) (m : Matrix (Fin r) (Fin r) k) (E : End k A), LinearIndependent k q →
    (∀ f, E f ∈ Submodule.span k (Set.range q)) → (∀ i, E (q i) = ∑ j, m i j • q j) → w989995 E ∧ w555425 E = m.trace) ∧
  ∀ (I : Type) (s : Finset I) (E : End k (I →₀ k)), (∀ v, (E v).support ⊆ s) →
    w989995 E ∧ w555425 E = ∑ x ∈ s, E (Finsupp.single x 1) x

def w235400 : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
  (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T T' : End k A) (U U' : End k V), w491305 p s →
    w989995 (p ∘ₗ T - U ∘ₗ p) → w989995 (p ∘ₗ T' - U' ∘ₗ p) →
    w678457 p s (T * T' - T' * T) (U * U' - U' * U) = 0 ∧ w989995 (p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p) ∧
    w678457 p s (T + T') (U + U') = w678457 p s T U + w678457 p s T' U' ∧
    ∀ w070701, w989995 (U - w070701) → w678457 p s T w070701 = w678457 p s T U + w555425 (U - w070701)

def w143733 : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : w911996 k A B),
  (∀ β f, ∃ i, Y.G β i f) ∧ (∀ T T', Y.w683382 (T + T') = Y.w683382 T + Y.w683382 T') ∧
  ∀ (T : End k A) D N, Y.w533285 T D N →
    (∀ D' N', D ⊆ D' → N ≤ N' → Y.w533285 T D' N') ∧
    (∀ T', Y.w533285 T' D N → Y.w533285 (T * T' - T' * T) D (2 * N)) ∧
    (∀ β j lo hi f, Y.G β lo f → j + N < hi → Y.c β j (T f) = ∑ l ∈ Finset.Ico lo hi, Y.m T β j l * Y.c β l f) ∧
    ∀ f β (i : ℕ), (∀ f', Y.G β 0 f' → Y.c β (w571971 i) (T f') = 0) → Y.w455305 (T f) (β, i) = Y.w683382 T (Y.w455305 f) (β, i)

def v947285 : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : w911996 k A B) s
  (T T' : End k A) D N, w491305 Y.w455305 s → Y.w533285 T D N → Y.w533285 T' D N →
    Y.v918804 s (T + T') = Y.v918804 s T + Y.v918804 s T' ∧
    Y.v918804 s (T * T' - T' * T) = ∑ β ∈ D, ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (Y.m T' β (w571971 j) l * Y.m T β l (w571971 j) - Y.m T β (w571971 j) l * Y.m T' β l (w571971 j))

def v608917 : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : w911996 k A B) s (n : ℤ)
  (T T' : End k A) α α', w491305 Y.w455305 s → Y.v719381 n T α → Y.v719381 n T' α' →
    6 * Y.v918804 s (T * T' - T' * T) = (w108676 n : k) * w692588 α α'

def v900361 : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : w911996 k A B) (n : ℤ) w982008 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A), Y.w198344 n w982008 Γ π D e q → ∃ s : (B × ℕ →₀ k) →ₗ[k] A,
    (∀ f, f - s (Y.w455305 f) ∈ Submodule.span k (Set.range q)) ∧
    (∀ v, ∀ y ∈ (v - Y.w455305 (s v)).support, y.1 ∈ w982008 ∧ (y.2 : ℤ) < n) ∧
    (∀ x ∈ D, ∀ j, s (Finsupp.single (π x, j) 1) = e x j) ∧
    ∀ β ∈ w982008, ∀ j : ℕ, (j : ℤ) + 1 < n → s (Finsupp.single (β, j) 1) = 0

def v535731 : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : w911996 k A B) (n : ℤ) w982008 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T : End k A) (α : B → ℤ → k) (N : ℕ) (τ : k),
  Y.w198344 n w982008 Γ π D e q → Y.v719381 n T α →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ w982008 then 1 else 0) → α β i = 0) →
  w725249 (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    ∃ s, w491305 Y.w455305 s ∧ 2 * Y.v918804 s T = 2 * τ - ((n * (n - 1) : ℤ) : k) * ∑ β ∈ w982008, α β 1

def w768047 : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : w911996 k A B) (n : ℤ) w982008 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T T₀ T₁ T₂ : End k A) (α α₀ α₁ α₂ : B → ℤ → k) (N : ℕ) (τ : k),
  Y.w198344 n w982008 Γ π D e q → Y.v719381 n T α → Y.v719381 n T₀ α₀ → Y.v719381 n T₁ α₁ → Y.v719381 n T₂ α₂ →
  T + T = (T₀ * T₂ - T₂ * T₀) + (T * T₁ - T₁ * T) →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ w982008 then 1 else 0) → α β i = 0) →
  w725249 (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    12 * τ = (w108676 n : k) * (w692588 α₀ α₂ + w692588 α α₁) + ((6 * n * (n - 1) : ℤ) : k) * ∑ β ∈ w982008, α β 1

def w725713 : Prop := ∀ (k : Type) [Field k] (d : Derivation ℤ k k) (r : ℕ) (g : Matrix (Fin r) (Fin r) k),
  g.det ≠ 0 → (g.map d * g⁻¹).trace = d g.det / g.det

def w857030 : Prop := w980313
def w234306 : Prop := w980313 → w235400
def w118616 : Prop := w143733
def w666398 : Prop := w980313 → w235400 → w143733 → v947285
def w623705 : Prop := w143733 → v947285 → v608917
def w835749 : Prop := v900361
def w196453 : Prop := w980313 → w143733 → v900361 → v535731
def w147819 : Prop := w143733 → v947285 → v608917 → v535731 → w768047
def w697641 : Prop := w725713

end w439130.w902588.v581810
