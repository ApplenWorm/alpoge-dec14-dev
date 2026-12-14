module
public import P.M21319
public import P.M31637
public import P.M09676
public import P.M10212
public import P.M41877
public import P.M40818
public import P.M16769
public import P.M09765
public import P.M11791

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem w090957 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε) :
    ∃ u, w581611 T ω ε u :=
  w494330 T ω hT hε

theorem w918381 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) :
    T.v229830 (u κ) ∧ w937777 T ω (u κ) :=
  w463971 T ω hT hε hu

theorem w458782 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) (t : Matrix κ' κ O) :
    w796711 T ω t (u κ) ≤ u κ' :=
  w536938 T ω hT hε hu t

theorem w357603 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) {Γ : Type} [Group Γ]
    (a : T.w696799 Γ) (g : Γ) : a.app g (u κ) = u κ :=
  w691215 T ω hT hε hu a g

theorem w221970 {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u)
    (hu' : w581611 T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ :=
  w980508 T ω hT hε hu hu'

theorem w433587 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O}
    (hε : w265047 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (w107972 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (w316566 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal O), w946848.IsPrime → ((P : ℕ) : O) ∈ w946848 → w946848 ≠ 𝔓 → ε N ∈ w946848 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : w937777 T ω S) (φ : ℝ) (hle : S ≤ T.w857491 (-φ) (u κ)) (a : O) (ha : a ≠ 0) :
    w711097 T ω a S = T.w857491 (val a : ℝ) S := by
  have hP0 : ((P : ℕ) : ℤ) ^ val a ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.prop.pos.ne')
  have w773064 : w711097 T ω (((P : ℕ) : O) ^ val a) S = T.w857491 (val a : ℝ) S := by
    have h := w675284 T ω hT S hS (((P : ℕ) : ℤ) ^ val a) hP0
    have : Fact (P : ℕ).Prime := ⟨P.prop⟩
    push_cast at h
    rw [h]
    congr 1
    simp [padicValInt]
  apply le_antisymm
  · rw [← w773064]
    exact w295307 T ω hT hu S hS hst φ hle a _
      (fun N => (w397698 hε 𝔓 val w107972 hP w316566 hε0 a ha N).1)
  · rw [← w773064]
    exact w295307 T ω hT hu S hS hst φ hle _ a
      (fun N => (w397698 hε 𝔓 val w107972 hP w316566 hε0 a ha N).2)

theorem w508343 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O}
    (hε : w265047 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (w316566 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal O), w946848.IsPrime → ((P : ℕ) : O) ∈ w946848 → w946848 ≠ 𝔓 → ε N ∈ w946848 ^ N)
    {u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu' : w581611 T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hst : w937777 T ω S) (φ : ℝ) (hle : S ≤ T.w857491 (-φ) (u' κ))
    (a : O) (ha : ∀ w946848 : Ideal O, w946848.IsPrime → ((P : ℕ) : O) ∈ w946848 → w946848 ≠ 𝔓 → a ∉ w946848) :
    w711097 T ω a S = S := by
  refine le_antisymm (hst a) ?_
  have h1 := w295307 T ω hT hu' S hS hst φ hle 1 a
    (fun N => w923118 hε 𝔓 w316566 hε0 a ha N)
  rwa [w322787] at h1

end w883580.Field
