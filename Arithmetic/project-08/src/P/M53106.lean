module
public import P.M38282
public import P.M52733
public import P.M96168
public import P.M26827
public import P.M90408

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField w439130.V
open w387988.w897473 (w030724 w027929 w097822 v354052 v024771 w394520 w389901 w861408 w187995
  w781928 w544233)

def w582016 : Prop := v773007 → w882770 → w997944 → w330185 → w003775 →
  w397707 → w740362 → w754425 → w498825 →
  w387988.w897473.w861408

def w454214 : Prop := w976388 → w387988.w897473.w187995

def w799192 : Prop := w394520 → w389901 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  w030724 k K → ∀ t s : K, Transcendental k t → s ≠ 0 → v024771 k t s → v024771 k t (t * s) →
    Module.finrank k⟮t⟯ K + 1 ≤ 2 * w387988.w897473.w236986 k K

def w660543 : Prop := w394520 → w389901 → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K], w030724 k K → ∀ t s : K, Transcendental k t → s ≠ 0 → v024771 k t s → v024771 k t (t * s) →
    ∀ σ : Fin (w387988.w897473.w236986 k K) → K, LinearIndependent k σ → (∀ a, v024771 k t (σ a)) →
      adjoin k (insert t (Set.range σ)) = ⊤

def w983496 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (g : ℕ)
  (σ : Fin g → K), Transcendental k t → FiniteDimensional k⟮t⟯ K → adjoin k (insert t (Set.range σ)) = ⊤ →
    ∃ e : ℕ, e ≤ g * Module.finrank k⟮t⟯ K ^ 2 ∧ k⟮t, ∑ a : Fin g, σ a * (e : K) ^ a.val⟯ = ⊤

def w531718 : Prop := w394520 → w389901 → ∀ g m : ℕ, ∃ n : ℕ, ∀ (k K : Type) [Field k] [CharZero k]
  [Field K] [Algebra k K], w030724 k K → w387988.w897473.w236986 k K = g → ∀ t y : K, Transcendental k t →
    Module.finrank k⟮t⟯ K = m → v024771 k t y → k⟮t, y⟯ = ⊤ →
      ∃ G : k[X][X], w387988.w897473.w887255 G t y ∧ w027929 G n ∧ G.IsPrimitive

def w656891 : Prop := w799192 → w660543 → w983496 → w531718 →
  w387988.w897473.w781928

def w679611 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (w : Ω[K⁄k]),
  w ∈ w097822 k K ↔ w523726 k K w

def w223825 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  2 ≤ w387988.w897473.w236986 k K → ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ v024771 k t s ∧ v024771 k t (t * s)

def w609433 : Prop := w674256 → w330185 → w498825 → w679611 → w223825

def w160457 : Prop := w223825 → w394520 → w389901 → (∃ n, w544233 n) → w845435

def w139464 : Prop := w921352 → w954160 → w942564 → w387988.w897473.w922596


end w439130.w843312
