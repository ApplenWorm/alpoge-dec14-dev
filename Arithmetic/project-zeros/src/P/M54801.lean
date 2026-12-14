module
public import P.M05017

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem w005550.w956883 {T : v556251} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (w963359 : w005550 T ω P 𝔓 u f) {Γ : Type} [Group Γ]
    (a : T.w696799 Γ) (a' : w963359.T'.w696799 Γ)
    (ha : ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ w963359.T'.C κ, w963359.J κ (a'.app g S) = a.app g (w963359.J κ S))
    (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : w963359.T'.Sub κ) (hS : S ∈ w963359.T'.C κ) :
    a'.app g (w963359.iso κ' (((w963359.iso κ).symm S).map t)) = w963359.iso κ' (((w963359.iso κ).symm (a'.app g S)).map t) := by
  apply (w963359.J κ').injective
  rw [ha g _ (w963359.w859572 t S hS), w963359.w330436, w963359.w330436, ha g S hS, w796711, w796711,
    a.map g _ _ ((w963359.w926789 S).1 hS).1]

end w883580.Field
