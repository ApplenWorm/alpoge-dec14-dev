module
public import P.M36453
import P.M17840

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def w360443 (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure w653020 (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 →
    ∀ ξ η : WittVector p S,
    w360443 c n (ξ + η) ν = w360443 c n ξ ν * w360443 c n η ν

theorem w401133 (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (w360443 c n ξ ν) = w360443 c n (WittVector.map f ξ) (f ν) := by
  simp only [w360443, map_prod, map_sum, map_mul, map_pow, map_natCast, WittVector.map_coeff]

theorem w262928 : ∃ c, w653020 p c := by
  obtain ⟨b, h0, h1, w513829⟩ := w516874.w832796 p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [h0, ZMod.val_one],
    by simp [h1, ZMod.val_one], fun S _ hS n ν hν ξ η => ?_⟩
  have := w516874.w524133 h0 (w513829 n)
    ((ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod) hν ξ η
  simpa [w360443, w516874.w138127, ← ZMod.natCast_val] using this

end w357961.w560388.w846893
