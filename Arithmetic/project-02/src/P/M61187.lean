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
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 → ∀ ξ η : WittVector p S,
    w360443 c n (ξ + η) ν = w360443 c n ξ ν * w360443 c n η ν

theorem w401133 (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (w360443 c n ξ ν) = w360443 c n (WittVector.map f ξ) (f ν) := by
  simp [w360443, WittVector.map_coeff]

theorem w262928 : ∃ c, w653020 p c := by
  obtain ⟨b, w055743, hb1, hb⟩ := w516874.w832796 p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [w055743, ZMod.val_one], by simp [hb1, ZMod.val_one], ?_⟩
  intro S _ hS n ν hν ξ η
  let f : ℤ_[p] →+* S := (ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod
  have hf (i : ℕ) : ((PadicInt.toZMod (b i)).val : S) = f (b i) := ZMod.natCast_val _
  simpa only [w360443, w516874.w138127, hf] using w516874.w524133 w055743 (hb n) f hν ξ η

end w357961.w560388.w846893
