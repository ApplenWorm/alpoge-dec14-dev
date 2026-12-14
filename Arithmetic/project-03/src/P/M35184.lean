import P.M19314
import P.M63081
import P.M39144

namespace w892023.J

open Matrix w217432 w239205 w239205.T w123946 w242173.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : w870640}
  {e : w340002 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

structure w217210 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g → ℂ))
    (K : AddSubgroup (V (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × V (Fin g))) : Prop where
  sg : w421579 Ω
  w502884 : v885827 Λ
  le : K ≤ w433119 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ w433119 g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  w499379 : ∀ x, ∃ q : (Fin g → ℂ) → w529675 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (v821038 4 Ω a b)) = c • q z

def w361910 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A) (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → w529675 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → w443008 Ω a' = z → ∃ c : ℂ, (fun b => σ (v821038 4 Ω a b)) = c • q z

structure w950745 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A)
    (φ : w217432.v050344 (e '' M) →* Module.End ℤ A) : Prop where
  sg : w421579 Ω
  ker : j.ker ≤ w433119 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ w433119 g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset w340002, ∀ σ : w217432.v050344 (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  w499379 : ∀ σ, w361910 Ω j σ.1 (φ σ)

structure w859874 {n : Type} [Fintype n] [DecidableEq n] (E : ℚ → w340002) (θ : w811617 n → w340002)
    (Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, w140551 E θ g.1 N U ∧ ∀ a : w811617 n, N • a ∈ w829584 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset w340002, ∀ g : v419327 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end w892023.J
