module
public import P.M09459

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492
open Fintype (card)

def w564646 {γ ι : Type} (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ) : Prop :=
  ∃ (α κ : Type) (_ : Fintype α) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι ⊕ α) ℤ), card α ≤ b ∧
    (∀ i, v992012 b (Y i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S),
      P S c u ↔ ∃ w : α → S, ∀ i, aeval (Sum.elim c (Sum.elim u w)) (Y i) = 0

abbrev w620880 (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type :=
  (Fin (card σ) × γ) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r) × Fin n × ((Fin s → σ ⊕ Fin r) → Fin (n + 1)))
    ⊕ Fin s ⊕ Unit

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ} (u : w620880 γ σ s r n → S)

def w377315 : Fin (card σ) → γ → S := fun b k => u (.inl (b, k))

def w326534 : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S :=
  fun b I l k => ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m))))

def w452128 : Fin s → S := fun j => u (.inr (.inr (.inl j)))

def w406770 : S := u (.inr (.inr (.inr ())))
end Decode

section Clause
variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] [Algebra S S'] {s r r' : ℕ}
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)

def w913615 (c : γ → S) (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t : Fin s → S')
    (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  ∀ b, 𝒮.w679957 ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.v015178 c' t ϑ I ≠ 0 →
    let v := 𝒮.w481404 c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
    (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.v015178 c' t ϑ I' / 𝒮.v015178 c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end Clause

def v437085 {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S) (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) : Prop :=
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), 𝒮.v703907 (algebraMap S S' ∘ c) t ϑ →
    w913615 𝒮 ρ c n z q t ϑ

end w439130.v262029.w988133.v645707.w049159
