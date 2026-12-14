module
public import P.M34247

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492
open Fintype (card)

def w249130 : Prop :=
  (∀ (γ ι : Type) (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b b' : ℕ), b ≤ b' →
    w564646 P b → w564646 P b') ∧
  (∀ (γ ι : Type) (P Q : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S), P S c u ↔ Q S c u) → w564646 P b → w564646 Q b) ∧
  ∀ (γ ι J : Type) [Fintype J] (P : J → ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ j, w564646 (P j) b) → w564646 (fun S _ _ c u => ∀ j, P j S c u) ((card J + 1) * b)

def w640362 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (W f : Polynomial R), W.Monic →
  ((∀ (K : Type) [Field K] [Algebra R K] (ϑ : K), Polynomial.aeval ϑ W = 0 → Polynomial.aeval ϑ f = 0) ↔
    f ^ W.natDegree %ₘ W = 0)

def w632013 : Prop := ∀ (γ ι : Type) (s b : ℕ) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)), W.Monic → w596923 b W → w596923 b D →
  w596923 b P → ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), (∀ i, v992012 ((b + 2) ^ 4) (Y i)) ∧
    ∀ (S : Type) [Field S] (c : γ → S) (u : ι → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        w930919 (algebraMap S S' ∘ c) t ϑ W = 0 → w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 →
          w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0)

def w312484 : Prop := w640362 → w632013

def w046962 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), w976274 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.v074912 ρ g → ∀ (b : Fin (card σ)) (i : Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ w620880 γ σ s r n) ⊕ Fin s) ℤ), w596923 (G g) D ∧
      w596923 (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : w620880 γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let w144888 := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.v703907 c' t ϑ → ∑ l, aeval (𝒮.v724479 c' t ϑ) (pderiv l (ρ i)) *
            (𝒮.v724479 c' t ϑ l * 𝒮.w481404 c' t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) 0) l) = 0) ↔
          (w930919 c' t ϑ 𝒮.W = 0 → w930919 w144888 t ϑ D ≠ 0 → w930919 w144888 t ϑ P = 0))

def w006556 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), w976274 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.v074912 ρ g →
  ∀ (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ w620880 γ σ s r n) ⊕ Fin s) ℤ), w596923 (G g) D ∧
      w596923 (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : w620880 γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let w144888 := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.v703907 c' t ϑ → ∀ y, 𝒮.v015178 c' t ϑ I ≠ 0 →
            let v := 𝒮.w481404 c' t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) y)
            (∀ j, v (I j) = 0) → v l ^ n +
              ∑ k, aeval (fun I' => 𝒮.v015178 c' t ϑ I' / 𝒮.v015178 c' t ϑ I) (w326534 u b I l k) * v l ^ (k : ℕ) = 0) ↔
          (w930919 c' t ϑ 𝒮.W = 0 → w930919 w144888 t ϑ D ≠ 0 → w930919 w144888 t ϑ P = 0))

def w837221 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), w976274 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.v074912 ρ g →
    w564646 (fun S _ _ c (u : w620880 γ σ s r n → S) => v437085 𝒮 ρ c n (w377315 u) (w326534 u)) (G^[3] g)

def w877420 : Prop := w249130 → w632013 → w046962 → w006556 → w837221

def w610049 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), w976274 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.v074912 ρ g →
    w564646 (fun S _ _ c (u : w620880 γ σ s r n → S) =>
      𝒮.v703907 c (w452128 u) (w406770 u) ∧ 𝒮.v862333 c (w452128 u) (w406770 u) (w377315 u)) (G g)

def w574387 : Prop := ∀ (γ σ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S] (s r n : ℕ),
  (∀ (u : w620880 γ σ s r n → S) b I l k, (w326534 u b I l k).totalDegree ≤ n ∧
    ∀ α, (w326534 u b I l k).coeff α ∈ insert 0 (Set.range u)) ∧
  ∀ (z : Fin (card σ) → γ → S) (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n →
    MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (w741417 : S), (∀ b I l k, (q b I l k).totalDegree ≤ n) →
    ∃ u : w620880 γ σ s r n → S, w377315 u = z ∧ w326534 u = q ∧ w452128 u = t₀ ∧ w406770 u = w741417

def w414439 : Prop := w249130 → w574387 → w610049 → w837221 →
  ∀ a G G', v155653 a G G' → w610724 a G'

def w566605 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), w976274 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r g : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ),
  card σ + r ≤ a → 𝒮.v074912 ρ g → ∃ (J : Type) (_ : Fintype J) (D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)),
    (∀ j, w596923 (G g) (D j) ∧ w596923 (G g) (P j)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.v703907 c t ϑ → (∀ i, aeval (𝒮.v724479 c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.v724479 c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, w930919 c t ϑ 𝒮.W = 0 → w930919 (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          w930919 (Sum.elim c Empty.elim) t ϑ (P j) = 0)

def w387253 : Prop := w632013 → w566605 → ∀ a G G', v155653 a G G' → w170519 a G'

end w439130.v262029.w988133.v645707.w049159
