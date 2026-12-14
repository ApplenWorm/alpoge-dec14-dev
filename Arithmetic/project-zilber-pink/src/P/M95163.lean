module
public import Mathlib

@[expose] public section

namespace w439130.w611278.v276569

def w028760 {A : Type*} [CommRing A] (J : Ideal A) (x : A) : Prop :=
  ∃ p : Polynomial A, p.Monic ∧ (∀ i, p.coeff i ∈ J ^ (p.natDegree - i)) ∧ p.eval x = 0

def w012751 : Prop :=
  ∀ (A : Type) [CommRing A] (J : Ideal A) (x : A), w028760 J x → x ∈ J.radical

def w447302 : Prop :=
  ∀ (A : Type) [CommRing A] {ι φ σ : Type} (θ : ι → A) (W : φ → A) (χ : σ → A) (e : ℕ)
    (ch : A), ch ∈ Ideal.span (Set.range χ) → (∀ s, χ s ∈ Ideal.span (Set.range θ)) →
    (∀ s a, χ s * θ a ^ e ∈ (Ideal.span (Set.range W)).radical) →
    Ideal.span (Set.range fun f => algebraMap A (Localization.Away ch) (W f)) = ⊤

def w976459 : Prop :=
  ∀ (A : Type) [CommRing A] {ι φ σ : Type} (θ : ι → A) (W : φ → A) (χ : σ → A) (e : ℕ)
    (ch : A), ch ∈ Ideal.span (Set.range χ) → (∀ s, χ s ∈ Ideal.span (Set.range θ)) →
    (∀ s a, w028760 (Ideal.span (Set.range W)) (χ s * θ a ^ e)) →
    Ideal.span (Set.range fun f => algebraMap A (Localization.Away ch) (W f)) = ⊤

end w439130.w611278.v276569
