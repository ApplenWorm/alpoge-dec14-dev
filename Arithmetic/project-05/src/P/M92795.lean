module
public import P.M24910

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w436414
variable {T : w424533 ρ} {t : ℕ} (X : w436414 T t)

def w275534 : Prop :=
  ∀ b, ∃ σ : ∀ (R : Type) [CommRing R] [Algebra k R], {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} →
      X.w300491 R,
    (∀ (R : Type) [CommRing R] [Algebra k R] x, T.w588642 (X.proj (σ R x)) b x.1) ∧
    ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) x y,
      (∀ l, y.1 l = f (x.1 l)) → X.map f (σ R x) = σ S y

def w998114 : Prop :=
  ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : w424533 ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.w300491 R ≃+ T'.w300491 R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
    (ω : w473788 ρ') (h : ω.g = r' + 1), v178736 ρ' ∧
    (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.w300491 R),
      φ S (X.map f P) = T'.map f (φ R P)) ∧
    T'.w588642 (0 : T'.w300491 k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.w449565 b) ∧ T'.w565239 o e fun a => ω.c (a.cast h.symm)

end w436414
end w387988.w430892
