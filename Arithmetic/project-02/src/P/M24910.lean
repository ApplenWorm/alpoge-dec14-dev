module
public import P.M89142

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

structure w436414 (T : w424533 ρ) (t : ℕ) : Type 1 where
  w300491 : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (w300491 R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → w300491 R →+ w300491 S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : w300491 R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (P : w300491 R), map f' (map f P) = map (f'.comp f) P
  proj : ∀ {R : Type} [CommRing R] [Algebra k R], w300491 R →+ T.w300491 R
  proj_map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : w300491 R),
    proj (map f P) = T.map f (proj P)
  w208618 : ∀ {R : Type} [CommRing R] [Algebra k R], Additive (Fin t → Rˣ) →+ w300491 R
  w365817 : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (u : Fin t → Rˣ),
    map f (w208618 (.ofMul u)) = w208618 (.ofMul fun j => Units.map (f : R →* S) (u j))
  w722683 : ∀ {R : Type} [CommRing R] [Algebra k R], Function.Injective (w208618 (R := R))
  exact : ∀ {R : Type} [CommRing R] [Algebra k R] (P : w300491 R), proj P = 0 ↔ ∃ u, w208618 u = P
  lift : ∀ {R : Type} [CommRing R] [Algebra k R] (P : T.w300491 R), ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s,
    ∃ Q : w300491 (Localization.Away f), proj Q = T.map (IsScalarTower.toAlgHom k R (Localization.Away f)) P

attribute [instance] w436414.group

def w290001 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
    ∀ (T : w424533 ρ) (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.w588642 (0 : T.w300491 k) o e →
    ∀ (ω : w473788 ρ) (h : ω.g = r + 1), (∀ b, ω.Λ b = ∅ ↔ T.w449565 b) →
      T.w565239 o e (fun a => ω.c (a.cast h.symm)) →
      ∃ G : ω.w606158, ω.v862333 ∧ ω.v556251 ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.w300491 L ≃+ G.v294081 L, ∀ P x, (e P).v753664 x ↔ T.v753664 P x

def w564697 : Prop := w732178 → w590141 → w816072 → w290001

def w899719 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
    ∀ T : w424533 ρ, (∀ j, T.w449565 j) → ∀ (t : ℕ) (X : w436414 T t),
    ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : w424533 ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.w300491 R ≃+ T'.w300491 R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
      (ω : w473788 ρ') (h : ω.g = r' + 1), v178736 ρ' ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.w300491 R),
        φ S (X.map f P) = T'.map f (φ R P)) ∧
      T'.w588642 (0 : T'.w300491 k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.w449565 b) ∧ T'.w565239 o e fun a => ω.c (a.cast h.symm)

def w683042 : Prop := w732178 → w899719

end w387988.w430892
