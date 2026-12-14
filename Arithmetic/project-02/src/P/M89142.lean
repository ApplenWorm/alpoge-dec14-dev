module
public import P.M04861

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure w424533 (ρ : ι → MvPolynomial (Fin (r + 1)) k) : Type 1 where
  w300491 : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (w300491 R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → w300491 R →+ w300491 S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : w300491 R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S T : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] T) (P : w300491 R), map f' (map f P) = map (f'.comp f) P
  w449565 : Fin (r + 1) → Prop
  w588642 : ∀ {R : Type} [CommRing R] [Algebra k R], w300491 R → Fin (r + 1) → (Fin (r + 1) → R) → Prop
  w400288 : ∀ {R : Type} [CommRing R] [Algebra k R] {P : w300491 R} {j x}, w588642 P j x → x j = 1 ∧ ∀ i, aeval x (ρ i) = 0
  w400542 : ∀ {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : w300491 R} {j x}, w588642 P j x → w449565 j
  w360555 : ∀ {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (r + 1) → R}, w449565 j → x j = 1 →
    (∀ i, aeval x (ρ i) = 0) → ∃ P : w300491 R, w588642 P j x
  ext : ∀ {R : Type} [CommRing R] [Algebra k R] {P Q : w300491 R} {j x}, w588642 P j x → w588642 Q j x → P = Q
  w928753 : ∀ {R : Type} [CommRing R] [Algebra k R] {P : w300491 R} {i j x y}, w588642 P j x → w588642 P i y → x = x i • y
  smul : ∀ {R : Type} [CommRing R] [Algebra k R] {P : w300491 R} {i j x} {u : R}, w449565 i → w588642 P j x → u * x i = 1 →
    w588642 P i (u • x)
  w787525 : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : w300491 R} {j x},
    w588642 P j x → w588642 (map f P) j fun l => f (x l)
  cover : ∀ {L : Type} [Field L] [Algebra k L] (P : w300491 L), ∃ j x, w588642 P j x
  isOpen : ∀ {R : Type} [CommRing R] [Algebra k R] (P : w300491 R) (j), ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, w588642 (map f P) j y) ↔ I.map f = ⊤

attribute [instance] w424533.group

namespace w424533
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : w424533 ρ)

def w565239 (o : Fin (r + 1)) (e : Fin (r + 1) → k)
    (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x y : Fin (r + 1) → R) (P Q : T.w300491 (DualNumber R)),
    T.w588642 P b (fun l => inl (x l) + inr (y l)) → T.w588642 Q b (fun l => inl (x l)) →
    T.w588642 (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a b l) * y l)

def w764349 (o : Fin (r + 1)) (e : Fin (r + 1) → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (m m' : Fin (r + 1) → R) (P Q : T.w300491 (DualNumber R)),
    T.w588642 P o (fun a => inl (algebraMap k R (e a)) + inr (m a)) →
    T.w588642 Q o (fun a => inl (algebraMap k R (e a)) + inr (m' a)) →
    T.w588642 (P + Q) o fun a => inl (algebraMap k R (e a)) + inr (m a + m' a)

def v753664 {L : Type} [Field L] [Algebra k L] (P : T.w300491 L) (x : Fin (r + 1) → L) : Prop :=
  ∃ j, x j ≠ 0 ∧ T.w588642 P j ((x j)⁻¹ • x)
end w424533

def w732178 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : w424533 ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.w588642 (0 : T.w300491 k) o e → T.w764349 o e ∧
    ∃ (M : ℕ) (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k),
      (∀ a b l, (c a b l).IsHomogeneous M) ∧ (∀ a b, ∑ l, c a b l * X l = 0) ∧ T.w565239 o e c

def w590141 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : w424533 ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k) (c), T.w588642 (0 : T.w300491 k) o e → T.w764349 o e → T.w565239 o e c →
    ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), T.w449565 b → x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → ∀ a (D D' : Derivation k L L),
      D (∑ l, aeval x (c a b l) * D' (x l)) - D' (∑ l, aeval x (c a b l) * D (x l)) =
        ∑ l, aeval x (c a b l) * (⁅D, D'⁆ : Derivation k L L) (x l)

def w816072 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : w424533 ρ),
    ∃ (n : ℕ) (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ∀ (L : Type) [Field L] [Algebra k L] (P Q : T.w300491 L) x y, T.v753664 P x → T.v753664 Q y →
        (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
        ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → T.v753664 (P - Q) fun l => aeval (Sum.elim x y) (law j l)

def v897773 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
    ∀ T : w424533 ρ, (∀ j, T.w449565 j) → ∃ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 ∧ ω.v556251 ∧
      (∀ b, ω.Λ b = ∅) ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.w300491 L ≃+ G.v294081 L, ∀ P x, (e P).v753664 x ↔ T.v753664 P x

def w277221 : Prop := w732178 → w590141 → w816072 → v897773

end w387988.w430892
