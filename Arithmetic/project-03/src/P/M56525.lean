module
public import P.M67789

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

def v413650.v715385 (g : ℕ) (hg : 2 ≤ g) : v413650 g := ⟨4, by simp only [Finset.mem_Icc]; omega⟩

abbrev w119141.w158312 (s : w119141) (c : Fin (w406514 s.σ.g 4)) : w852238 s.σ.g :=
  .inl ⟨v413650.v715385 s.σ.g s.σ.two_le, c⟩

structure w972627 (s : w119141) (φ : Type) extends w405116 s φ where
  pivot : Fin (w406514 s.σ.g 4)
  line : φ → Fin (w406514 s.σ.g 4) → s.w114624
  w138903 : ∀ f l, line f l ∈ lines f
  w986759 : φ → Fin (w406514 s.σ.g 4) → w852238 s.σ.g → Fin s.w252263
  w818079 : φ → Fin (w406514 s.σ.g 4) → Fin (w406514 s.σ.g 4) → w852238 s.σ.g → Fin s.w252263
  w472522 : ∀ f l c i, (w818079 f l c i : ℕ) = w986759 f l i + if i = s.w158312 c then 1 else 0
  index : φ → Fin (w406514 s.σ.g 4) → ℕ

structure w189896 (s : w119141) (φ : Type) (R : Type) [CommRing R] where
  base : w201712 s R
  classes : w950109 s φ R
  θ : φ → Fin (w406514 s.σ.g 4) → R
  M : φ → Fin (w406514 s.σ.g 4) → R

namespace w189896

variable {s : w119141} {φ R S : Type} [CommRing R] [CommRing S] (t : w189896 s φ R)

def w560990 (f : R →+* S) : w189896 s φ S where
  base := t.base.w560990 f
  classes := t.classes.w560990 f
  θ c i := f (t.θ c i)
  M c i := f (t.M c i)

structure w776169 (c : w972627 s φ) : Prop where
  base : t.base.w776169
  classes : t.classes.w776169 c.tow405116 t.base
  w475453 : ∀ f, t.classes.scale f (.inr true) = 1
  w336860 : ∀ f a, t.θ f a * t.classes.scale f (s.w158312 a) = t.base.w389306 ^ (8 * c.ε f)
  w505449 : ∀ f (i : w962455 s.σ.g), 6 ≤ i.1.1 → i.1.1 ≤ 9 →
    t.classes.scale f (.inl i) = t.base.w389306 ^ (c.A * c.ε f)
  dual : ∀ f a, ∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.w818079 f l a)).coeff (c.index f l) =
    if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.w158312 a) else 0

def v135461 (c : w972627 s φ) (f : φ) : Set R :=
  t.classes.v135461 c.tow405116 t.base f ∪ Set.range (t.θ f) ∪ Set.range (t.M f)

def v490912 (c : w972627 s φ) (f : φ) : R := t.base.w622650 * t.base.w389306 ^ c.ε f

end w189896

end w439130.w250134
