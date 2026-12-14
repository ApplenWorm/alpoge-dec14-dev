module
public import P.M67789

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

def v413650.v513519 (g : ℕ) (hg : 2 ≤ g) : v413650 g := ⟨4 * (8 * g - 8), by simp only [Finset.mem_Icc]; omega⟩

structure w695717 (s : w119141) (ψ φ : Type) extends w405116 s φ where
  pivot : Fin (w406514 s.σ.g (4 * (8 * s.σ.g - 8)))
  first : ψ → s.σ.Γ
  second : ψ → s.σ.Γ
  power : ℕ
  power_pos : 0 < power
  w123202 : φ → Set (w483981 (Fin s.β.r))
  root : Fin s.β.r
  w050328 : ∀ f, v370472.w733139 (w123202 f) Finset.univ root
  ne_of_mem : ∀ f, ∀ q ∈ w123202 f, q.2.2.1 ≠ q.2.2.2
  w883469 : ∀ f v, w324842 (w123202 f) v → .inr v ∈ lines f
  raise : φ → Fin s.β.r → Fin s.β.r → ℕ
  lower : φ → Fin s.β.r → Fin s.β.r → ℕ

abbrev w695717.w296523 {s : w119141} {ψ φ : Type} (c : w695717 s ψ φ) : w962455 s.σ.g :=
  ⟨v413650.v513519 s.σ.g s.σ.two_le, c.pivot⟩

structure w001041 (R : Type) [CommRing R] where
  num : R[X][Y]
  den : R[X][Y]
  w826713 : R[X][Y]
  w294514 : R[X][Y]
  n : R[X]
  w517729 : R[X]
  w144115 : ℕ
  a : R[X]
  χ : R[X][Y]
  lcInv : R

namespace w001041

variable {R S : Type} [CommRing R] [CommRing S] (P : w001041 R)

def w560990 (f : R →+* S) : w001041 S where
  num := P.num.map (mapRingHom f)
  den := P.den.map (mapRingHom f)
  w826713 := P.w826713.map (mapRingHom f)
  w294514 := P.w294514.map (mapRingHom f)
  n := P.n.map f
  w517729 := P.w517729.map f
  w144115 := P.w144115
  a := P.a.map f
  χ := P.χ.map (mapRingHom f)
  lcInv := f P.lcInv

def w474787 : R[X] := C P.lcInv * P.χ.coeff 0

variable {s : w119141} (b : w201712 s R) (A B : s.σ.Γ) (e : ℕ)

structure w776169 : Prop where
  fraction : b.w399135 A ∣ b.w136368 A (s.σ.s B 1) * P.den - b.w136368 A (s.σ.s B 0) * P.num
  nonzero : w974128 P.w144115 P.w517729 P.n
  polar : b.w399135 A ∣ derivative (b.w399135 A) ^ s.σ.w095456 * P.w826713 - C P.n
  wronskian : b.w399135 A ∣
    w134753 (b.w399135 A) P.den P.num * P.w294514 - C (P.n * P.w474787 ^ e)
  w942209 : w829881 s.σ.w095456 P.χ
  w281910 : ∀ j, (P.χ.coeff j).natDegree ≤ (s.σ.w095456 - j) * s.σ.w095456
  eqn : b.w399135 A ∣ ∑ j ∈ Finset.range (s.σ.w095456 + 1), C (P.χ.coeff j) *
    (b.w136368 A (s.σ.s B 0) * s.σ.w673880 b.w399135 (b.w136368 A) B) ^ j *
      b.w136368 A (s.σ.s A 0) ^ (s.σ.w095456 * (s.σ.w095456 - j))
  w880696 : w829881 (s.σ.w095456 * s.σ.w095456) P.w474787
  w096180 : P.w474787 ^ e ∣ 1 - P.a * P.n

def v135461 : Set R :=
  insert b.U (w344380 (b.w399135 A) ∪ w344380 P.num ∪ w344380 P.den ∪ w344380 P.w826713 ∪
    w344380 P.w294514 ∪ w270035 P.n ∪ w270035 P.a ∪ w270035 (P.w474787 ^ e) ∪
      ⋃ i, w344380 (b.w136368 A (s.basis i) %ₘ b.w399135 A))

end w001041

structure w577912 (s : w119141) (ψ φ : Type) (R : Type) [CommRing R] where
  base : w201712 s R
  classes : w950109 s φ R
  pair : ψ → w001041 R
  part : φ → Fin s.β.r → Fin s.β.r → R
  w633405 : φ → Fin s.β.r → Fin s.β.r → R

namespace w577912

variable {s : w119141} {ψ φ R S : Type} [CommRing R] [CommRing S] (t : w577912 s ψ φ R)

def w560990 (f : R →+* S) : w577912 s ψ φ S where
  base := t.base.w560990 f
  classes := t.classes.w560990 f
  pair c := (t.pair c).w560990 f
  part c i j := f (t.part c i j)
  w633405 c i j := f (t.w633405 c i j)

variable (c : w695717 s ψ φ)

def small (f : φ) : R := if c.ε f = 0 then t.base.U else t.base.w622650

def w363970 (f : φ) : R := if c.ε f = 0 then t.base.w622650 else t.base.U

structure w776169 : Prop where
  base : t.base.w776169
  classes : t.classes.w776169 c.tow405116 t.base
  pair : ∀ f, (t.pair f).w776169 t.base (c.first f) (c.second f) c.power
  w191871 : ∀ f, t.classes.scale f (.inl c.w296523) = t.base.q ^ (8 * (8 * s.σ.g - 8) * c.ε f)
  w505449 : ∀ f (i : w962455 s.σ.g), 4 * (8 * s.σ.g - 8) < i.1.1 →
    t.classes.scale f (.inl i) = t.base.w389306 ^ (c.A * c.ε f)
  part : ∀ f i j, i ≠ j → (t.base.v080867 j - t.base.v080867 i) * t.small c f ^ c.raise f i j =
    t.small c f ^ c.lower f i j * t.part f i j
  w633405 : ∀ f i j, i ≠ j → t.part f i j * t.w633405 f i j = t.small c f

def v135461 : ψ ⊕ φ → Set R
  | .inl f => (t.pair f).v135461 t.base (c.first f) c.power
  | .inr f => insert (t.small c f) (t.classes.v135461 c.tow405116 t.base f ∪ t.base.v455516 '' c.w123202 f ∪
      Set.range (fun w842588 : Fin s.β.r × Fin s.β.r => t.part f w842588.1 w842588.2) ∪
      Set.range fun w842588 : Fin s.β.r × Fin s.β.r => t.w633405 f w842588.1 w842588.2)

def v490912 : ψ ⊕ φ → R
  | .inl _ => t.base.w622650
  | .inr f => t.w363970 c f * t.base.w389306 ^ c.ε f

end w577912

end w439130.w250134
