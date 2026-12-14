module
public import P.M53349

@[expose] public section

noncomputable section
namespace w387988.w430892.w064250
open MvPolynomial

variable (S : Type) [Fintype S] [DecidableEq S] (r : ℕ)

abbrev w408743 : Type := Option (S × Fin 4)

def dim : ℕ := Fintype.card (Fin (r + 1) × w408743 S) - 1

def v382616 : Fin (r + 1) × w408743 S ≃ Fin (dim S r + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm

abbrev w647678 (ι : Type) : Type :=
  ((Fin (r + 1) × w408743 S) × (Fin (r + 1) × w408743 S)) ⊕ (ι × w408743 S) ⊕ (Fin (r + 1) × S × Fin 3)

variable {S r}

def Y {R : Type} [CommSemiring R] (p : Fin (r + 1) × w408743 S) : MvPolynomial (Fin (dim S r + 1)) R :=
  X (v382616 S r p)

def v952775 (s : S) (j : Fin 2) : w408743 S := some (s, ![0, 2] j)

def den (s : S) (j : Fin 2) : w408743 S := some (s, ![1, 3] j)

variable {k : Type} [Field k] {ι : Type}

def v748800 (l : Fin (r + 1)) (s : S) (t : Fin 3) : MvPolynomial (Fin (dim S r + 1)) k :=
  ![Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2,
    Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none),
    Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2] t

def eqns (ρ : ι → MvPolynomial (Fin (r + 1)) k) : w647678 S r ι → MvPolynomial (Fin (dim S r + 1)) k
  | .inl (p, q) => Y p * Y q - Y (p.1, q.2) * Y (q.1, p.2)
  | .inr (.inl (i, κ)) => rename (fun m => v382616 S r (m, κ)) (ρ i)
  | .inr (.inr (l, s, t)) => v748800 l s t

variable (S)

def w945867 (g : ℕ) : Fin g ⊕ (S × Fin 2) ≃ Fin (g + Fintype.card (S × Fin 2)) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv

variable {S}

def w864640 (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (j : Fin (dim S r + 1)) : Finset (Fin (dim S r + 1)) :=
  Finset.univ.filter fun j' =>
    (((v382616 S r).symm j').1 ∈ Λ ((v382616 S r).symm j).1 ∧ ((v382616 S r).symm j').2 = ((v382616 S r).symm j).2) ∨
      (((v382616 S r).symm j).2 ≠ none ∧ ((v382616 S r).symm j').1 = ((v382616 S r).symm j).1)

def w721920 (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (κ : w408743 S)
    (q : Fin (r + 1) × w408743 S) : MvPolynomial (Fin (dim S r + 1)) k :=
  if q.2 = κ then Y (b, κ) * rename (fun m => v382616 S r (m, κ)) (c q.1) else 0

def w092649 (M : ℕ) (s : S) (j : Fin 2) (b : Fin (r + 1)) (κ : w408743 S) (q : Fin (r + 1) × w408743 S) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  if q = (b, none) then -Y (b, κ) ^ (M + 1)
  else if q = (b, v952775 s j) then
    (if κ = none then Y (b, none) ^ M * Y (b, den s j) else Y (b, κ) ^ (M + 1))
  else 0

variable {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def coeff (ω : w473788 ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2))) (j j' : Fin (dim S r + 1)) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  match (w945867 S ω.g).symm a with
  | .inl a => w721920 (ω.c a ((v382616 S r).symm j).1) ((v382616 S r).symm j).1 ((v382616 S r).symm j).2 ((v382616 S r).symm j')
  | .inr (s, t) => w092649 ω.M s t ((v382616 S r).symm j).1 ((v382616 S r).symm j).2 ((v382616 S r).symm j')

def v821038 {F : Type} [Field F] (c : S → F) : w408743 S → F
  | none => 1
  | some (s, t) => ![c s, (c s)⁻¹, 1 - c s, (1 - c s)⁻¹] t

def w335257 {F : Type} [Field F] (z : Fin (r + 1) → F) (c : S → F) : Fin (dim S r + 1) → F :=
  fun j => z ((v382616 S r).symm j).1 * v821038 c ((v382616 S r).symm j).2

end w387988.w430892.w064250
