module
public import P.M14239

@[expose] public section

noncomputable section

namespace w439130.w250134
open Polynomial
open scoped Polynomial.Bivariate

variable {R : Type} [CommRing R] {n : ℕ}

variable (R) in
def w900740 : v100803 R where
  size _ := 0
  size_zero := rfl
  size_one := rfl
  w745277 _ := rfl
  w838423 _ _ := le_rfl
  w704199 _ _ := Nat.zero_le _

@[simp] theorem w699944 (x : R) : (w900740 R).size x = 0 := rfl

theorem w947602 (x : R) : (w900740 R).size x ≤ n := Nat.zero_le n

theorem w153303 (p : R[X]) : (w900740 R).v185148.size p = p.natDegree :=
  le_antisymm ((w900740 R).w572867 le_rfl fun _ => le_rfl) ((w900740 R).w199580 p)

section Map
variable {S : Type} [CommRing S] (ν : v100803 R) (f : R →+* S)

theorem w652434 (p : R[X]) : (w900740 S).v185148.size (p.map f) ≤ ν.v185148.size p :=
  ν.w553404 _ f (fun _ => Nat.zero_le _) p

theorem w908422 (u : R[X][Y]) : (w900740 S).w284285.size (u.map (mapRingHom f)) ≤ ν.w284285.size u :=
  ν.w116568 _ f (fun _ => Nat.zero_le _) u

theorem w724157 (p : R[X]) : (w900740 R).v185148.size p ≤ ν.v185148.size p := by
  simpa using w652434 ν (RingHom.id R) p

theorem w627672 (u : R[X][Y]) : (w900740 R).w284285.size u ≤ ν.w284285.size u := by
  simpa using w908422 ν (RingHom.id R) u

variable {ν}

theorem w130153.w841495.v838020 {κ : Type} {N : ℕ} {t : w130153 κ N R} (h : t.w841495 ν n) :
    t.w841495 (w900740 R) n :=
  ⟨fun c => (w627672 ν _).trans (h.eqn c), fun γ => (w724157 ν _).trans (h.trace γ)⟩

end Map

end w439130.w250134
