module
public import P.M80595

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R S : Type} [CommRing R] [CommRing S] {ν : v100803 R} {n : ℕ} {s : w119141} {ψ φ : Type}

theorem w130153.w841495.w097945 {κ : Type} {N : ℕ} {t : w130153 κ N R} (h : t.w841495 ν n) (f : R →+* S) :
    (t.w560990 f).w841495 (w900740 S) n :=
  ⟨fun c => (w908422 ν f (t.χ c)).trans (h.eqn c),
    fun γ => (w652434 ν f (t.τ γ)).trans (h.trace γ)⟩

theorem w201712.w841495.w097945 {t : w201712 s R} (h : t.w841495 ν n) (f : R →+* S) :
    (t.w560990 f).w841495 (w900740 S) n :=
  ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, fun η => (w908422 ν f (t.w810337 η)).trans (h.w810337 η),
    fun η => (w652434 ν f (t.denom η)).trans (h.denom η),
    fun η => (w652434 ν f (t.w647359 η)).trans (h.w647359 η), h.w144115⟩

theorem w950109.w841495.w097945 {t : w950109 s φ R} (h : t.w841495 ν n) (f : R →+* S) :
    (t.w560990 f).w841495 (w900740 S) n :=
  ⟨fun _ _ => Nat.zero_le _, fun c η => (h.table c η).w097945 f⟩

theorem w001041.w841495.w097945 {t : w001041 R} (h : t.w841495 ν n) (f : R →+* S) :
    (t.w560990 f).w841495 (w900740 S) n :=
  ⟨(w908422 ν f t.num).trans h.num, (w908422 ν f t.den).trans h.den,
    (w908422 ν f t.w826713).trans h.w826713,
    (w908422 ν f t.w294514).trans h.w294514,
    (w652434 ν f t.n).trans h.poly, (w652434 ν f t.w517729).trans h.w517729,
    h.w144115, (w652434 ν f t.a).trans h.inverse, (w908422 ν f t.χ).trans h.eqn,
    Nat.zero_le _⟩

theorem w189896.w841495.w097945 {t : w189896 s φ R} (h : t.w841495 ν n) (f : R →+* S) :
    (t.w560990 f).w841495 (w900740 S) n :=
  ⟨h.base.w097945 f, h.classes.w097945 f, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

theorem w577912.w841495.w097945 {t : w577912 s ψ φ R} (h : t.w841495 ν n) (f : R →+* S) :
    (t.w560990 f).w841495 (w900740 S) n :=
  ⟨h.base.w097945 f, h.classes.w097945 f, fun c => (h.pair c).w097945 f,
    fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

end w439130.w250134
