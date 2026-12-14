module
public import P.M32450
public import P.M60797
public import P.M87544

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

abbrev v413650 (g : ℕ) : Type := {k : ℕ // k ∈ Finset.Icc 4 (8 * (8 * g - 8) + 2)}

abbrev w406514 (g k : ℕ) : ℕ := (2 * k - 1) * (g - 1)

abbrev w962455 (g : ℕ) : Type := Σ k : v413650 g, Fin (w406514 g k.1)

abbrev w852238 (g : ℕ) : Type := w962455 g ⊕ Bool

structure w119141 : Type 1 where
  σ : v088177
  β : w609803 σ
  basis : w962455 σ.g → σ.w380327
  w028586 : ∀ i, σ.wt (basis i) = i.1.1

namespace w119141

variable (s : w119141)

abbrev w114624 : Type := s.σ.Γ ⊕ v189202 (Fin s.β.r)

abbrev w252263 : ℕ := s.σ.w095456 * s.β.d + 1

def w702092 : s.w114624 → s.σ.Γ := Sum.elim id fun _ => s.σ.w827718

def w044206 : s.w114624 → ℕ := Sum.elim (fun _ => 1) fun _ => s.β.d

def w382562 : w852238 s.σ.g → ℕ := Sum.elim (fun i => i.1.1) fun _ => 0

end w119141

structure w201712 (s : w119141) (R : Type) [CommRing R] where
  core : s.σ.w420227 → R
  branch : s.β.w204133 → R
  left : ∀ k : v413650 s.σ.g, Fin (w406514 s.σ.g k.1) → v126896 (k.1 * s.σ.w095456 ^ 2) → R
  U : R
  w622650 : R
  q : R
  w389306 : R
  w810337 : s.w114624 → R[X][Y]
  denom : s.w114624 → R[X]
  w647359 : s.w114624 → R[X]
  w144115 : s.w114624 → ℕ

namespace w201712

variable {s : w119141} {R S : Type} [CommRing R] [CommRing S] (b : w201712 s R)

def w560990 (f : R →+* S) : w201712 s S where
  core l := f (b.core l)
  branch l := f (b.branch l)
  left k a c := f (b.left k a c)
  U := f b.U
  w622650 := f b.w622650
  q := f b.q
  w389306 := f b.w389306
  w810337 η := (b.w810337 η).map (mapRingHom f)
  denom η := (b.denom η).map f
  w647359 η := (b.w647359 η).map f
  w144115 := b.w144115

abbrev w399135 (c : s.σ.Γ) : R[X][Y] := v088177.w399135 b.core c

abbrev w136368 (c : s.σ.Γ) (t : s.σ.w380327) : R[X][Y] := v088177.w136368 b.core c t

abbrev v080867 (i : Fin s.β.r) : R := w609803.w527508 b.branch i

def v455516 (q : w483981 (Fin s.β.r)) : R := (b.v080867 q.1 - b.v080867 q.2.1) * b.branch (.inverse q.2.2.1 q.2.2.2)

def w418377 : s.w114624 → R[X] := Sum.elim (fun _ => X) fun _ => w609803.w270279 b.branch

def v903378 : s.w114624 → R := Sum.elim (fun _ => 0) fun v => b.v080867 v.1.2.1

def v200100 : s.w114624 → R := Sum.elim (fun _ => 1) fun v => b.v080867 v.1.2.2 - b.v080867 v.1.2.1

def w774887 : s.w114624 → R := Sum.elim (fun _ => 1) fun v => b.branch (.inverse v.1.2.2 v.1.2.1)

def w393044 (η : s.w114624) : R[X] := C (b.w774887 η) * (b.w418377 η - C (b.v903378 η))

def w611455 : s.w114624 → R[X][Y]
  | .inl c => derivative (b.w399135 c) ^ s.σ.w095456
  | .inr v => C ((w473284 b.v455516 v).comp (b.w393044 (.inr v)))

def v761929 (sc : w852238 s.σ.g → R) (η : s.w114624) : w390194 (w852238 s.σ.g) R where
  G := b.w399135 (s.w702092 η)
  π := b.w418377 η
  b := b.v903378 η
  ρ := b.v200100 η
  w609053 := b.w774887 η
  D := b.denom η
  num c := C (C (sc c)) * match c with
    | .inl i => b.w136368 (s.w702092 η) (s.basis i) * b.w810337 η ^ i.1.1
    | .inr true => b.w611455 η
    | .inr false => Y
  wt := s.w382562

structure w776169 : Prop where
  core : v088177.Core b.core
  branch : w609803.v782116 b.branch b.core
  independent : ∀ k, v088177.v754733 b.core (fun a => s.basis ⟨k, a⟩) (b.left k)
  w640317 : b.U * b.w622650 = 1
  w673934 : b.q * b.w389306 = 1
  nonzero : ∀ η, w974128 (b.w144115 η) (b.w647359 η) (b.denom η)
  w810337 : ∀ η, b.w399135 (s.w702092 η) ∣
    b.w810337 η * (derivative (b.w399135 (s.w702092 η)) ^ s.σ.w095456 * C (derivative (b.w418377 η))) -
      C (C (b.v200100 η)) * b.w611455 η * C ((b.denom η).comp (b.w393044 η))

end w201712

structure w405116 (s : w119141) (φ : Type) where
  lines : φ → Set s.w114624
  ε : φ → ℕ
  w421817 : ∀ f, ε f ≤ 1
  A : ℕ

structure w950109 (s : w119141) (φ : Type) (R : Type) [CommRing R] where
  scale : φ → w852238 s.σ.g → R
  table : φ → s.w114624 → w130153 (w852238 s.σ.g) s.w252263 R

namespace w950109

variable {s : w119141} {φ R S : Type} [CommRing R] [CommRing S] (t : w950109 s φ R)

def w560990 (f : R →+* S) : w950109 s φ S where
  scale c i := f (t.scale c i)
  table c η := (t.table c η).w560990 f

def w776169 (c : w405116 s φ) (b : w201712 s R) : Prop :=
  ∀ f, ∀ η ∈ c.lines f, (t.table f η).w009652 (b.v761929 (t.scale f) η) s.σ.w095456 (s.w044206 η)

def v135461 (c : w405116 s φ) (b : w201712 s R) (f : φ) : Set R :=
  insert (b.w389306 ^ c.ε f) (⋃ η ∈ c.lines f, (t.table f η).v716576)

end w950109

end w439130.w250134
