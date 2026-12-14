module
public import Mathlib

@[expose] public section

namespace w439130.V.w052580
open Encodable

abbrev v107705 : Type := List (Bool × List ℕ)

namespace v107705
def val {R : Type} [CommRing R] (x : ℕ → R) (p : v107705) : R :=
  (p.map fun m => (if m.1 then -1 else 1) * (m.2.map x).prod).sum
def v121055 (p q : v107705) : v107705 := p ++ q.map fun m => (!m.1, m.2)
def mul (p q : v107705) : v107705 := p.flatMap fun m => q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)
def v187407 (l : ℕ) (p : v107705) : v107705 := p.flatMap fun m => List.replicate (m.2.count l) (m.1, m.2.erase l)
def v580090 (p q : List v107705) : v107705 := (List.zipWith mul p q).flatten
def v450230 (p : v107705) : Bool := p.all fun m =>
  p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2
def w692196 (a : ℕ) (L : List ℕ) (p : v107705) : Bool := p.all fun m => m.2.all fun i => i < a || L.contains i
def v551558 (a : ℕ) (p : v107705) : Bool := p.w692196 a [] && !p.v450230
def v730958 (N : ℕ) (w : List v107705) : v107705 := (false, List.replicate w.length N) ::
  w.zipIdx.flatMap fun c => c.1.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate c.2 N)
end v107705

abbrev w659906 : Type := List ℕ × List ℕ × List v107705 × List (List v107705) × List (ℕ × ℕ × ℕ)

namespace w659906
variable (C : w659906)
def w083519 : List ℕ := C.1 ++ C.2.1
def v022429 (a N : ℕ) : Bool := C.1.length + a == N && C.2.2.1.length == C.2.1.length &&
  C.2.2.2.1.length == C.2.1.length && C.2.2.2.2.length == N + 1 && C.w083519.all (fun i => N < i && C.w083519.count i == 1) &&
  C.2.2.1.all (v107705.w692196 a C.w083519) && C.2.2.2.1.all (fun c => c.all (v107705.w692196 a C.w083519)) &&
  C.2.2.2.2.all fun t => C.w083519.contains t.1 && C.w083519.contains t.2.1 && C.w083519.contains t.2.2
def w910599 : List v107705 := C.w083519.map (fun i => [(false, [i, i + 1]), (true, [])]) ++ C.2.2.1 ++
  (C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
    (v107705.v580090 (C.2.1.map fun l => r.1.v187407 l) c.1).v121055 (if r.2 = c.2 then [(false, [])] else [])) ++
  C.2.2.2.2.zipIdx.map fun t => [(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])]
end w659906

abbrev w706430 : Type := v107705 × List (v107705 × v107705) × List w659906 × List (v107705 × v107705) × List (v107705 × List v107705)

namespace w706430
variable (P : w706430)
def equations (N : ℕ) : List v107705 := P.1 :: P.2.1.zipIdx.map fun d => (d.1.1.mul [(false, [N + 1 + d.2])]).v121055 d.1.2
def w694849 : List (List ℕ) := (P.2.2.1.map fun C => C.w083519.map (· + 1)).sections
def w910599 : List v107705 := P.2.2.1.flatMap w659906.w910599 ++ P.2.2.2.1.map fun c => c.1.v121055 c.2
def check (a N : ℕ) : Bool := P.1.w692196 (N + 1) [] && P.2.1.all (fun d => d.1.v551558 N && d.2.w692196 (N + 1) []) &&
  P.2.2.1.all (·.v022429 a N) && P.2.2.2.1.length == P.w694849.length &&
  (P.2.2.2.1.zip P.w694849).all (fun c => c.1.1.v551558 a && c.1.2.w692196 a c.2 && c.1.2.all fun m => m.2.any (a ≤ ·)) &&
  P.2.2.2.2.length == P.w910599.length && (P.2.2.2.2.zip P.w910599).all fun q =>
    q.1.1.v551558 N && ((q.1.1.mul q.2).v121055 (v107705.v580090 q.1.2 (P.equations N))).v450230
end w706430

def w058978 (i : ℕ × ℕ × List v107705) (c : List w706430) : Bool :=
  ((v107705.v730958 (i.1 + i.2.1) i.2.2).v121055 (c.foldr (fun P q => P.1.mul q) [(false, [])])).v450230 &&
    c.all (·.check i.1 (i.1 + i.2.1))
def w030219 (i c : ℕ) : Bool :=
  (decode i : Option (ℕ × ℕ × List v107705)).all fun i => (decode₂ (List w706430) c).any (w058978 i)
def w394550 : Prop := ∀ i, ∃ c, w030219 i c = true
def w137081 (h : w394550) (g : ℕ) : ℕ := ∑ i ∈ Finset.range (g + 1), Nat.find (h i)

def w173926 : Prop := ∀ p q : v107705, let ev := v107705.val (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ)
  ev (p ++ q) = ev p + ev q ∧ ev (p.v121055 q) = ev p - ev q ∧ ev (p.mul q) = ev p * ev q ∧
    (∀ l, ev (p.v187407 l) = MvPolynomial.pderiv l (ev p)) ∧ (p.v450230 = true ↔ ev p = 0) ∧
    (∀ (R : Type) [CommRing R] (x : ℕ → R), p.val x = MvPolynomial.aeval x (ev p)) ∧
    ∀ f : MvPolynomial ℕ ℤ, ∃ r : v107705, ev r = f ∧ r.length = ∑ m ∈ f.support, (f.coeff m).natAbs ∧
      ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support
def w074463 : Prop := Primrec₂ w030219
def w733912 : Prop := w074463 → ∀ h, Computable (w137081 h)

end w439130.V.w052580
