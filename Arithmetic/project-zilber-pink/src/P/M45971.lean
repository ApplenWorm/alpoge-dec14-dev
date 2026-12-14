module
public import P.M22030
public import P.M01722

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961 w080701

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def w909024 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : w778835 D q := fun j => ((b.repr t j : ℤ) : ZMod q)

def w251105 (b : Module.Basis D ℤ O) {q : ℕ} (x : w778835 D q) (t : O) : w778835 D q := x + w909024 b q t

def w154501 (b : Module.Basis D ℤ O) (t : O) : ℕ := Finset.univ.sup fun j => (b.repr t j).natAbs

def w847494 {q : ℕ} (Ω : ℕ) (x : w778835 D q) : D → ℕ := fun j => (x j).val / Ω

end w883580.Field
