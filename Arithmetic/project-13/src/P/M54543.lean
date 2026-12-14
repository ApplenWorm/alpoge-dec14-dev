import P.M47935
import P.M45441
import P.M73340
import P.M62650
import P.M51952
import P.M90125
import P.M28661
import P.M84128

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466

variable {A : v746865} (d : v622112 A)

def w389865 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.w689796 q T n

def w781854 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def w628717 (A : v746865) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  w175802.w332695 A U U' - Real.log q * A.w640768 q U U'

def w052118 {k : ℕ} (E : w494126 A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.v892529 (0, 1)) + 186 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462)

abbrev w362792 (A : v746865) (g : w354531 v642603) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

end w439130.E.v307400
