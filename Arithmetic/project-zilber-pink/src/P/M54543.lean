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

def w846758 (I : Finset v642603) (g : w354531 v642603) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K

structure v494048 (A : v746865) (I : Finset v642603) (Φ : A.M.F → ℝ) (w392597 : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.w152852 y → A.w152852 z → w904492.w327685 y w392597 → w904492.w327685 z w392597 → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ g y, w846758 I g → A.w152852 y → w904492.w327685 y w392597 → Φ y - a' * w225675 y.w219048 ≤ Φ (A.tow058570.v481252 g y)
  le : ∀ y, A.w152852 y → w904492.w327685 y w392597 → Φ y ≤ a * w225675 y.w219048

end w439130.E.v307400
