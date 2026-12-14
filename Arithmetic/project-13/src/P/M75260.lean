import P.M06879

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E
open w357961 w357961.w075803 w357961.w075803.w700974

structure w524132 (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  w115411 : Real.log J ≤ t
  w144903 : 20 ≤ J
  w233750 : 20 ≤ b
  w115822 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  w524004 : t ^ C ≤ J
  w006057 : t ^ (10 * (b + 30)) ≤ J

structure w178017 {A : v746865} (d : v622112 A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.w339979 c₀
  w886819 : w524132 n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  w647818 : w556548 d b C J (w757148 (1 / 2) (v066965 J) (Real.log J ^ b)) ζ
  w453731 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    w560388.w480668.w703644 (v066965 J) (w757148 (1 / 2) (v066965 J) (Real.log J ^ b)) (w682037 b J)
        (ζ' P) (ζ P)

namespace w178017
variable {A : v746865} {d : v622112 A} {n : ℕ}
def t (W : w178017 d n) : ℝ := Real.log W.J
def Λ (W : w178017 d n) : Finset ℝ := w757148 (1 / 2) (v066965 W.J) (Real.log W.J ^ W.b)
end w178017

def w744651 : ℝ := 10 ^ 30
def w641148 {A : v746865} (d : v622112 A) (n : ℕ) : Filter (w178017 d n) := Filter.principal {W | w744651 ≤ W.t}

class w488775 (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w

end w439130.E
