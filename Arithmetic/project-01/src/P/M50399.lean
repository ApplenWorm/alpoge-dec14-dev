import P.M71913

namespace w123946

open Matrix MvPolynomial w242173.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev w811617 (n : Type) : Type := (n → ℚ) × (n → ℚ)

def w419095 (a b : w811617 n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def w829584 (n : Type) : AddSubgroup (w811617 n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def w837989 {m : ℕ} (b : w529675 n m) : w811617 n := (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def v382633 (a : w811617 n) : V n := (fun i => a.1 i, fun i => a.2 i)

structure w702885 (r : ℕ) (e : ℚ → k) (θ : w811617 n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  w443008 : ∀ a, ∀ l ∈ w829584 n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + w419095 a l) * θ a
  w833144 : ∃ c : w529675 n r → ℚ, ∀ a : Fin (2 * r) → w811617 n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + w419095 (w837989 b) (∑ j, a j)) * ∏ i, θ (a i + w837989 b)

def w359708 (r : ℕ) (θ : w811617 n → k) : Prop := ∀ a, ∃ b, r • b ∈ w829584 n ∧ θ (a + b) ≠ 0

def w972854 (m : ℕ) (e : ℚ → k) (θ : w811617 n → k) (a : w811617 n) (b : w529675 n m) : k :=
  e (w419095 (w837989 b) (m • a)) * θ (m • a + w837989 b)

end w123946
