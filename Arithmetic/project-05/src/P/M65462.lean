module
public import P.M27764

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988

open scoped Nat

def w736448 : Prop :=
  w145154 → w461056 → ∀ K₀ : ℕ, w376569 1 K₀ →
    w062807 (w278045 K₀)

def w165134 : Prop :=
  w145154 → ∀ K₀ : ℕ, w919875 1 K₀ →
    w057618 (w667089 K₀)

def w056118 : Prop :=
  ∀ (D : Finset ℕ) (t : ℕ → ℤ) (y : ℤ),
    y ^ 2 * |∏ d ∈ D, (y + t d) - y ^ D.card - (∑ d ∈ D, t d) * y ^ (D.card - 1)| ≤
      (∏ d ∈ D, (1 + |t d|)) * |y| ^ D.card

def w436362 : Prop :=
  ∀ A B n : ℕ, 1 ≤ A → 1 ≤ B → 4 * A * B ^ 2 ≤ n → A * B ^ n < n !

def w025231 : Prop :=
  w502391 → w056118 → w436362 → ∀ K : ℕ → ℕ,
    (∀ k : ℕ, 2 ≤ k → w153163 (1 / (((k - 1 : ℕ) : ℝ) + 1)) (K (k - 1))) →
      w922052 K

def w171172 : Prop :=
  ∀ K : ℕ → ℕ, w922052 K → w676085 (w547443 K)

def w698683 : Prop :=
  Primrec₂ w278045 ∧
    Primrec (fun p : ℕ × ℕ × ℕ => w667089 p.1 p.2.1 p.2.2)

def w091231 : Prop :=
  Primrec (fun p : ℕ × ℕ × ℕ => w559856 p.1 p.2.1 p.2.2) ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (w547443 K)

end w439130.w409989.w451509
