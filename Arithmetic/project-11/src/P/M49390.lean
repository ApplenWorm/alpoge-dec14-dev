import P.M75506

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

def w330731 : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

def w855480 (p n : ℕ) (e : ℝ) : Set (v174850 (w635352 n)) := {a | v957260 p 1 a = e}

def w614481 (p n : ℕ) (e ν : ℝ) : Set (v174850 (w635352 n)) := {a | v957260 p 1 a = e ∧ v957260 p w330731 a < ν}

def w118175 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (w080701.w702044 p)),
      (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : v129527 (w080701.w702044 p) (w635352 n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p) (w635352 n),
        Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : v129527 (w080701.w702044 p) (w635352 n)), Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 γ →
        σ Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 γ) ∧
      ∀ (t : ℝ) (Q : v129527 (w080701.w702044 p) (w635352 n)),
        Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w317477 p (w635352 n) (w080701.w702044 p) 0) t →
        σ Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) t

def w645061 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * w027890 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (w614481 p n e ν).ncard < (w855480 p n e).ncard

end w403962.w926509
