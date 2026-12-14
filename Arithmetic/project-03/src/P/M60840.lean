import P.M04784
import P.M39144
import P.M47248

open Module Matrix w242173.K w123946 w892023
open w217432 hiding w340002
open w268597 (w340002)
open scoped InnerProductSpace
noncomputable section
namespace w357067

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : w870640} [NumberField M] {e : w340002 →+* ℂ} {ε : ℚ → w340002}

structure Ab (M : w870640) (e : w340002 →+* ℂ) (ε : ℚ → w340002) (n : Type) [Fintype n] [DecidableEq n] where
  θ : w811617 n → w340002
  Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)
  Ω : Matrix n n ℂ
  c : ℂ
  w691979 : w294945 ε θ Φ
  w457948 : w558391 e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem w742715 (t : ℚ) (a : w811617 n) : v382633 (t • a) = (t : ℝ) • v382633 a := by ext <;> simp [v382633]

structure w430424 (Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)) (l : ℕ) (L : AddSubgroup (w811617 n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, w419095 a b = z
  le : ∀ a ∈ L, l • a ∈ w829584 n
  w006465 : ∀ g (a a' : w811617 n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end w357067

end
