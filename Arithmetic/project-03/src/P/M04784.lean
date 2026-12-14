import P.M19314

namespace w892023

open w217432 w239205 w123946 w242173.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def w380327 (Ω : Matrix n n ℂ) (L : AddSubgroup (w811617 n)) (F : V n → ℂ) : Prop :=
  w750543 Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ v159054 1 (v382633 b) F = ε • F

structure w294945 {M : w870640} (E : ℚ → w340002) (θ : w811617 n → w340002) (Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)) :
    Prop where
  w178655 : ∀ r, 2 ≤ r → w702885 r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, w140551 E θ g.1 N U ∧ ∀ a : w811617 n, N • a ∈ w829584 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset w340002, ∀ g : v419327 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  w420516 : ∃ m, ∀ g : v419327 M, w788031 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  w040329 : ∀ e : w340002 →+* ℂ, ∃ Ω F, w421579 Ω ∧ w380327 Ω (w829584 n) F ∧ ∀ N : ℕ, N ≠ 0 → ∃ U : w811617 n →ₗ[ℚ] w811617 n,
    (∀ l ∈ w829584 n, U l ∈ w829584 n) ∧ ∀ a, N • a ∈ w829584 n → e (θ a) = F (v382633 (U a)) ∧
      ∀ b, N • b ∈ w829584 n → e (E (w419095 a b)) = ex (w419095 (U a) (U b))

structure w558391 (e : w340002 →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ → w340002) (θ : w811617 n → w340002) : Prop where
  sg : w421579 Ω
  ex : ∀ t, e (E t) = ex t
  w456816 : ∀ a, w385834 Ω (v382633 a) = c * e (θ a)

end w892023
