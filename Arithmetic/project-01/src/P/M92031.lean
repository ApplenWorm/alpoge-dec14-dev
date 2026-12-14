import P.M19314
import P.M53693

namespace w892023

open w217432 w239205 w123946 w242173.K Matrix
open v790910 NumberField Height

structure Lw {n : Type} [Fintype n] [DecidableEq n] {M : w870640} (E : ℚ → w340002) (θ : w811617 n → w340002)
    (Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w123946.w829584 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, w140551 E θ g.1 N U ∧ ∀ a : w811617 n, N • a ∈ w123946.w829584 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset w340002, ∀ g : v419327 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure v463352 {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → w811617 n →ₗ[ℚ] w811617 n') (N : ℕ) : Prop where
  lin : ∀ i, w270328 Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, w419095 (φ i a) (φ i b) = w419095 a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ w123946.w829584 n, N • φ i a ∈ w123946.w829584 n'

variable {k M : w870640} {e : w340002 →+* ℂ} {E : ℚ → w340002}
end w892023
