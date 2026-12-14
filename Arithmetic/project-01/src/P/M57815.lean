import P.M97261
import P.M80337
import P.M03451
import Mathlib

open Module
namespace w357067.w094256

structure v574918 {V : Type} [AddCommGroup V] (L : AddSubgroup V) : Prop where
  fg : L.FG
  full : ∀ a, ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ L

end w357067.w094256
