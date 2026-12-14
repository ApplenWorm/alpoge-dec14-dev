module

public import P.M69513

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem w870678 [∀ v, DecidableEq (X v)] {A : Type} [Fintype A] [DecidableEq A] (u q : V)
    (h : u ≠ q) (a₀ : A) : ∃ B : ∀ v, X v × A → (X v × A) × A → Bool,
      (∀ v, v ≠ u → v ≠ q → ∀ a b, B v a b = decide (b = ((a.1, a₀), a₀))) ∧
      ∀ G : A → (∀ v, X v) → ℚ,
        w795022 q G =
          w488702 (fun v a b => if B v a b then 1 else 0) (w595371 (w795022 u G) (w472680 (A := A) {u, q})) := by
  refine ⟨fun v a b => decide (b.1.1 = a.1 ∧
    if v = u then b.1.2 = b.2 else b.1.2 = a₀ ∧ b.2 = if v = q then a.2 else a₀), ?_, fun G => ?_⟩
  · intro v hu hq a b
    simp [hu, hq, Prod.ext_iff, and_assoc]
  funext x
  rw [w350740 _ _ x fun v =>
    (((x v).1, if v = u then (x q).2 else a₀), if v = u ∨ v = q then (x q).2 else a₀)]
  · rw [Finset.prod_eq_one fun v _ => by
      by_cases v = u <;> by_cases v = q <;> subst_vars <;> simp_all]
    simp [w595371, w795022, w472680]
  intro y hB hT
  have w708448 : (y u).2 = (y q).2 := by
    by_contra w713276
    exact right_ne_zero_of_mul hT (by simp [w472680, w713276])
  have := hB q
  simp [h.symm] at this
  funext v
  have := hB v
  clear hB hT
  by_cases v = u <;> by_cases v = q <;> subst_vars <;> simp_all [Prod.ext_iff]

end w357961
