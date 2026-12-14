module
public import P.M68084
public import P.M77897

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w904143

section Lattice
variable {L : Type*} [w694147 L]

theorem w982359 {n n' z z' : w560912 L} (hn : w560912.w880964 n n') (hz : w560912.w880964 z z') (k : w560912.w746031 n n' z)
    (k' : w560912.w746031 n n' z') : w560912.w746031 z z' n ∧ w560912.w746031 z z' n' := by
  rw [w560912.w880964.w584887 hn] at k k'
  rw [w560912.w880964.w584887 hz, w560912.w880964.w584887 hz]
  constructor <;> linarith [w560912.w880964.w572674 hz n, w560912.w880964.w572674 hz n', w044525 n z, w044525 n z', w044525 n' z, w044525 n' z']

theorem w631734 {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  subst h
  linarith [w919496.w391512 A B, w694147.w919790 (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : w143928 K} {M : w322504.{0} K}

variable [Infinite K]

theorem w749819 (x : w775528 Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ w775528.w220534 Λ S) ≤ val (x ⊓ w775528.w220534 Λ A) + val (x ⊓ w775528.w220534 Λ B) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  exact le_of_tendsto_of_tendsto' (w775528.v691101 x _) ((w775528.v691101 x _).add (w775528.v691101 x _)) h

namespace w746866
variable {j : ℕ} {s : OnePoint K} {c : v174840 M} {F F' : w775528 Λ M →o M.Sub Unit} (hF : w746866 j s c F)
include hF

theorem w910729 (x : w775528 Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (w500368 : w560912.w911999 c.z c.z' A) (w044747 : w560912.w911999 c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ w775528.w220534 Λ S) = F (x ⊓ w775528.w220534 Λ A) ⊔ F (x ⊓ w775528.w220534 Λ B) := by
  have up : ∀ {T : M.Sub Unit}, T ≤ S → F (x ⊓ w775528.w220534 Λ T) ≤ F (x ⊓ w775528.w220534 Λ S) := fun {T} hT => by
    have hc : w775528.w220534 Λ T ≤ w775528.w220534 Λ S := by rw [← inf_eq_left.2 hT, w775528.w932484]; exact inf_le_right
    exact F.monotone (inf_le_inf_left _ hc)
  have hP := hF.w647161 w500368 (x := x ⊓ w775528.w220534 Λ A) inf_le_right
  have hQ := hF.w647161 w044747 (x := x ⊓ w775528.w220534 Λ B) inf_le_right
  have bot := (hAB.mono hP hQ).eq_bot
  refine (w919496.w088851 (sup_le (up hA) (up hB)) ?_).symm
  have mod := w919496.w391512 (F (x ⊓ w775528.w220534 Λ A)) (F (x ⊓ w775528.w220534 Λ B))
  rw [bot, w694147.val_bot, hF.val, hF.val] at mod
  linarith [hF.val (x ⊓ w775528.w220534 Λ S), w749819 x fun t => w631734 (h t)]

theorem w329587 {n n' : M.F} (hn : w560912.w880964 n n') (hz : w560912.w746031 n n' c.z) (hz' : w560912.w746031 n n' c.z')
    {x : w775528 Λ M} (hx : ∀ t, w560912.w911999 n n' (x.1 t)) : w560912.w911999 n n' (F x) := by
  have hk := w982359 hn c.w224517 hz hz'
  refine (w560912.w880964.w023243 hn (F x)).2 fun a ha => ?_
  have e := hF.w910729 x le_top le_top (w560912.w880964.v538817 hn ha).disjoint (hk.1 a) (hk.2 (-a)) fun t => by
    rw [inf_top_eq]; exact (w560912.w880964.w023243 hn _).1 (hx t) a ha
  rw [w775528.w070763, inf_top_eq] at e
  have part : ∀ {T : M.Sub Unit}, w560912.w911999 c.z c.z' T → F (x ⊓ w775528.w220534 Λ T) ≤ F x ⊓ T := fun hT =>
    le_inf (F.monotone inf_le_left) (hF.w647161 hT inf_le_right)
  exact le_antisymm (e.le.trans (sup_le_sup (part (hk.1 a)) (part (hk.2 (-a))))) (sup_le inf_le_left inf_le_left)

end w746866

end w904492.w904143
end w357961
