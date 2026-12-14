module

public import P.M56815
import P.M45057
import P.M93906

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v746865
variable {A : v746865} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w332342.v239660 {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ}
    {X X' y y'} (h' : A.w332342 κ (flat S) a' c' X' y') (h : A.w332342 ι (w771921 S) a c X y) :
    ∃ X'', X' + A.w752167 (w179921 ι κ) S + X ≤ X'' ∧
      A.w332342 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') :=
  w959719.v239660 h' S rfl h
theorem w332342.w986273 (S : A.M.Sub ι) (α : ℝ) :
    ∃ X, A.w332342 ι S (fun _ => α) 0 X (α * w322504.w553964 S) :=
  w959719.w986273 α _ ι rfl S
theorem w332342.v388986 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {S' : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.w332342 (κ ⊕ μ) (w550236 (w373349 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.w752167 g S ≤ X' ∧ y - w522081 g ≤ y' ∧
      A.w332342 ((ι ⊕ κ) ⊕ μ) (w550236 (w550236 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' :=
  w959719.v388986 hg hab h
end v746865
end w357961
