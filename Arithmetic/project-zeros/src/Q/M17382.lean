module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Count
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Q.M04127
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic

@[expose] public section

set_option linter.unusedSectionVars false
namespace Comp
open Finset Classical
open W (F)

noncomputable def v777704 (p : Prop) : F := if p then 1 else 0
lemma w077934 (a : F) : v777704 (a = 1) = a := by
  unfold v777704
  split_ifs with h
  · exact h.symm
  · fin_cases a
    · rfl
    · exact (h rfl).elim

def w843220 {ι : Type} (f : (ι → F) → F) : Prop := ∃ i φ, ∀ x, f x = (φ : F → F) (x i)

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → F}
lemma w843220.v910903 (i : ι) : w843220 fun x => x i := ⟨i, id, fun _ => rfl⟩
lemma w843220.const [Nonempty ι] (c : F) : w843220 fun _ : ι → F => c :=
  ⟨Classical.arbitrary ι, fun _ => c, fun _ => rfl⟩
lemma w843220.map (h : w843220 Φ) (ψ : F → F) : w843220 fun x => ψ (Φ x) :=
  let ⟨i, φ, e⟩ := h; ⟨i, ψ ∘ φ, fun x => congrArg ψ (e x)⟩
lemma w843220.w876644 (h : w843220 Φ) (r : ι → κ) : w843220 fun x : κ → F => Φ fun i => x (r i) :=
  let ⟨i, φ, e⟩ := h; ⟨r i, φ, fun _ => e _⟩
lemma w843220.v740925 {p : Prop} {dp : Decidable p} {f : p → (ι → F) → F}
    {g : ¬ p → (ι → F) → F} (hf : ∀ h, w843220 (f h))
    (hg : ∀ h, w843220 (g h)) : w843220 fun x => if h : p then f h x else g h x := by
  by_cases hp : p
  · simpa only [dif_pos hp] using hf hp
  · simpa only [dif_neg hp] using hg hp

def w733006 {n : ℕ} (a : Fin n → F) : ℕ := finFunctionFinEquiv (m := 2) a
lemma w513146 {n} (a : Fin n → F) : w733006 a < 2 ^ n := Fin.isLt _
lemma w410035 {n} (a : Fin n → F) : w733006 a = ∑ i, (a i).val * 2 ^ (i : ℕ) := rfl
lemma w323031 {n} : Function.Injective (w733006 (n := n)) :=
  fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

end Comp
