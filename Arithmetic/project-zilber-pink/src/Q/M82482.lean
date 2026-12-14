module
public import Q.M17382

@[expose] public section

set_option linter.unusedSectionVars false
namespace Comp
open Finset Classical
open W (F)

variable {T s s' : ℕ} {Var : Type}

noncomputable def w687516 (n k : ℕ) : Fin n → F := Function.invFun w733006 k
lemma w042790 {n k} (h : k < 2 ^ n) : w733006 (w687516 n k) = k :=
  Function.invFun_eq
    ⟨finFunctionFinEquiv.symm ⟨k, h⟩, congrArg Fin.val (Equiv.apply_symm_apply _ _)⟩

variable {l : ℕ} {K : Type}

lemma w674535 {q j : ℕ} (S : Finset ℕ) (hS : ∀ a ∈ S, ∀ c ∈ S, ∀ b, a ≤ b → b ≤ c → b ∈ S) :
    #{p ∈ S | p % q = j} * q ≤ #S + q := by
  rcases S.eq_empty_or_nonempty with rfl | w713276
  · simp
  set M := S.max' w713276
  calc #{p ∈ S | p % q = j} * q = #({p ∈ S | p % q = j} ×ˢ range q) := by simp
    _ ≤ #(S ∪ Ioo M (M + q)) := card_le_card_of_injOn (fun x => x.1 + x.2) ?_ ?_
    _ ≤ #S + q := (card_union_le _ _).trans (by rw [Nat.card_Ioo]; omega)
  · rintro ⟨p, r⟩ hx
    simp at hx ⊢
    by_cases h : p + r ≤ M
    · exact .inl (hS p hx.1.1 M (max'_mem S w713276) _ (by omega) h)
    · have := le_max' S p hx.1.1
      omega
  · rintro ⟨p, r⟩ hx ⟨p', r'⟩ hx' (he : p + r = p' + r')
    simp at hx hx'
    have h := Nat.ModEq.add_left_cancel (hx.1.2.trans hx'.1.2.symm) (by rw [he])
    rw [Nat.ModEq, Nat.mod_eq_of_lt hx.2, Nat.mod_eq_of_lt hx'.2] at h
    exact Prod.ext (by omega) h

end Comp
