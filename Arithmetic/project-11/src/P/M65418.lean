module

public import P.M32581

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
attribute [local instance] Val.v509967
variable {ι : Type} {l w091031 : ℕ}

lemma w412800 (sh : Fin l → ι) (u : v188849 l → ι) :
    w523590 (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) fun x p => x (u (p + fun i => x (sh i))) := by
  have w497969 := w807754 (ι := ι ⊕ v188849 l) (σ := l + 1) (J := v188849 l) (K1 := Fin l) (K2 := Unit)
    (by simp [pow_succ]; omega) (fun p i => (w843220.v910903 (Sum.inl (sh i))).map (p i + ·))
    (fun p _ => w843220.v910903 (.inr p)) fun p _ => w843220.v910903 (.inl (u p))
  refine w497969.mono (by simp) fun x => w279204 ?_
  simp only [funext_iff, forall_const]
  rfl

lemma w931937 (w243276 : Fin w091031 → ι) (c : Fin w091031 → F) :
    w523590 (5 * w091031 + 1) fun x (_ : Unit) => v777704 ((fun i => x (w243276 i)) = c) := by
  have cmp := v810778.w285766.w452360 w091031 (ι := ι ⊕ Unit) (a := fun x i => x (.inl (w243276 i)) - c i) (b := fun _ => 0)
    (fun i => (w843220.v910903 (Sum.inl (w243276 i))).map (· - c i)) (fun _ => w843220.const _) (w843220.const 1) (w843220.v910903 (.inr ()))
  refine w987486 cmp fun x => w279204 ?_
  have zero : w733006 (0 : Fin w091031 → F) = 0 := by simp [w410035]
  have gate : w733006 (fun i => x (.inl (w243276 i)) - c i) = w733006 (0 : Fin w091031 → F) ↔ (fun i => x (.inl (w243276 i))) = c := by
    simp only [w323031.eq_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
  rw [gate, zero]
  simp [funext_iff, w381184, Unique.forall_iff]

end
end w357961.v810778
