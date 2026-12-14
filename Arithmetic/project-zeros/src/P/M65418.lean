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
    w523590 (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2)
      fun x p => x (u (p + fun i => x (sh i))) := by
  unfold w523590
  refine (w807754 (ι := ι ⊕ v188849 l) (J := v188849 l) (K1 := Fin l) (K2 := Unit) (σ := l + 1)
    (a := fun x j k => j k + x (.inl (sh k))) (o := fun x j _ => x (.inr j))
    (g := fun x v _ => x (.inl (u v))) (by simp [pow_succ, mul_two])
    (fun j k => (w843220.v910903 _).map (j k + ·)) (fun _ _ => w843220.v910903 _) (fun _ _ => w843220.v910903 _)).mono
    (by simp) fun x => w279204 ?_
  (simp only [funext_iff, forall_const]) <;> exact Iff.rfl

lemma w931937 (w243276 : Fin w091031 → ι) (c : Fin w091031 → F) :
    w523590 (5 * w091031 + 1) fun x (_ : Unit) => v777704 ((fun i => x (w243276 i)) = c) := by
  unfold w523590
  have h2 : ∀ a b : F, a + b = 0 ↔ a = b := by decide
  refine (w285766.w452360 w091031 (ι := ι ⊕ Unit) (a := fun x i => x (.inl (w243276 i)) + c i)
    (b := fun _ _ => 0) (fun i => (w843220.v910903 _).map (· + c i)) (fun _ => w843220.const 0) (w843220.const 1)
    (w843220.v910903 (.inr ()))).mono
    le_rfl fun x => w279204 ?_
  beta_reduce
  rw [funext_iff, Unique.forall_iff, w381184, w323031.eq_iff]
  simp [w410035, funext_iff, h2]

end
end w357961.v810778
