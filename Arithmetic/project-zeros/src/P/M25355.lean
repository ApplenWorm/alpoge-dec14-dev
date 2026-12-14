module
public import P.M61141

@[expose] public section

namespace w357961.v810778.v900361.v895175
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev w559729 := Bool ⊕ Unit → F

private def w522082 : F × F × F ≃ w559729 where
  toFun x := Sum.elim (fun c => cond c x.2.1 x.1) fun _ => x.2.2
  invFun b := (b (.inl false), b (.inl true), b (.inr ()))
  left_inv _ := rfl
  right_inv b := by
    funext c
    rcases c with (_ | _) | _ <;> rfl

def v775217 (b : w559729) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : w559729) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def w015331 (act : Prop) (b : w559729) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma w533516 {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := by
  exact Fin.sum_univ_two f
lemma w825303 {K : Type} [AddCommMonoid K] (f : w559729 → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  rw [← (w522082.sum_comp f)]
  simp only [Fintype.sum_prod_type]
  rfl

variable (ψ : Bool ⊕ Bool → w654877) (act : Prop)
def w541791 (s : w599270) : w654877 :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else v777704 (s = none)
def w698452 (b : w559729) : w654877 := v777704 (w015331 act b) * if act then ψ (v775217 b) else 1

variable {ψ act}
lemma w395466 {D i : ℕ} {p : w049791} {I : Prop}
    (h : w279396 D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    w279396 D i p (act → I) (w541791 ψ act) := by
  by_cases ha : act
  · have e : (act → I) = I := propext ⟨fun f => f ha, fun x _ => x⟩
    have g : w541791 ψ act = fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) := by
      funext s; simp [w541791, ha]
    rw [e, g]; exact h
  · have e : (act → I) = True := propext ⟨fun _ => trivial, fun _ x => absurd x ha⟩
    have g : w541791 ψ act = fun s => v777704 (s = none) := by
      funext s; simp [w541791, ha]
    rw [e, g]; exact w279396.v125779 p

lemma w857964 (s : w599270) :
    w541791 ψ act s = ∑ b : w559729, v777704 (∀ c, b (.inl c) = v777704 (s = some c)) * w698452 ψ act b := by
  rw [w825303]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [w533516, w541791, w698452, w015331, valid, v775217, v777704, ha, Bool.forall_bool, funext_iff, Sum.forall]

lemma w272757 {b : w559729} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : w698452 ψ act b = 0 := by
  have hn : ¬ w015331 act b := by
    rintro ⟨w573381, hz⟩
    by_cases ha : act
    · have h' := ((w573381 ha).1 h0).1
      rw [h1] at h' 
      exact one_ne_zero h'
    · have h' := congrFun (hz ha) (.inl false)
      rw [h0] at h'
      exact one_ne_zero h'
  simp [w698452, w689352 hn]

lemma w743616 {b : w559729} (h : (v775217 b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold v775217 at h
  split_ifs at h with h1 h2 <;> simp_all

end
end w357961.v810778.v900361.v895175
