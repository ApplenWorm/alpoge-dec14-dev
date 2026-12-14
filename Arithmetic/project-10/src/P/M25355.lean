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

def v775217 (b : w559729) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : w559729) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def w015331 (act : Prop) (b : w559729) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma w533516 {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := Fin.sum_univ_two f
lemma w825303 {K : Type} [AddCommMonoid K] (f : w559729 → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun b => (b (.inl false), b (.inl true), b (.inr ())),
    fun p => Sum.elim (fun c => cond c p.2.1 p.1) fun _ => p.2.2, fun b => by ext ((_ | _) | _) <;> rfl,
    fun _ => rfl⟩ _ _ fun b => by congr 1; ext ((_ | _) | _) <;> rfl

variable (ψ : Bool ⊕ Bool → w654877) (act : Prop)
def w541791 (s : w599270) : w654877 :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else v777704 (s = none)
def w698452 (b : w559729) : w654877 := v777704 (w015331 act b) * if act then ψ (v775217 b) else 1

variable {ψ act}
lemma w395466 {D i : ℕ} {p : w049791} {I : Prop}
    (h : w279396 D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    w279396 D i p (act → I) (w541791 ψ act) := by
  unfold w541791
  by_cases ha : act
  · simpa only [ha, ite_true, forall_true_left] using h
  · simpa only [ha, ite_false, false_imp_iff] using w279396.v125779 p

lemma w857964 (s : w599270) :
    w541791 ψ act s = ∑ b : w559729, v777704 (∀ c, b (.inl c) = v777704 (s = some c)) * w698452 ψ act b := by
  rw [w825303]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [w533516, w541791, w698452, w015331, valid, v775217, ha, funext_iff]

lemma w272757 {b : w559729} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : w698452 ψ act b = 0 := by
  have : ¬ w015331 act b := fun h => by
    by_cases ha : act
    · simpa [h1] using ((h.1 ha).1 h0).1
    · simp [h.2 ha] at h0
  simp [w698452, this]

lemma w743616 {b : w559729} (h : (v775217 b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold v775217 at h; split_ifs at h <;> simp_all

end
end w357961.v810778.v900361.v895175
