module

public import P.M60074
import P.M77173

@[expose] public section

namespace w357961.v810778.w877358
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {J : Type} [Fintype J] {n : ℕ}

def w328781 {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma w178139 {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, w328781 e fun s => c (σ c s)) ∧
      w516496 (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F =>
        v777704 (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  let w983981 := (Fintype.equivFin C).symm
  let f := fun (c : J → C → F) (p : Fin (n + 1)) => w733006 fun i => c (e.symm p) (w983981 i)
  obtain ⟨L, r, h1, h2, h3⟩ := w678079 (n := n) w983981 hn
  refine ⟨fun c => e.trans ((Tuple.sort (f c)).trans e.symm), fun c s s' s'' l l' k => ?_, ?_⟩
  · have m := Tuple.monotone_sort (f c)
    have k' : f c (Tuple.sort (f c) (e s)) = f c (Tuple.sort (f c) (e s'')) :=
      congrArg (fun r : C → F => w733006 fun i => r (w983981 i)) k
    have := w323031 (le_antisymm ((m l').trans k'.ge) (m l))
    exact funext (w983981.surjective.forall.2 (congrFun this))
  have h4 := w043679 (J := Bool × Fin (n + 1)) (w613442 := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1) (b := 8 * (T + 1))
    (by simp) (by rw [pow_succ]; omega) (by simp; omega)
  have h5 : w516496 _ (w105355 (n := n + 1) w983981) := w987486 (w481191 (h2.mul (h4.comp h1))) h3
  refine (w609473 h5 fun y => (y.1, e.symm y.2.1, y.2.2)).mono ?_ fun x => w279204 ?_
  · have a1 : (T + 1 + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by gcongr; omega
    have a2 : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by simp) _
    have a3 : n * (5 * (card C + T) + 3) ≤ (n + 1) * (13 * (T + 1) ^ 3) := by gcongr <;> omega
    have w560602 : (n + 1) * T ≤ (n + 1) * (T + 1) ^ 3 := by gcongr; omega
    have w531508 := Nat.mul_le_mul_left (2 * (n + 1) * (8 * (T + 1))) a1
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((n + 1) * (T + 1) ^ 3)]
  · simp only [e.symm.surjective.forall, Equiv.trans_apply, Equiv.apply_symm_apply, f]

variable {J' Kv : Type} {b s s' : ℕ} {w767388 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma w782183.v144756 [Nonempty J] (h : w782183 Kv s w767388 φ) (k : J → Option (Fin b) → F) :
    w325772 Kv s (w767388 k) (φ k) :=
  w516496.comp h (g := fun x => Sum.elim x fun p => k p.1 p.2) (by rintro (_ | _); exacts [w843220.v910903 _, w843220.const _])

lemma w782183.sorted (h : w782183 Kv s w767388 φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : w516496 s' fun x : Bool × J × Option (Fin b) → F =>
      v777704 (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    w325772 Kv (card J * (b + 1) + (s' + s)) (fun c => w767388 (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  have n1 := h'.comp (g := fun (y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F) i =>
    y (cond i.1 (.inr i.2) (.inl (.inl i.2.1, .inl i.2.2)))) fun _ => w843220.v910903 _
  refine w550935 (w243959 (w782360 n1 h) (fun x i => x (.inl (σ (fun a t => x (.inl a, .inl t)) i.1), .inl i.2))
    fun x u => ?_) (by simp)
  simp only [Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun H => funext fun i => H i.1 i.2, fun H _ _ => congrFun H _⟩).trans (and_congr_right ?_)
  rintro rfl
  rfl

end
end w357961.v810778.w877358
