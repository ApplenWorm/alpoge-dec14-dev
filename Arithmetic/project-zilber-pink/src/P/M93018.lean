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
  classical
  let w983981 : Fin (card C) → C := (Fintype.equivFin C).symm
  let key : (J → C → F) → Fin (n + 1) → ℕ := fun c q => w733006 fun i => c (e.symm q) (w983981 i)
  refine ⟨fun c => (e.trans (Tuple.sort (key c))).trans e.symm, fun c => ?_, ?_⟩
  · intro s s' s'' h1 h2 h3
    simp only [Equiv.trans_apply] at h3 ⊢
    have hm := Tuple.monotone_sort (key c)
    have a1 := hm h1
    have a2 := hm h2
    simp only [Function.comp_apply] at a1 a2
    have a3 : key c (Tuple.sort (key c) (e s)) = key c (Tuple.sort (key c) (e s'')) := by
      simp only [key, h3]
    have w560602 : key c (Tuple.sort (key c) (e s')) = key c (Tuple.sort (key c) (e s)) := by
      have w747348 : key c (Tuple.sort (key c) (e s)) ≤ key c (Tuple.sort (key c) (e s')) := a1
      have w583709 : key c (Tuple.sort (key c) (e s')) ≤ key c (Tuple.sort (key c) (e s'')) := a2
      omega
    have := w323031 w560602
    funext t
    simpa [w983981] using congrFun this (Fintype.equivFin C t)
  · obtain ⟨L, r, hr, hL, hS⟩ := w678079 (τ := T) w983981 hn
    have hP := w043679 (J := Bool × Fin (n + 1)) (w613442 := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1)
      (b := 8 * (T + 1)) (by simp) (by rw [pow_succ]; omega) (by simp; omega)
    have h1 := w609473 (w481191 (B := Fin (n + 1) × Fin T) (w516496.mul hL (w516496.comp hP hr)))
      fun q : Bool × Fin (n + 1) × C => (q.1, e.symm q.2.1, q.2.2)
    refine w516496.mono h1 ?_ fun x => ?_
    · simp only [Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_left n hC
      nlinarith [Nat.zero_le (n * T), Nat.zero_le (n * T * T), Nat.zero_le (n * T * T * T), Nat.zero_le (T * T * T)]
    · rw [← hS]
      unfold w105355
      congr 1
      apply propext
      constructor
      · intro H s t
        simpa using H (e s) t
      · intro H p t
        simpa using H (e.symm p) t

variable {J' Kv : Type} {b s s' : ℕ} {w767388 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma w782183.v144756 [Nonempty J] (h : w782183 Kv s w767388 φ) (k : J → Option (Fin b) → F) :
    w325772 Kv s (w767388 k) (φ k) := by
  obtain ⟨i⟩ : Nonempty ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv)) := ⟨(.inl (Classical.arbitrary J), .inl none)⟩
  unfold w782183 at h
  refine w516496.mono (w516496.comp h (g := fun x => Sum.elim x fun q => k q.1 q.2) ?_) le_rfl fun x => rfl
  rintro (j | q)
  · exact ⟨j, id, fun x => rfl⟩
  · exact ⟨i, fun _ => k q.1 q.2, fun x => rfl⟩

lemma w782183.sorted (h : w782183 Kv s w767388 φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : w516496 s' fun x : Bool × J × Option (Fin b) → F =>
      v777704 (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    w325772 Kv (card J * (b + 1) + (s' + s)) (fun c => w767388 (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  classical
  unfold w782183 at h
  unfold w325772
  have h1 : w516496 s' fun y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
      v777704 (∀ s t, y (.inr (s, t)) = y (.inl (.inl (σ (fun a t => y (.inl (.inl a, .inl t))) s), .inl t))) :=
    w609473 h' (fun
      | (true, s, t) => .inr (s, t)
      | (false, a, t) => .inl (.inl a, .inl t) :
      Bool × J × Option (Fin b) → (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b))
  have e : Fintype.card (J × Option (Fin b)) = card J * (b + 1) := by simp
  rw [← e]
  refine w243959 (w782360 h1 h)
    (fun x q => x (.inl (σ (fun a t => x (.inl a, .inl t)) q.1), .inl q.2)) fun x w128421 => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨H1, H2⟩
    obtain rfl : w128421 = fun q => x (.inl (σ (fun a t => x (.inl a, .inl t)) q.1), .inl q.2) :=
      funext fun q => H1 q.1 q.2
    exact ⟨rfl, H2⟩
  · rintro ⟨rfl, H2⟩
    exact ⟨fun _ _ => rfl, H2⟩

end
end w357961.v810778.w877358
