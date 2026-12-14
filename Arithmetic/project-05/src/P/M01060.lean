module

public import P.M88508

@[expose] public section

namespace w357961.v810778.w617791
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → w654877}

omit [Val] in
lemma w932680 (f : (Unit → F) → w654877) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma w678092 {p : (ι → F) → Prop} (h : w516496 s fun x => v777704 (p x)) : w516496 (10 * s + 11) fun x => v777704 (¬ p x) := by
  have v : w843220 fun x : ι ⊕ Unit → F => x (.inr ()) := .v910903 _
  refine (w481191 (w242364 v (w051011 (s := 0)) ((w516496.val v v v fun _ _ _ => -1).mul (w609473 h .inl)))).mono
    (by simp; omega) fun x => ?_
  rw [w932680]
  by_cases q : p x <;> simp [q]

lemma w911628 [Fintype J] (f : J → w654877) :
    ∑ e : J → F, v777704 (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * v777704 (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  have one : ∀ p : Prop, (v777704 p : F) = 1 ↔ p := fun p => by by_cases q : p <;> simp [q]
  refine (Fintype.sum_of_injective (fun j k => (v777704 (k = j) : F)) (fun j j' h => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · exact (one _).1 ((congrFun h j).symm.trans (w147641 rfl))
  · by_contra w713276
    have h1 := w703454 (left_ne_zero_of_mul (left_ne_zero_of_mul w713276))
    obtain ⟨j, hj⟩ := not_forall.1 (w703454 (right_ne_zero_of_mul (left_ne_zero_of_mul w713276)))
    have hj := (w506225 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    beta_reduce
    by_cases q : k = j
    · rw [w147641 q, q, hj]
    · rw [w689352 q, h1 (j, k) (Ne.symm q) hj]
  · rw [w147641, w147641, one_mul, one_mul]
    · simp only [one, prod_ite_eq', mem_univ, ite_true]
    · exact fun h => one_ne_zero ((w147641 rfl).symm.trans (h j))
    · exact fun q h1 h2 => w689352 fun h3 => h1 (((one _).1 h2).trans h3.symm)

lemma w398714 [Fintype J] {Φ : J → (ι → F) → w654877} (h : ∀ j, w516496 s (Φ j)) :
    w516496 (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have v : ∀ j, w843220 fun x : ι ⊕ J → F => x (.inr j) := fun j => .v910903 _
  refine (w481191 (((w624417 fun q : J × J => w722664 (v q.1) (v q.2) (v q.2) fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0).mul
    (w678092 (w624417 fun j => w722664 (v j) (v j) (v j) fun a _ _ => a = 0))).mul
    (w613196 fun j => w528417 _ _ _ _ (v j) (w609473 (h j) .inl)))).mono (le_of_eq (by simp; ring)) fun x => ?_
  exact w911628 fun j => Φ j x

def w892023 (D i s : ℕ) (Φ : (ι → F) → w654877) : Prop :=
  w516496 s Φ ∧ ∀ y, w988864 i (i + 1) (Φ y) ∧ w225675 D (Φ y) ≤ 2 ^ (2 * s)

namespace w892023
lemma mono (h : w892023 D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : w892023 D i s' Ψ :=
  ⟨h.1.mono hs e, fun y => e y ▸ ⟨(h.2 y).1, (h.2 y).2.trans (by gcongr; norm_num)⟩⟩
lemma v017853 {p : (ι → F) → Prop} (h : w516496 s fun x => v777704 (p x)) : w892023 D i s fun x => v777704 (p x) :=
  ⟨h, fun _ => ⟨(w849728.v777704 _).f670928, (w345654 _).trans (one_le_pow₀ one_le_two)⟩⟩
lemma comp {κ : Type} (h : w892023 D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, w843220 fun x => g x j) :
    w892023 D i s fun x => Φ (g x) := ⟨h.1.comp hg, fun _ => h.2 _⟩
lemma mul (h : w892023 D i s Φ) (h' : w892023 D i s' Ψ) : w892023 D i (s + s') fun x => Φ x * Ψ x :=
  ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, w162205.trans (by
    rw [mul_add, pow_add]
    exact mul_le_mul (h.2 y).2 (h'.2 y).2 (w603083 ..) (by positivity))⟩⟩
omit [Val] in
private lemma w455268 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {f : J → w654877} (h : ∀ j, w225675 D (f j) ≤ 2 ^ s)
    (hs : n + s ≤ s') : w225675 D (∑ j, f j) ≤ 2 ^ s' :=
  calc w225675 D (∑ j, f j) ≤ card J * 2 ^ s := (w645316 ..).trans
        ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp))
    _ ≤ 2 ^ n * 2 ^ s := by gcongr; exact_mod_cast hn
    _ ≤ 2 ^ s' := by rw [← pow_add]; gcongr; norm_num
lemma v078602 [Fintype B] {Φ : (ι ⊕ B → F) → w654877} (h : w892023 D i s Φ) :
    w892023 D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) :=
  ⟨h.1.v078602, fun _ => ⟨w988864.v078602 fun _ _ => (h.2 _).1,
    w455268 (n := card B) (by simp) (fun _ => (h.2 _).2) (by omega)⟩⟩
lemma v678372 [Fintype J] {Φ : J → (ι → F) → w654877} (h : ∀ j, w892023 D i s (Φ j)) :
    w892023 D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨w398714 fun j => (h j).1, fun _ => ⟨w988864.v078602 fun j _ => ((h j).2 _).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with q | q
  · simp
  · exact w455268 (n := card J) Nat.lt_two_pow_self.le (fun j => ((h j).2 _).2)
      (by nlinarith [Fintype.card_pos (α := J)])
end w892023

end
end w357961.v810778.w617791
