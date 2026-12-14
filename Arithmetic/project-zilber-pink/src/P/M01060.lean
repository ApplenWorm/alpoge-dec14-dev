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
  have h1 : w516496 (1 + s) fun y : ι ⊕ Unit → F => (-1 : w654877) * v777704 (p fun i => y (Sum.inl i)) :=
    (w516496.val (w843220.v910903 (Sum.inr ())) (w843220.v910903 (Sum.inr ())) (w843220.v910903 (Sum.inr ())) fun _ _ _ => -1).mul (w609473 h Sum.inl)
  refine w516496.mono (w481191 (B := Unit) (w242364 (w843220.v910903 (Sum.inr ())) (w051011 (s := 0)) h1)) (by simp; omega) fun x => ?_
  rw [w932680]
  by_cases hp : p x <;> simp [v777704, hp]

lemma w911628 [Fintype J] (f : J → w654877) :
    ∑ e : J → F, v777704 (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * v777704 (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  refine (Fintype.sum_of_injective (fun j k => (v777704 (k = j) : F)) (fun j j' e => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · simpa [v777704] using congrFun e j
  · by_contra h0
    obtain ⟨h1, h2⟩ : (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) ∧ ¬ ∀ j, e j = 0 :=
      w703454 (K := w654877) (by rw [w935483]; exact left_ne_zero_of_mul h0)
    obtain ⟨j, hj⟩ := not_forall.mp h2
    have hj1 : e j = 1 := (w506225 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    by_cases hk : k = j
    · simp [v777704, hk, hj1]
    · simp [v777704, hk, h1 (j, k) (Ne.symm hk) hj1]
  · rw [Finset.prod_eq_single j (fun k _ hk => by simp [v777704, hk]) (by simp)]
    simp [v777704]

lemma w398714 [Fintype J] {Φ : J → (ι → F) → w654877} (h : ∀ j, w516496 s (Φ j)) :
    w516496 (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have hp : w516496 (Fintype.card (J × J) * 1) fun y : ι ⊕ J → F =>
      v777704 (∀ q : J × J, q.1 ≠ q.2 → y (Sum.inr q.1) = 1 → y (Sum.inr q.2) = 0) :=
    w624417 fun q => w722664 (w843220.v910903 (Sum.inr q.1)) (w843220.v910903 (Sum.inr q.2)) (w843220.v910903 (Sum.inr q.2))
      fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0
  have hz : w516496 (10 * (Fintype.card J * 1) + 11) fun y : ι ⊕ J → F => v777704 (¬ ∀ j, y (Sum.inr j) = 0) :=
    w678092 (w624417 fun j => w722664 (w843220.v910903 (Sum.inr j)) (w843220.v910903 (Sum.inr j)) (w843220.v910903 (Sum.inr j)) fun a _ _ => a = 0)
  have hq : w516496 (Fintype.card J * (10 * s)) fun y : ι ⊕ J → F =>
      ∏ j, if y (Sum.inr j) = 1 then Φ j (fun i => y (Sum.inl i)) else 1 :=
    w613196 fun j => w528417 _ _ _ _ (w843220.v910903 (Sum.inr j)) (w609473 (h j) Sum.inl)
  refine w516496.mono (w481191 (B := J) ((hp.mul hz).mul hq)) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod]; ring
  · exact w911628 (J := J) fun j => Φ j x

def w892023 (D i s : ℕ) (Φ : (ι → F) → w654877) : Prop :=
  w516496 s Φ ∧ ∀ y, w988864 i (i + 1) (Φ y) ∧ w225675 D (Φ y) ≤ 2 ^ (2 * s)

omit [Val] in
private lemma w269114 {κ : Type} [Fintype κ] {f : κ → w654877} {a c : ℕ} (h : ∀ k, w225675 D (f k) ≤ 2 ^ c)
    (ha : Fintype.card κ ≤ 2 ^ a) : w225675 D (∑ k, f k) ≤ 2 ^ (a + c) := by
  refine (w645316 _ _).trans ((sum_le_card_nsmul _ _ _ fun k _ => h k).trans ?_)
  rw [nsmul_eq_mul, card_univ, pow_add]
  gcongr
  exact_mod_cast ha

namespace w892023
lemma mono (h : w892023 D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : w892023 D i s' Ψ := by
  refine ⟨w516496.mono h.1 hs e, fun y => ?_⟩
  rw [← e]
  exact ⟨(h.2 y).1, (h.2 y).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩
lemma v017853 {p : (ι → F) → Prop} (h : w516496 s fun x => v777704 (p x)) : w892023 D i s fun x => v777704 (p x) := by
  refine ⟨h, fun y => ⟨?_, (w345654 _).trans (one_le_pow₀ one_le_two)⟩⟩
  show w988864 i (i + 1) (v777704 (p y))
  by_cases hp : p y
  · rw [w147641 hp]; simpa using w988864.v456241 (lo := i) (hi := i + 1) 1
  · rw [w689352 hp]; exact w988864.v665726
lemma comp {κ : Type} (h : w892023 D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, w843220 fun x => g x j) :
    w892023 D i s fun x => Φ (g x) :=
  ⟨h.1.comp hg, fun x => h.2 (g x)⟩
lemma mul (h : w892023 D i s Φ) (h' : w892023 D i s' Ψ) : w892023 D i (s + s') fun x => Φ x * Ψ x := by
  refine ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, ?_⟩⟩
  calc w225675 D (Φ y * Ψ y) ≤ w225675 D (Φ y) * w225675 D (Ψ y) := w162205
    _ ≤ 2 ^ (2 * s) * 2 ^ (2 * s') := mul_le_mul (h.2 y).2 (h'.2 y).2 (w603083 _ _) (by positivity)
    _ = 2 ^ (2 * (s + s')) := by rw [mul_add, pow_add]
lemma v078602 [Fintype B] {Φ : (ι ⊕ B → F) → w654877} (h : w892023 D i s Φ) :
    w892023 D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  refine ⟨w481191 h.1, fun y => ⟨w988864.v078602 fun b _ => (h.2 _).1, ?_⟩⟩
  refine (w269114 (a := Fintype.card B) (fun b => (h.2 _).2) (by simp)).trans
    (pow_le_pow_right₀ one_le_two (by omega))
lemma v678372 [Fintype J] {Φ : J → (ι → F) → w654877} (h : ∀ j, w892023 D i s (Φ j)) :
    w892023 D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨w398714 fun j => (h j).1, fun y => ⟨w988864.v078602 fun j _ => ((h j).2 y).1, ?_⟩⟩
  rcases Nat.eq_zero_or_pos (Fintype.card J) with w513829 | w513829
  · have := Fintype.card_eq_zero_iff.mp w513829
    simp
  refine (w269114 (a := Fintype.card J) (fun j => ((h j).2 y).2) Nat.lt_two_pow_self.le).trans
    (pow_le_pow_right₀ one_le_two (by nlinarith))
end w892023

end
end w357961.v810778.w617791
