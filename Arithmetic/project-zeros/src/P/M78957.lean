module
public import P.M88508

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def w431144 (D j s : ℕ) (f : (ι → w689164 l) → w654877) : Prop :=
  w101355 s f ∧ ∀ a, w988864 j (j + 1) (f a) ∧ w225675 D (f a) ≤ 2 ^ (2 * s)

def w343862 (g : (ι → w689164 l) → w689164 l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma w343862.v910903 (i : ι) : w343862 fun x : ι → w689164 l => x i :=
  ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma w343862.opt (o : Option κ) (r : κ → ι) : w343862 fun x : ι → w689164 l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

private lemma w918374 {D s : ℕ} {J : Type} [Fintype J] {f : J → w654877} (h : ∀ c, w225675 D (f c) ≤ 2 ^ (2 * s)) :
    w225675 D (∏ c, f c) ≤ 2 ^ (2 * (card J * s)) :=
  (w493967 _ _).trans <| (prod_le_prod₀ (fun c _ => w603083 _ _) fun c _ => h c).trans <| by
    rw [prod_const, card_univ, ← pow_mul]; ring_nf; rfl

private lemma w269114 {D k m : ℕ} {B : Type} [Fintype B] {f : B → w654877} (hc : card B ≤ 2 ^ k)
    (h : ∀ b, w225675 D (f b) ≤ 2 ^ m) : w225675 D (∑ b, f b) ≤ 2 ^ (k + m) :=
  (w645316 _ _).trans <| (sum_le_card_nsmul _ _ _ fun b _ => h b).trans <| by
    rw [nsmul_eq_mul, card_univ, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma w384355 {J : Type} [Fintype J] {Φ : J → (ι → F) → w654877} (h : ∀ c, w516496 s (Φ c)) :
    w516496 (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have hg : ∀ c, w516496 (10 * s) fun z : ι ⊕ J → F => if z (.inr c) = 1 then Φ c (fun i => z (.inl i)) else 1 :=
    fun c => w528417 _ _ _ _ ⟨.inr c, id, fun _ => rfl⟩ (w609473 (h c) Sum.inl)
  have hb := w609473 (w322075 J fun b => v777704 (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  refine w987486 (w481191 (hb.mul (w613196 hg))) fun x => Fintype.sum_of_injective (fun c => Pi.single c 1)
    (fun c c' e => by_contra fun hc => by simpa [Pi.single_apply, Ne.symm hc] using congrFun e c') _ _ (fun b hb => ?_) fun c => ?_
  · rw [w689352 fun ⟨c, e⟩ => hb ⟨c, e.symm⟩, zero_mul]
  · rw [w147641 ⟨c, rfl⟩, one_mul, prod_eq_single c (fun c' _ hc => by simp [hc]) (by simp)]
    simp

namespace w431144
variable {f g : (ι → w689164 l) → w654877}

lemma mono (h : w431144 D j s f) (hs : s ≤ s') : w431144 D j s' f :=
  ⟨w550935 h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : w431144 D j s f) (e : ∀ a, g a = f a) : w431144 D j s g :=
  ⟨w987486 h.1 fun _ => e _, fun a => e a ▸ h.2 a⟩

lemma comp [Nonempty κ] (h : w431144 D j s f) {t : (κ → w689164 l) → ι → w689164 l} (ht : ∀ i, w343862 (t · i)) :
    w431144 D j s fun x => f (t x) := by
  refine ⟨h.1.comp (g := fun y w530770 => t (fun k p => y (k, p)) w530770.1 w530770.2) fun w530770 => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht w530770.1
  cases r with
  | none => exact ⟨(Classical.arbitrary κ, w530770.2), fun _ => 0, fun y => by simp [hr]⟩
  | some k => exact ⟨(k, w530770.2), id, fun y => by simp [hr]⟩

lemma v227210 {J : Type} [Fintype J] {f : J → (ι → w689164 l) → w654877} (h : ∀ c, w431144 D j s (f c)) :
    w431144 D j (card J * s) fun x => ∏ c, f c x :=
  ⟨w613196 fun c => (h c).1, fun a => ⟨w988864.v227210 fun c _ => ((h c).2 a).1, w918374 fun c => ((h c).2 a).2⟩⟩

lemma v078602 {B : Type} [Fintype B] {f : (ι ⊕ B → w689164 l) → w654877} (h : w431144 D j s f) :
    w431144 D j (card B * 2 ^ l + s) fun x => ∑ b : B → w689164 l, f (Sum.elim x b) := by
  have hc : card (B × v188849 l) = card B * 2 ^ l := by simp
  have hr := w609473 h.1 fun w530770 : (ι ⊕ B) × v188849 l =>
    (w530770.1.elim (fun i => .inl (i, w530770.2)) fun b => .inr (b, w530770.2) : ι × v188849 l ⊕ B × v188849 l)
  refine ⟨w987486 (hc ▸ w481191 hr) fun y => Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun b => ?_,
    fun a => ⟨w988864.v078602 fun b _ => (h.2 _).1, ?_⟩⟩
  · congr 1; funext i p; cases i <;> rfl
  · refine (w269114 (k := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) fun b => (h.2 _).2).trans
      (pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (card B * 2 ^ l)]))

lemma add {J : Type} [Fintype J] {f : J → (ι → w689164 l) → w654877} (h : ∀ c, w431144 D j s (f c)) :
    w431144 D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨w384355 fun c => (h c).1, fun a => ⟨w988864.v078602 fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with w513829 | w513829
  · simp
  · have : 10 * s ≤ card J * (10 * s) := Nat.le_mul_of_pos_left _ Fintype.card_pos
    exact (w269114 Nat.lt_two_pow_self.le fun c => ((h c).2 a).2).trans
      (pow_le_pow_right₀ one_le_two (by generalize card J * (10 * s) = X at *; omega))

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    w431144 D j (card J * 2 ^ l) fun x : ι → w689164 l => v777704 (∀ c, x (a c) = x (b c)) := by
  refine ⟨w516496.mono (w624417 fun c => w624417 fun p : v188849 l => w722664 (f := fun y => y (a c, p)) (g := fun y => y (b c, p)) (k := fun y => y (a c, p))
      ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ fun u v _ => u = v) (by simp)
      fun y => w279204 (by simp [funext_iff]), fun x => ⟨w849728.f670928 (by w356400), (w345654 _).trans (one_le_pow₀ one_le_two)⟩⟩

end w431144

end
end w357961.v810778.v900361
