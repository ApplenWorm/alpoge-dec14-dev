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
lemma w343862.v910903 (i : ι) : w343862 fun x : ι → w689164 l => x i := ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma w343862.opt (o : Option κ) (r : κ → ι) : w343862 fun x : ι → w689164 l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

lemma w384355 {J : Type} [Fintype J] {Φ : J → (ι → F) → w654877} (h : ∀ c, w516496 s (Φ c)) :
    w516496 (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have w782733 := w609473 (w322075 J fun b => v777704 (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  have gate := w613196 fun c => w528417 _ _ _ _ (w843220.v910903 (Sum.inr c : ι ⊕ J)) (w609473 (h c) Sum.inl)
  refine w987486 (w481191 (w782733.mul gate)) fun x => ?_
  refine Fintype.sum_of_injective (fun c => Pi.single c (1 : F)) (fun c c' e => ?_) _ _ (fun b hb => ?_) fun c => ?_
  · by_contra w713276
    simpa [w713276] using congrFun e c
  · exact mul_eq_zero_of_left (w689352 fun ⟨c, e⟩ => hb ⟨c, e.symm⟩) _
  · rw [w147641 ⟨c, rfl⟩, one_mul, Fintype.prod_eq_single c fun c' hc => by simp [hc]]
    simp

namespace w431144
variable {f g : (ι → w689164 l) → w654877}

lemma mono (h : w431144 D j s f) (hs : s ≤ s') : w431144 D j s' f :=
  ⟨w550935 h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : w431144 D j s f) (e : ∀ a, g a = f a) : w431144 D j s g := by rwa [funext e]

lemma comp [Nonempty κ] (h : w431144 D j s f) {t : (κ → w689164 l) → ι → w689164 l} (ht : ∀ i, w343862 (t · i)) :
    w431144 D j s fun x => f (t x) := by
  refine ⟨w516496.comp h.1 (g := fun x q => t (fun k p => x (k, p)) q.1 q.2) fun q => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht q.1
  simp only [hr]
  cases r with
  | none => exact w843220.const 0
  | some k => exact w843220.v910903 (k, q.2)

lemma v227210 {J : Type} [Fintype J] {f : J → (ι → w689164 l) → w654877} (h : ∀ c, w431144 D j s (f c)) :
    w431144 D j (card J * s) fun x => ∏ c, f c x := by
  refine ⟨w613196 fun c => (h c).1, fun a => ⟨w988864.v227210 fun c _ => ((h c).2 a).1, (w493967 ..).trans ?_⟩⟩
  refine (prod_le_prod₀ (fun c _ => w603083 ..) fun c _ => ((h c).2 a).2).trans_eq ?_
  rw [prod_const, ← pow_mul, card_univ]
  congr 1; ring

private lemma w455268 {J : Type} [Fintype J] {w : J → w654877} {n : ℕ} (w513829 : card J ≤ 2 ^ n)
    (h : ∀ c, w225675 D (w c) ≤ 2 ^ (2 * s)) (hs : n + 2 * s ≤ 2 * s') : w225675 D (∑ c, w c) ≤ 2 ^ (2 * s') := by
  refine (w645316 ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans ?_)
  have hJ' : (card J : ℝ) ≤ 2 ^ n := by exact_mod_cast w513829
  rw [card_univ, nsmul_eq_mul]
  calc _ ≤ (2 : ℝ) ^ n * 2 ^ (2 * s) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hs

lemma v078602 {B : Type} [Fintype B] {f : (ι ⊕ B → w689164 l) → w654877} (h : w431144 D j s f) :
    w431144 D j (card B * 2 ^ l + s) fun x => ∑ b : B → w689164 l, f (Sum.elim x b) := by
  refine ⟨?_, fun a => ⟨w988864.v078602 fun b _ => (h.2 _).1,
    w455268 (n := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) (fun b => (h.2 _).2) (by omega)⟩⟩
  refine w987486 (w550935 (w481191 (B := B × v188849 l) (w609473 h.1
    fun y => y.1.elim (fun i => .inl (i, y.2)) fun b => .inr (b, y.2))) (by simp)) fun x => ?_
  refine ((Equiv.curry B (v188849 l) F).sum_comp _).symm.trans (sum_congr rfl fun u _ => congrArg _ ?_)
  ext (i | i) <;> rfl

lemma add {J : Type} [Fintype J] {f : J → (ι → w689164 l) → w654877} (h : ∀ c, w431144 D j s (f c)) :
    w431144 D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨w384355 fun c => (h c).1, fun a => ⟨w988864.v078602 fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have := Nat.mul_le_mul_right (10 * s) (Fintype.card_pos (α := J))
  exact w455268 Nat.lt_two_pow_self.le (fun c => ((h c).2 a).2) (by omega)

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    w431144 D j (card J * 2 ^ l) fun x : ι → w689164 l => v777704 (∀ c, x (a c) = x (b c)) := by
  refine ⟨?_, fun x => ⟨(w849728.v777704 _).f670928, (w345654 _).trans (one_le_pow₀ one_le_two)⟩⟩
  refine w987486 (w550935 (w624417 fun c => w624417 fun p : v188849 l => w722664 (w843220.v910903 (a c, p)) (w843220.v910903 (b c, p))
    (w843220.v910903 (a c, p)) fun u v _ => u = v) (by simp)) fun x => w279204 ?_
  simp only [funext_iff]

end w431144

end
end w357961.v810778.v900361
