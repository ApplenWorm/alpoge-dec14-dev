module

public import P.M21004
public import P.M16380

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l : ℕ} {Λ Λ' : Type}

def w220782 (V : Val) (φ : @w107230 V) (u : @w574571 V → w689164 l) : w654877 := ∏ p, @w107230.ev V φ fun r => u r p

def w307276 (𝓜 : w988684 l) (V : Val) : Prop := ∀ φ : @w107230 V, 𝓜.w588642 (@w574571 V) (w220782 V φ)

lemma w869742 {𝓜 : w988684 l} {f : (Λ → w689164 l) → w654877} (h : 𝓜.w588642 Λ f) (r : Λ → Option Λ') (t : Λ → v188849 l) :
    𝓜.w588642 Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨k, fun i => (arg i).bind r, fun i => sh i + (arg i).elim 0 t, fun a => (h _).trans ?_⟩
  congr 1
  funext i p
  dsimp only
  cases arg i with
  | none => rfl
  | some j => simp [add_assoc]

lemma w253733 (𝓜 : w988684 l) (k : 𝓜.w227138) : 𝓜.w588642 (𝓜.w574571 k) (𝓜.base k) := ⟨k, some, fun _ => 0, fun a => by simp⟩

lemma w011488 (V : Val) (φ : @w107230 V) : @w101355 V _ l (2 ^ l) (w220782 V φ) := by
  refine ⟨Empty, v188849 l, inferInstance, inferInstance, fun p r => .inl (r, p), fun _ => φ, by simp, by simp,
    fun x => ?_⟩
  simp [w220782]

lemma w307276.v224196 {𝓜 : w988684 l} {V : Val} (h : w307276 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.w588642 Λ fun a => v777704 (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  have := w869742 (h (.inl fun w => if q (w 0) (w 1) then 1 else 0)) (Sum.elim ![i, j, none] fun _ => none) 0
  convert this using 2 with a
  simp only [w220782, w107230.ev, ← w781523, Sum.elim_inl, Pi.zero_apply, add_zero]
  refine prod_congr rfl fun p _ => ?_
  by_cases e : q (i.elim 0 a p) (j.elim 0 a p) <;> simp [e]

def w844286 (𝓜 : w988684 l) (D w097175 i : ℕ) (Λ : Type) (f : (Λ → w689164 l) → w654877) : Prop :=
  (f = 1 ∨ 𝓜.w588642 Λ f) ∧ (∀ a, w988864 0 i (f a)) ∧ ∀ a, w225675 D (f a) ≤ 2 ^ w097175

section
variable {𝓜 : w988684 l} {D w097175 i : ℕ} {V : Val}
lemma w844286.w876644 {f : (Λ → w689164 l) → w654877} (h : w844286 𝓜 D w097175 i Λ f) (r : Λ → Option Λ') :
    w844286 𝓜 D w097175 i Λ' fun a => f fun j => (r j).elim 0 a := by
  refine ⟨h.1.imp (fun e => by rw [e]; rfl) fun h => ?_, fun a => h.2.1 _, fun a => h.2.2 _⟩
  simpa using w869742 h r 0
lemma w844286.v484508 {f : (Λ → w689164 l) → w654877} (h : f = 1 ∨ 𝓜.w588642 Λ f) (hs : ∀ a, w849728 (f a)) : w844286 𝓜 D w097175 i Λ f :=
  ⟨h, fun a => (hs a).f670928, fun a => (hs a).w847700.trans (one_le_pow₀ one_le_two)⟩
lemma w844286.v122109 : w844286 𝓜 D w097175 i Λ 1 := .v484508 (.inl rfl) fun _ => .v122109
lemma w844286.eq (h : w307276 𝓜 V) (j k : Λ) : w844286 𝓜 D w097175 i Λ fun a => v777704 (a j = a k) :=
  .v484508 (.inr (by simpa [funext_iff] using h.v224196 Eq (some j) (some k))) fun _ => .v777704 _
lemma w844286.w220534 (h : w307276 𝓜 V) (c : w654877) (hc : c = 0 ∨ c = 1) : w844286 𝓜 D w097175 i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .v484508 (.inr (by simpa using h.v224196 (fun _ _ => False) none none)) fun _ => .v665726
  · exact .v122109
lemma w844286.mono {i'} {f : (Λ → w689164 l) → w654877} (e : i ≤ i') (h : w844286 𝓜 D w097175 i Λ f) : w844286 𝓜 D w097175 i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma w844286.v236714 (h : w307276 𝓜 V) (hV : V.v364617 D 0 i) (hm : 2 * 2 ^ l ≤ w097175) (φ : @w107230 V) (r : @w574571 V → Λ)
    (t : @w574571 V → v188849 l) : w844286 𝓜 D w097175 i Λ fun a => w220782 V φ fun j p => a (r j) (p + t j) :=
  ⟨.inr (w869742 (h φ) (fun j => some (r j)) t),
    fun a => w516496.f670928 (w011488 V φ) hV fun q => a (r q.1) (q.2 + t q.1),
    fun a => (w516496.w847700 (w011488 V φ) hV fun q => a (r q.1) (q.2 + t q.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma w425943 : card (w689164 l) ≤ 2 ^ 2 ^ l := by simp
end

abbrev w155686 {𝓜 : w988684 l} {V : Val} (h : w307276 𝓜 V) (D w097175 : ℕ) : w441728 where
  W := w689164 l
  w588642 := w844286 𝓜 D w097175
  w876644 := w844286.w876644
  eq := w844286.eq h
  w220534 := w844286.w220534 h
  mono := w844286.mono
  D := D
  w097175 := w097175
  lw := 2 ^ l
  f670928 h := h.2.1
  w225675 h := h.2.2
  card := w425943

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev w836959 (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × w599270 × H
def w234091 (H G : Type) [Fintype H] (β ld : ℕ) : w836959 H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (w307730 k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (w469127 (card H) β ld k.2.1)
instance : ∀ k, Fintype (w234091 H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def w128728 (A : w383603 (w689164 l)) (B : H → w767177 (w689164 l) H G β ld) : ∀ k, (w234091 H G β ld k → w689164 l) → w654877
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma w586093 (k : w836959 H) : card (w234091 H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with ⟨x, y, w⟩ | ⟨q, s, v⟩
  · show card (Bool × Fin 4 ⊕ Fin (w307730 x y)) ≤ _
    have : w307730 x y ≤ 8 := by revert x y; decide
    simp; omega
  · show card (Bool × Fin β ⊕ (Bool × G) × Fin (w469127 (card H) β ld s)) ≤ _
    have : w469127 (card H) β ld s ≤ ld + 1 + 2 * β * card H := by cases s <;> simp [w469127]
    have := Nat.mul_le_mul_left (2 * card G) this
    simp; omega

def w544947 (V : Val) {J : Type} [Fintype J] (A : J → w383603 (w689164 l)) (B : J → H → w767177 (w689164 l) H G β ld) : w988684 l where
  w227138 := @w107230 V ⊕ J × w836959 H
  w574571 := Sum.elim (fun _ => @w574571 V) fun k => w234091 H G β ld k.2
  w399631 := fun | .inl _ => inferInstanceAs (Fintype (@w574571 V)) | .inr k => inferInstanceAs (Fintype (w234091 H G β ld k.2))
  base := fun | .inl φ => w220782 V φ | .inr k => w128728 (A k.1) (B k.1) k.2
end

theorem w333696 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ)
    {w493594 V : Val} {D i₀ s m : ℕ} {p : w049791} (hD : 0 < D) (hle : w493594.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m → @w548497 V D j p l s ∧ @w634755 V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : w988684 l) (h : w307276 𝓜 w493594), card 𝓜.w227138 ≤ card (@w107230 w493594) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.w574571 k) ≤ w493594.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @w101355 V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m → w679305 (w155686 h D' (2 * s)) p j ∧ w619460 (w155686 h D' (2 * s)) p j fl β ld := by
  have hg' := fun j : Fin m => hg (i₀ + j) (Nat.le_add_right ..) (by omega)
  choose A a1 a2 using fun j => (hg' j).1
  choose B w747348 w583709 using fun j => (hg' j).2
  refine ⟨w544947 w493594 A B, fun φ => w253733 (w544947 w493594 A B) (.inl φ), ?_, ?_, ?_, fun D' hD' j h1 h2 => ?_⟩
  · refine Fintype.card_sum.trans_le (Nat.add_le_add_left ?_ _)
    simp [w599270, sq, mul_comm, mul_assoc]
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin w493594.a) ≤ _
      simp; omega
    · exact (w586093 k.2).trans (Nat.le_add_left ..)
  · rintro (φ | ⟨j, k | k⟩)
    exacts [@w550935 V _ _ _ _ (w516496.lift' hle (w011488 w493594 φ)) hs, (a2 j ..).1, (w583709 j ..).1]
  · obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    have key : ∀ k : w836959 H, (∀ a, w988864 (i₀ + j) (i₀ + j + 1) (w128728 (A j) (B j) k a) ∧
        w225675 D (w128728 (A j) (B j) k a) ≤ 2 ^ (2 * s)) → w844286 (w544947 w493594 A B) D' (2 * s) (i₀ + j + 1) _ (w128728 (A j) (B j) k) :=
      fun k h => ⟨.inr (w253733 (w544947 w493594 A B) (.inr (j, k))), fun a => (h a).1.mono zero_le le_rfl,
        fun a => (w618889 hD hD' _).trans (h a).2⟩
    exact ⟨⟨A j, (a1 j).imp fun ψ h => ⟨fun x => (h.1 x).v034485 hD hD', h.2⟩,
        fun row st side => key (.inl (row, st, side)) (a2 j row st side).2⟩,
      fun q => ⟨B j q, fun x => (w747348 j q x).v034485 hD hD', fun st v => key (.inr (q, st, v)) (w583709 j q st v).2⟩⟩

end
end w357961.v810778.v900361
