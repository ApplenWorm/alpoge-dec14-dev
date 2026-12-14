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

lemma w869742 {𝓜 : w988684 l} {f : (Λ → w689164 l) → w654877} (h : 𝓜.w588642 Λ f) (r : Λ → Option Λ')
    (t : Λ → v188849 l) :
    𝓜.w588642 Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, hf⟩ := h
  refine ⟨k, fun x => (arg x).bind r, fun x => sh x + (arg x).elim 0 t, fun a => ?_⟩
  simp only [hf]
  congr 1
  funext x p
  cases arg x <;> simp [add_assoc]

lemma w253733 (𝓜 : w988684 l) (k : 𝓜.w227138) : 𝓜.w588642 (𝓜.w574571 k) (𝓜.base k) :=
  ⟨k, some, 0, fun a => by simp⟩

lemma w011488 (V : Val) (φ : @w107230 V) : @w101355 V _ l (2 ^ l) (w220782 V φ) := by
  letI := V
  refine ⟨Empty, v188849 l, inferInstance, inferInstance, fun c t => .inl (t, c), fun _ => φ,
    by simp, by simp, fun x => ?_⟩
  simp [w220782]

lemma w307276.v224196 {𝓜 : w988684 l} {V : Val} (h : w307276 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.w588642 Λ fun a => v777704 (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  convert w869742 (h (.inl fun w => if q (w 0) (w 1) then 1 else 0))
    (Sum.elim ![i, j, none] fun _ => none) 0 using 2 with a
  simp only [w220782, w107230.ev, Sum.elim_inl, ← w781523]
  congr 1
  funext p
  split_ifs <;> simp_all

def w844286 (𝓜 : w988684 l) (D w097175 i : ℕ) (Λ : Type) (f : (Λ → w689164 l) → w654877) : Prop :=
  (f = 1 ∨ 𝓜.w588642 Λ f) ∧ (∀ a, w988864 0 i (f a)) ∧ ∀ a, w225675 D (f a) ≤ 2 ^ w097175

section
variable {𝓜 : w988684 l} {D w097175 i : ℕ} {V : Val}
lemma w844286.w876644 {f : (Λ → w689164 l) → w654877} (h : w844286 𝓜 D w097175 i Λ f) (r : Λ → Option Λ') :
    w844286 𝓜 D w097175 i Λ' fun a => f fun j => (r j).elim 0 a :=
  ⟨h.1.imp (fun e => by subst e; rfl) fun h' => by simpa using w869742 h' r 0,
    fun _ => h.2.1 _, fun _ => h.2.2 _⟩
lemma w844286.v484508 {f : (Λ → w689164 l) → w654877} (h : f = 1 ∨ 𝓜.w588642 Λ f) (hs : ∀ a, w849728 (f a)) :
    w844286 𝓜 D w097175 i Λ f :=
  ⟨h, fun a => (hs a).f670928, fun a => (hs a).w847700.trans (one_le_pow₀ one_le_two)⟩
lemma w844286.v122109 : w844286 𝓜 D w097175 i Λ 1 := .v484508 (.inl rfl) fun _ => w849728.v122109
lemma w844286.eq (h : w307276 𝓜 V) (j k : Λ) : w844286 𝓜 D w097175 i Λ fun a => v777704 (a j = a k) :=
  .v484508 (.inr (by simpa [← funext_iff] using h.v224196 (· = ·) (some j) (some k))) fun _ => .v777704 _
lemma w844286.w220534 (h : w307276 𝓜 V) (c : w654877) (hc : c = 0 ∨ c = 1) : w844286 𝓜 D w097175 i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .v484508 (.inr (by simpa using h.v224196 (fun _ _ => False) none none)) fun _ => ⟨0, by simp⟩
  · exact w844286.v122109
lemma w844286.mono {i'} {f : (Λ → w689164 l) → w654877} (e : i ≤ i') (h : w844286 𝓜 D w097175 i Λ f) :
    w844286 𝓜 D w097175 i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma w844286.v236714 (h : w307276 𝓜 V) (hV : V.v364617 D 0 i) (hm : 2 * 2 ^ l ≤ w097175) (φ : @w107230 V)
    (r : @w574571 V → Λ) (t : @w574571 V → v188849 l) :
    w844286 𝓜 D w097175 i Λ fun a => w220782 V φ fun j p => a (r j) (p + t j) := by
  letI := V
  exact ⟨.inr (by simpa using w869742 (h φ) (some ∘ r) t),
    fun a => w516496.f670928 (w011488 V φ) hV fun x => a (r x.1) (x.2 + t x.1),
    fun a => (w516496.w847700 (w011488 V φ) hV fun x => a (r x.1) (x.2 + t x.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma w425943 : card (w689164 l) ≤ 2 ^ 2 ^ l := by
  simp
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
lemma w586093 (k : w836959 H) :
    card (w234091 H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with k | k
  · have : ∀ a b, w307730 a b ≤ 8 := by decide
    show card (Bool × Fin 4 ⊕ Fin (w307730 k.1 k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_add_right_of_le (by have := this k.1 k.2.1; omega)
  · have : w469127 (card H) β ld k.2.1 ≤ ld + 1 + 2 * β * card H := by
      cases k.2.1 <;> simp [w469127]
    show card (Bool × Fin β ⊕ (Bool × G) × Fin (w469127 (card H) β ld k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith

def w544947 (V : Val) {J : Type} [Fintype J] (A : J → w383603 (w689164 l)) (B : J → H → w767177 (w689164 l) H G β ld) :
    w988684 l where
  w227138 := @w107230 V ⊕ J × w836959 H
  w574571 := Sum.elim (fun _ => @w574571 V) fun k => w234091 H G β ld k.2
  w399631 := fun
    | .inl _ => inferInstanceAs (Fintype (@w574571 V))
    | .inr k => inferInstanceAs (Fintype (w234091 H G β ld k.2))
  base := fun | .inl φ => w220782 V φ | .inr k => w128728 (A k.1) (B k.1) k.2
end

theorem w333696 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ)
    {w493594 V : Val} {D i₀ s m : ℕ} {p : w049791} (hD : 0 < D) (hle : w493594.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m →
      @w548497 V D j p l s ∧ @w634755 V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : w988684 l) (h : w307276 𝓜 w493594), card 𝓜.w227138 ≤ card (@w107230 w493594) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.w574571 k) ≤ w493594.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @w101355 V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m →
        w679305 (w155686 h D' (2 * s)) p j ∧ w619460 (w155686 h D' (2 * s)) p j fl β ld := by
  letI := V
  choose hX hR using fun j : Fin m => hg (i₀ + j) (by omega) (by omega)
  choose A hA1 hA2 using hX
  choose B hB1 w347809 using hR
  let 𝓜 := w544947 w493594 A B
  have h : w307276 𝓜 w493594 := fun φ => w253733 𝓜 (.inl φ)
  have key : ∀ D' ≥ D, ∀ (j : Fin m) (k : w836959 H),
      (∀ a, w988864 (i₀ + j) (i₀ + j + 1) (w128728 (A j) (B j) k a) ∧
        w225675 D (w128728 (A j) (B j) k a) ≤ 2 ^ (2 * s)) →
      w844286 𝓜 D' (2 * s) (i₀ + j + 1) _ (w128728 (A j) (B j) k) := fun D' hD' j k hk =>
    ⟨.inr (w253733 𝓜 (.inr (j, k))), fun a => (hk a).1.mono (Nat.zero_le _) le_rfl,
      fun a => (w618889 hD hD' _).trans (hk a).2⟩
  refine ⟨𝓜, h, ?_, ?_, ?_, ?_⟩
  · show card (@w107230 w493594 ⊕ Fin m × w836959 H) ≤ _
    simp [w599270, sq]
    ring_nf
    rfl
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin w493594.a) ≤ _
      simp
      omega
    · exact (w586093 k.2).trans (Nat.le_add_left _ _)
  · rintro (φ | ⟨j, (k | k)⟩)
    · exact (w516496.lift' hle (w011488 w493594 φ)).mono hs fun _ => rfl
    · exact (hA2 j _ _ _).1
    · exact (w347809 j _ _ _).1
  · intro D' hD' j h1 h2
    obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    refine ⟨?_, fun q => ?_⟩
    · obtain ⟨ψ, w368949, w100110⟩ := hA1 j
      exact ⟨A j, ⟨ψ, fun x => (w368949 x).v034485 hD hD', w100110⟩, fun row st side =>
        key D' hD' j (.inl (row, st, side)) (hA2 j row st side).2⟩
    · exact ⟨B j q, fun x => (hB1 j q x).v034485 hD hD', fun st v =>
        key D' hD' j (.inr (q, st, v)) (w347809 j q st v).2⟩

end
end w357961.v810778.v900361
