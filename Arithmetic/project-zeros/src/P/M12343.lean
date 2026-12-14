module
public import P.M76094

@[expose] public section

namespace w357961.v810778.v335278
open Finset w933934 Classical
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
attribute [local instance] Val.v509967

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def v747052 (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → w654877, w646382 s Φ ∧ ∀ x, P x → Φ x = v777704 (q x)

lemma v747052.v376620 (h : w646382 s fun x => v777704 (p x)) (e : ∀ x, P x → (p x ↔ q x)) : v747052 P s q := by
  exact ⟨_, h, fun x hx => w279204 (e x hx)⟩

lemma v747052.mono (h : v747052 P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : v747052 P' s' q' := by
  obtain ⟨Φ, hΦ, hq⟩ := h
  exact ⟨Φ, w550935 hΦ hs, fun x hx => (hq x (hP x hx)).trans (w279204 (e x hx))⟩

lemma v747052.v873474 (h : v747052 P s p) (h' : v747052 (fun x => P x ∧ p x) s' q) : v747052 P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  obtain ⟨Ψ, hΨ, hq⟩ := h'
  refine ⟨fun x => Φ x * Ψ x, hΦ.mul hΨ, fun x hx => ?_⟩
  show Φ x * Ψ x = v777704 (p x ∧ q x)
  rw [hp x hx, w935483]
  by_cases h : p x
  · rw [hq x ⟨hx, h⟩]
  · simp [v777704, h]

lemma v747052.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : v747052 (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : v747052 P (card B + s) q := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  refine ⟨_, w481191 hΦ, fun x hx => ?_⟩
  rw [Finset.sum_congr rfl fun b _ => hp (Sum.elim x b) hx]
  exact w285766.w963056 (f x) fun b => e x b hx

lemma w937480 (h : w646382 s fun x => v777704 (P x)) {o : (ι → F) → F} (ho : w843220 o) :
    w646382 (10 * s + 2) fun x => v777704 (o x = v777704 (P x)) := by
  have hb : w843220 fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  obtain ⟨i, ψ, hψ⟩ := ho
  have w774830 : w843220 fun z : ι ⊕ Unit → F => o fun i => z (.inl i) := ⟨.inl i, ψ, fun z => hψ _⟩
  have H := w481191 (B := Unit) ((w516496.val w774830 hb hb fun a c _ =>
    if a = 1 then (v777704 (c = 1) : w654877) else if c = 1 then -1 else 1).mul
      (w528417 _ _ _ _ hb (w609473 h Sum.inl)))
  refine w987486 (w550935 H (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (Finset.univ : Finset F) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  have w254759 : (0 : F) ≠ 1 := by decide
  rcases w506225 (o x) with h0 | h0 <;> by_cases hP : P x <;> simp [h0, hP, v777704, w254759, w254759.symm]

lemma w512910 {g : (ι → F) → κ → F} (h : w523590 s g) (hs : s ≤ s') : w523590 s' g := by
  exact w550935 h hs

lemma v747052.v333875 [Fintype κ] {g : (ι → F) → κ → F} (hP : w646382 s fun x => v777704 (P x))
    (h : v747052 (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    w523590 (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Ψ, hΨ, hq⟩ := h
  have hc : w843220 fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  have h1 := w937480 (w609473 hP fun i => (Sum.inl (Sum.inl i) : (ι ⊕ κ) ⊕ Unit)) hc
  have h0 : w646382 (card κ) fun z : (ι ⊕ κ) ⊕ Unit → F => v777704 ((fun k => z (.inl (.inr k))) = fun _ => 0) :=
    w174327 (fun k => ⟨.inl (.inr k), id, fun _ => rfl⟩) fun _ => ⟨.inr (), fun _ => 0, fun _ => rfl⟩
  have H := w481191 (B := Unit) (h1.mul (w242364 hc (w609473 hΨ Sum.inl) h0))
  unfold w523590
  refine w987486 (w550935 H (by simp; omega)) fun z => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply]
  rw [show (Finset.univ : Finset F) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have w254759 : (0 : F) ≠ 1 := by decide
  by_cases hp : P fun i => z (Sum.inl i)
  · have := hq z hp
    simp_all [v777704]
  · simp [hp, v777704, w254759]
    rfl

variable {X w613442 Kv : Type}

def w427199 (T : X → w613442 → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace w427199
variable {T : X → w613442 → F} {r : X → F} {φ : X → X} (h : w427199 T r φ)
include h
lemma w236211 (x : X) : φ (φ x) = x := by
  exact ((h (φ x) x).1 ⟨((h x _).2 rfl).1.symm, fun e => ((h x _).2 rfl).2 e.symm⟩).symm
lemma v164908 (x : X) : φ x ≠ x := by
  intro e
  exact ((h x _).2 rfl).2 (by rw [e])
lemma w118672 {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have hx := (h x _).2 rfl
  rw [← h.w236211 x]
  exact ((h (φ x) y).1 ⟨hx.1.symm.trans a, fun e => hx.2 (b.trans e.symm)⟩).symm
end w427199

lemma w440802 [Fintype X] [Fintype w613442] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → w613442 → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, w843220 (T · z k)) (hr : ∀ z, w843220 (r · z))
    (w573381 : ∀ z k, w843220 (v · z k)) (ho : ∀ z k, w843220 (o · z k)) (φ : (ι → F) → X → X) :
    v747052 (fun x => w427199 (T x) (r x) (φ x)) (2000 * card X * (card w613442 + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  have hct : card (X × Bool) ≤ 2 ^ (w + 1) := by
    simp only [Fintype.card_prod, Fintype.card_bool, pow_succ]; omega
  let tag : (ι → F) → X × Bool → Option w613442 → F := fun x j k =>
    k.elim (r x j.1 + bif j.2 then 1 else 0) (T x j.1)
  let val : (ι → F) → X × Bool → Kv → F := fun x j => bif j.2 then o x j.1 else v x j.1
  have w041532 : ∀ j k, w843220 (tag · j k) := by
    rintro ⟨z, c⟩ (_ | k)
    · obtain ⟨i, ψ, hψ⟩ := hr z
      exact ⟨i, fun a => ψ a + bif c then 1 else 0, fun x => by simp [tag, hψ]⟩
    · exact hT z k
  have w107972 : ∀ j k, w843220 (val · j k) := by
    rintro ⟨z, (_ | _)⟩ k
    · exact w573381 z k
    · exact ho z k
  have H := w909573 ι (X × Bool) (Option w613442) Kv (w + 1) tag val hct w041532 w107972
  refine ⟨_, w550935 H (le_of_eq (by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; ring)), fun x hM => w279204 ?_⟩
  have key : ∀ z c z' c', tag x (z, c) = tag x (z', c') ↔
      T x z = T x z' ∧ r x z + (bif c then 1 else 0) = r x z' + (bif c' then 1 else 0) := by
    intro z c z' c'
    constructor
    · intro e
      exact ⟨funext fun k => congrFun e (some k), congrFun e none⟩
    · rintro ⟨e1, e2⟩
      funext k
      cases k
      exacts [e2, congrFun e1 _]
  have a1 : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  constructor
  · intro H z
    have hz := (hM z _).2 rfl
    simpa [val] using H (z, true) (φ x z, false) ((key ..).2 ⟨hz.1, by simpa using (a1 _ _).2 hz.2⟩)
  · rintro H ⟨z, c⟩ ⟨z', c'⟩ e
    obtain ⟨e1, e2⟩ := (key ..).1 e
    cases c <;> cases c' <;> simp only [Bool.cond_false, Bool.cond_true, add_zero] at e2
    · rw [hM.w118672 e1 e2]
    · have : z = φ x z' := (hM z' z).1 ⟨e1.symm, (a1 _ _).1 e2.symm⟩
      simp [val, H z', ← this]
    · have : z' = φ x z := (hM z z').1 ⟨e1, (a1 _ _).1 e2⟩
      simp [val, H z, ← this]
    · rw [hM.w118672 e1 (add_right_cancel e2)]

end
end w357961.v810778.v335278
