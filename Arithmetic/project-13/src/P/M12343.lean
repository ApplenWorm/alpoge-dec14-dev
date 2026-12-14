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

lemma v747052.v376620 (h : w646382 s fun x => v777704 (p x)) (e : ∀ x, P x → (p x ↔ q x)) : v747052 P s q :=
  ⟨_, h, fun x hx => w279204 (e x hx)⟩

lemma v747052.mono (h : v747052 P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : v747052 P' s' q' :=
  let ⟨Φ, h1, h2⟩ := h
  ⟨Φ, w550935 h1 hs, fun x hx => (h2 x (hP x hx)).trans (w279204 (e x hx))⟩

lemma v747052.v873474 (h : v747052 P s p) (h' : v747052 (fun x => P x ∧ p x) s' q) : v747052 P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, h1, h2⟩ := h
  obtain ⟨Ψ, w456038, w475049⟩ := h'
  refine ⟨_, h1.mul w456038, fun x hx => ?_⟩
  rw [h2 x hx, w935483]
  by_cases hp : p x
  · rw [w475049 x ⟨hx, hp⟩]
  · simp [hp]

lemma v747052.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : v747052 (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : v747052 P (card B + s) q := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, w481191 h1, fun x hx => ?_⟩
  rw [← v810778.w285766.w963056 (f x) fun b => e x b hx]
  exact sum_congr rfl fun b _ => h2 _ hx

lemma w937480 (h : w646382 s fun x => v777704 (P x)) {o : (ι → F) → F} (ho : w843220 o) :
    w646382 (10 * s + 2) fun x => v777704 (o x = v777704 (P x)) := by
  have v : w843220 fun z : ι ⊕ Unit → F => z (.inr ()) := .v910903 _
  refine w987486 (w550935 (w481191 ((w516496.val (ho.w876644 Sum.inl) v v fun a b _ =>
    if a = 1 then v777704 (b = 1) else if b = 1 then -1 else 1).mul (w528417 _ _ _ _ v (w609473 h Sum.inl))))
    (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
  rcases w506225 (o x) with a | a <;> by_cases b : P x <;> simp [a, b]

lemma w512910 {g : (ι → F) → κ → F} (h : w523590 s g) (hs : s ≤ s') : w523590 s' g := w550935 h hs

lemma v747052.v333875 [Fintype κ] {g : (ι → F) → κ → F} (hP : w646382 s fun x => v777704 (P x))
    (h : v747052 (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    w523590 (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Φ, h1, h2⟩ := h
  have v : w843220 fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := .v910903 _
  refine w987486 (w550935 (w481191 ((w937480 (w609473 hP fun i => Sum.inl (Sum.inl i)) v).mul
    (w242364 v (w609473 h1 Sum.inl) (w174327 (fun k => w843220.v910903 (Sum.inl (Sum.inr k))) (g := fun _ => 0)
    fun _ => .const 0)))) (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const, w967944]
  by_cases b : P fun i => x (.inl i)
  · simp [b, h2 x b]
  · simp [b]

variable {X w613442 Kv : Type}

def w427199 (T : X → w613442 → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace w427199
variable {T : X → w613442 → F} {r : X → F} {φ : X → X} (h : w427199 T r φ)
include h
lemma w236211 (x : X) : φ (φ x) = x :=
  have k := (h x _).2 rfl
  ((h _ x).1 ⟨k.1.symm, k.2.symm⟩).symm
lemma v164908 (x : X) : φ x ≠ x := fun e => ((h x x).2 e.symm).2 rfl
lemma w118672 {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have k := (h y _).2 rfl
  rw [← h.w236211 y, (h x _).1 ⟨a.trans k.1, b ▸ k.2⟩, h.w236211]
end w427199

lemma w440802 [Fintype X] [Fintype w613442] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → w613442 → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, w843220 (T · z k)) (hr : ∀ z, w843220 (r · z))
    (w573381 : ∀ z k, w843220 (v · z k)) (ho : ∀ z k, w843220 (o · z k)) (φ : (ι → F) → X → X) :
    v747052 (fun x => w427199 (T x) (r x) (φ x)) (2000 * card X * (card w613442 + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  refine v747052.v376620 (w550935 (w909573 ι (X × Bool) (Option w613442) Kv (w + 1)
    (fun x z k => k.elim (r x z.1 + cond z.2 1 0) (T x z.1)) (fun x z => cond z.2 (o x z.1) (v x z.1))
    (by simp [pow_succ]; omega) ?_ ?_) (by simp; ring_nf; omega)) fun x h => ?_
  · rintro z (_ | k)
    exacts [(hr z.1).map (· + cond z.2 1 0), hT _ _]
  · rintro ⟨z, _ | _⟩ k
    exacts [w573381 _ _, ho _ _]
  have flip : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  have flip' : ∀ a b : F, a = b + 1 ↔ a ≠ b := by decide
  have tag : ∀ (a b : F) (t u : w613442 → F),
      ((fun k : Option w613442 => k.elim a t) = fun k => k.elim b u) ↔ t = u ∧ a = b := fun a b t u => by
    simp only [funext_iff, Option.forall, Option.elim, and_comm]
  simp only [tag, Prod.forall, Bool.forall_bool, cond, add_zero, add_left_inj]
  simp only [flip, flip', h _ _]
  refine ⟨fun H z => ((H z).2 _).1 rfl, fun H z => ⟨fun y => ⟨fun e => ?_, fun e => ?_⟩, fun y => ⟨fun e => ?_,
    fun e => ?_⟩⟩⟩
  · rw [h.w118672 e.1 e.2]
  · rw [H, e, h.w236211]
  · rw [H, e]
  · rw [h.w118672 e.1 e.2]

end
end w357961.v810778.v335278
