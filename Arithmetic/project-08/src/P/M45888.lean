module

public import P.M44042
public import P.M72641

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
attribute [local instance] Val.v509967

namespace w163636
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def w571671 (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def w256529 (a : J) : F := A a + v777704 (w571671 E g A B a)
def w834943 (s : J) : F := B s + v777704 (w571671 E g A B (g.symm s))
def w475379 : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: w648733, A, B, a => if w571671 E g A B a then some (g a) else w475379 w648733 (w256529 E g A B) (w834943 E g A B) a

variable {E g A B} {w648733 : List (Equiv.Perm J)} {a a' s : J}

lemma w120814 : w256529 E g A B a = 1 ↔ A a = 1 ∧ ¬ w571671 E g A B a := by
  by_cases h : w571671 E g A B a
  · simp [w256529, h, h.1]
  · simp [w256529, h]

lemma w694507 : w834943 E g A B s = 1 ↔ B s = 1 ∧ ¬ w571671 E g A B (g.symm s) := by
  by_cases h : w571671 E g A B (g.symm s)
  · have : B s = 1 := by simpa using h.2.1
    simp [w834943, h, this]
  · simp [w834943, h]

lemma w808775 (h : w571671 E g A B a) : w475379 E (g :: w648733) A B a = some (g a) := by simp [w475379, h]
lemma w642711 (h : ¬ w571671 E g A B a) : w475379 E (g :: w648733) A B a = w475379 E w648733 (w256529 E g A B) (w834943 E g A B) a := by
  simp [w475379, h]

lemma w322001 (h : w475379 E w648733 A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction w648733 generalizing A B with
  | nil => exact absurd h nofun
  | cons g w648733 ih =>
    by_cases c : w571671 E g A B a
    · obtain rfl := Option.some.inj ((w808775 c).symm.trans h)
      exact c
    · obtain ⟨h1, h2, h3⟩ := ih ((w642711 c).symm.trans h)
      exact ⟨(w120814.1 h1).1, (w694507.1 h2).1, h3⟩

lemma w637393 (h : w571671 E g A B a) : w475379 E w648733 (w256529 E g A B) (w834943 E g A B) a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => (w120814.1 (w322001 e).1).2 h

lemma w100261 (h : w475379 E w648733 A B a = some s) (h' : w475379 E w648733 A B a' = some s) : a = a' := by
  induction w648733 generalizing A B with
  | nil => exact absurd h nofun
  | cons g w648733 ih =>
    have w982834 : ∀ {a a'}, w571671 E g A B a → ¬ w571671 E g A B a' → w475379 E (g :: w648733) A B a = some s →
        w475379 E (g :: w648733) A B a' ≠ some s := fun c c' h h' => by
      obtain rfl := Option.some.inj ((w808775 c).symm.trans h)
      exact (w694507.1 (w322001 ((w642711 c').symm.trans h')).2.1).2 (by simpa using c)
    by_cases c : w571671 E g A B a <;> by_cases c' : w571671 E g A B a'
    · rw [w808775 c] at h
      rw [w808775 c', ← h] at h'
      exact (g.injective (Option.some.inj h')).symm
    · exact absurd h' (w982834 c c' h)
    · exact absurd h (w982834 c' c h')
    · exact ih ((w642711 c).symm.trans h) ((w642711 c').symm.trans h')

lemma w059723 (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : w475379 E w648733 A B a = none)
    (h' : ∀ a', w475379 E w648733 A B a' ≠ some s) : ∀ g ∈ w648733, g a ≠ s := by
  induction w648733 generalizing A B with
  | nil => exact nofun
  | cons g w648733 ih =>
    have c : ¬ w571671 E g A B a := fun c => absurd ((w808775 c).symm.trans h) nofun
    have c' : ¬ w571671 E g A B (g.symm s) := fun c => h' _ ((w808775 c).trans (by simp))
    refine List.forall_mem_cons.2 ⟨fun n => c ⟨ha, n ▸ hs, n ▸ e⟩, ih (w120814.2 ⟨ha, c⟩)
      (w694507.2 ⟨hs, c'⟩) ((w642711 c).symm.trans h) fun a' n => h' a' ?_⟩
    exact (w642711 (w120814.1 (w322001 n).1).2).trans n

lemma w171123 : (v777704 (w475379 E (g :: w648733) A B a ≠ none) : F) =
    v777704 (w571671 E g A B a) + v777704 (w475379 E w648733 (w256529 E g A B) (w834943 E g A B) a ≠ none) := by
  by_cases c : w571671 E g A B a
  · simp [w808775 c, w637393 c, c]
  · simp [w642711 c, c]

lemma w406590 [Fintype J] (u : J → F) : w043798 (fun _ => 1) (w475379 E (g :: w648733) A B) u (some s) =
    v777704 (w571671 E g A B (g.symm s)) * u (g.symm s) +
      w043798 (fun _ => 1) (w475379 E w648733 (w256529 E g A B) (w834943 E g A B)) u (some s) := by
  rw [← w967944 (g.symm s) fun a => v777704 (w571671 E g A B a) * u a, w043798, w043798, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases c : w571671 E g A B a
  · simp [w808775 c, w637393 c, c, Equiv.eq_symm_apply]
  · simp [w642711 c, c]
end

lemma w757597 {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → w654877}
    (h : ∀ k, w516496 s fun x : ι ⊕ κ → F => v777704 (x (.inr k) = G (fun i => x (.inl i)) k)) (h' : w516496 s' Φ) :
    w516496 (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) :=
  w523590.use (w987486 (w624417 h) fun _ => w279204 funext_iff) h'

lemma w547629 {w496529 : Type} (L : Finset w496529) : ∀ {ι : Type} {o a b : (ι → F) → F} {f f' : (ι → F) → w496529 → F},
    w843220 o → w843220 a → w843220 b → (∀ t, w843220 (f · t)) → (∀ t, w843220 (f' · t)) →
    w516496 (129 * #L + 1) fun x => v777704 (o x = v777704 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun ho ha hb _ _ => w987486 (w722664 ho ha hb fun o a b => o = v777704 (a = 1 ∧ b = 1)) fun x => by simp
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    have before := ih (ι := ι ⊕ Unit) (.v910903 (.inr ())) (ha.w876644 .inl) (hb.w876644 .inl) (fun t => (hf t).w876644 .inl)
      fun t => (hf' t).w876644 .inl
    have step := w817915 (ι := ι ⊕ Unit) (ho.w876644 .inl) (.v910903 (.inr ())) ((hf t).w876644 .inl) ((hf' t).w876644 .inl)
      fun o w c c' => o = w * v777704 (c = c')
    refine (w757597 (G := fun x _ => v777704 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) (fun _ => before) step).mono
      (by simp [ht]; omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, w123454, forall_mem_insert]
    exact congrArg (fun p => v777704 (o x = v777704 p)) (propext (by tauto))

variable {J w496529 Kv : Type} [Fintype J] [Fintype w496529] [Fintype Kv]

lemma w405627 (w648733 : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F} {f f' : (ι → F) → J → w496529 → F}
    {u o : (ι → F) → J → Kv → F}, (∀ a, w843220 (A · a)) → (∀ s, w843220 (B · s)) → (∀ a, w843220 (m · a)) →
    (∀ a t, w843220 (f · a t)) → (∀ s t, w843220 (f' · s t)) → (∀ a v, w843220 (u · a v)) → (∀ s v, w843220 (o · s v)) →
    w516496 ((400 * w648733.length + 1) * (card J * (card w496529 + card Kv + 1))) fun x =>
      v777704 ((∀ a, m x a = v777704 (w475379 (fun a s => ∀ t, f x a t = f' x s t) w648733 (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v = w043798 (fun _ => 1) (w475379 (fun a s => ∀ t, f x a t = f' x s t) w648733 (A x) (B x))
          (u x · v) (some s)) := by
  induction w648733 with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    refine (w782360 (w624417 fun a => w722664 (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (w624417 fun p : J × Kv => w722664 (ho p.1 p.2) (ho p.1 p.2) (ho p.1 p.2) fun c _ _ => c = 0)).mono ?_ fun x => ?_
    · simp only [Fintype.card_prod, List.length_nil]
      nlinarith [Nat.zero_le (card J * card w496529)]
    · simp [w475379, w043798]
  | cons g w648733 ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have w570199 : ∀ {φ : (ι → F) → F}, w843220 φ →
        w843220 fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => φ fun i => x (.inl (.inl i)) :=
      fun h => h.w876644 fun i => Sum.inl (Sum.inl i)
    have hh : ∀ a, w843220 fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => x (.inl (.inr a)) := fun _ => .v910903 _
    have w734052 := ih (ι := (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv) (A := fun x a => x (.inr (.inl (.inl a))))
      (B := fun x s => x (.inr (.inl (.inr s)))) (m := fun x a => x (.inr (.inr (.inl a))))
      (o := fun x s v => x (.inr (.inr (.inr (s, v))))) (fun _ => .v910903 _) (fun _ => .v910903 _) (fun _ => .v910903 _)
      (fun a t => w570199 (hf a t)) (fun s t => w570199 (hf' s t)) (fun a v => w570199 (hu a v)) fun _ _ => .v910903 _
    have update := w757597 (s := 128) (G := fun x : ι ⊕ J → F => Sum.elim
      (Sum.elim (fun a => A (fun i => x (.inl i)) a + x (.inr a)) fun s =>
        B (fun i => x (.inl i)) s + x (.inr (g.symm s)))
      (Sum.elim (fun a => m (fun i => x (.inl i)) a + x (.inr a)) fun p =>
        o (fun i => x (.inl i)) p.1 p.2 + x (.inr (g.symm p.1)) * u (fun i => x (.inl i)) (g.symm p.1) p.2)) (by
        rintro ((a | s) | a | ⟨s, v⟩)
        · exact w550935 (w722664 (.v910903 _) (w570199 (hA a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact w550935 (w722664 (.v910903 _) (w570199 (hB s)) (hh (g.symm s)) fun w c h => w = c + h) (by omega)
        · exact w550935 (w722664 (.v910903 _) (w570199 (hm a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact w817915 (.v910903 _) (w570199 (ho s v)) (hh (g.symm s)) (w570199 (hu (g.symm s) v)) fun w c h y => w = c + h * y) w734052
    have round := w757597 (G := fun x a => v777704 (w571671 (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => w987486 (w547629 univ (.v910903 (.inr a)) ((hA a).w876644 .inl) ((hB (g a)).w876644 .inl)
        (fun t => (hf a t).w876644 .inl) fun t => (hf' (g a) t).w876644 .inl) fun x => by simp [w571671]) update
    refine round.mono ?_ fun x => w279204 ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, List.length_cons, card_univ]
      nlinarith [Nat.zero_le (card J * card w496529), Nat.zero_le (card J * card Kv)]
    have flip : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, w171123, w406590, flip]
    rfl

end w163636

open w163636 in
theorem w736204 : ∃ c, ∀ (J w496529 Kv : Type) [Fintype J] [Fintype w496529] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option w496529 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : w496529 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      w516496 (c * q ^ 2 * card J * (card w496529 + card Kv + 1)) fun x : Bool × J × Option w496529 ⊕ J ⊕ Bool × J × Kv → F =>
        v777704 ((∀ a, x (.inr (.inl a)) = v777704 (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = w043798 (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J w496529 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := w796764 (J := J) q
  refine ⟨fun k => w475379 (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) fun s => k (true, s, none), fun k a b s => w100261, fun k a s => w322001,
    fun k γ => ?_, ?_⟩
  · by_contra w641148
    rw [not_or, not_le, not_le] at w641148
    obtain ⟨r, a, ha, hs⟩ := hg _ _ w641148.1 w641148.2
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, s1, s2, w624511⟩ := mem_filter.1 hs
    refine w059723 ?_ ?_ ?_ a3 w624511 (g r) (List.mem_ofFn.2 ⟨r, rfl⟩) rfl
    exacts [a1, s1, fun t => (a2 t).trans (s2 t).symm]
  · refine w550935 (w405627 (List.ofFn g) (fun _ => .v910903 _) (fun _ => .v910903 _) (fun _ => .v910903 _) (fun _ _ => .v910903 _)
      (fun _ _ => .v910903 _) (fun _ _ => .v910903 _) fun _ _ => .v910903 _) ?_
    rw [List.length_ofFn, mul_assoc (801 * q ^ 2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end
end w357961.v810778
