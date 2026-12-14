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
  | g :: w648733, A, B, a =>
    if w571671 E g A B a then some (g a) else w475379 w648733 (w256529 E g A B) (w834943 E g A B) a

variable {E g A B} {w648733 : List (Equiv.Perm J)} {a a' s : J}

lemma w120814 : w256529 E g A B a = 1 ↔ A a = 1 ∧ ¬ w571671 E g A B a := by
  by_cases h : w571671 E g A B a <;> simp [w256529, h]
  all_goals simp [h.1]

lemma w694507 : w834943 E g A B s = 1 ↔ B s = 1 ∧ ¬ w571671 E g A B (g.symm s) := by
  by_cases h : w571671 E g A B (g.symm s) <;> simp [w834943, h]
  all_goals simp [(by simpa using h.2.1 : B s = 1)]

lemma w808775 (h : w571671 E g A B a) : w475379 E (g :: w648733) A B a = some (g a) := by simp [w475379, h]
lemma w642711 (h : ¬ w571671 E g A B a) :
    w475379 E (g :: w648733) A B a = w475379 E w648733 (w256529 E g A B) (w834943 E g A B) a := by simp [w475379, h]

lemma w322001 (h : w475379 E w648733 A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction w648733 generalizing A B with
  | nil => simp [w475379] at h
  | cons g w648733 ih =>
    by_cases hh : w571671 E g A B a
    · rw [w808775 hh] at h; cases h; exact hh
    · rw [w642711 hh] at h
      obtain ⟨h1, h2, h3⟩ := ih (A := _) (B := _) h
      exact ⟨(w120814.1 h1).1, (w694507.1 h2).1, h3⟩

lemma w637393 (h : w571671 E g A B a) : w475379 E w648733 (w256529 E g A B) (w834943 E g A B) a = none := by
  rcases e : w475379 E w648733 (w256529 E g A B) (w834943 E g A B) a with _ | s
  · rfl
  · exact ((w120814.1 (w322001 e).1).2 h).elim

lemma w100261 (h : w475379 E w648733 A B a = some s) (h' : w475379 E w648733 A B a' = some s) : a = a' := by
  induction w648733 generalizing A B with
  | nil => simp [w475379] at h
  | cons g w648733 ih =>
    by_cases ha : w571671 E g A B a <;> by_cases ha' : w571671 E g A B a'
    · rw [w808775 ha] at h; rw [w808775 ha'] at h'
      exact g.injective (Option.some_injective _ (h.trans h'.symm))
    · rw [w808775 ha] at h; cases h; rw [w642711 ha'] at h'
      exact ((w694507.1 (w322001 h').2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [w808775 ha'] at h'; cases h'; rw [w642711 ha] at h
      exact ((w694507.1 (w322001 h).2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [w642711 ha] at h; rw [w642711 ha'] at h'
      exact ih (A := _) (B := _) h h'

lemma w059723 (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : w475379 E w648733 A B a = none)
    (h' : ∀ a', w475379 E w648733 A B a' ≠ some s) : ∀ g ∈ w648733, g a ≠ s := by
  induction w648733 generalizing A B with
  | nil => simp
  | cons g w648733 ih =>
    have hn : ¬ w571671 E g A B a := fun hh => by rw [w808775 hh] at h; cases h
    rw [w642711 hn] at h
    have hs' : ¬ w571671 E g A B (g.symm s) := fun hh =>
      h' (g.symm s) (by rw [w808775 hh, Equiv.apply_symm_apply])
    rintro g' (_ | ⟨_, hg'⟩)
    · intro q; subst q; exact hn (by unfold w571671; exact ⟨ha, hs, e⟩)
    · refine ih (A := w256529 E g A B) (B := w834943 E g A B) (w120814.2 ⟨ha, hn⟩)
        (w694507.2 ⟨hs, hs'⟩) h (fun a' q => ?_) g' hg'
      by_cases ha' : w571671 E g A B a'
      · rw [w637393 ha'] at q; cases q
      · exact h' a' (by rw [w642711 ha']; exact q)

lemma w171123 : (v777704 (w475379 E (g :: w648733) A B a ≠ none) : F) =
    v777704 (w571671 E g A B a) + v777704 (w475379 E w648733 (w256529 E g A B) (w834943 E g A B) a ≠ none) := by
  by_cases hh : w571671 E g A B a <;> simp [w808775, w642711, w637393, hh]

lemma w406590 [Fintype J] (u : J → F) : w043798 (fun _ => 1) (w475379 E (g :: w648733) A B) u (some s) =
    v777704 (w571671 E g A B (g.symm s)) * u (g.symm s) +
      w043798 (fun _ => 1) (w475379 E w648733 (w256529 E g A B) (w834943 E g A B)) u (some s) := by
  simp only [w043798]
  rw [← w967944 (g.symm s) fun j => (v777704 (w571671 E g A B j) : F) * u j, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hh : w571671 E g A B j <;> simp [w808775, w642711, w637393, hh, Equiv.eq_symm_apply]
end

lemma w757597 {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → w654877}
    (h : ∀ k, w516496 s fun x : ι ⊕ κ → F => v777704 (x (.inr k) = G (fun i => x (.inl i)) k))
    (h' : w516496 s' Φ) : w516496 (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) := by
  exact w523590.use (g := G) (w987486 (w624417 h) fun _ => w279204 funext_iff) h'

lemma w547629 {w496529 : Type} (L : Finset w496529) : ∀ {ι : Type} {o a b : (ι → F) → F}
    {f f' : (ι → F) → w496529 → F}, w843220 o → w843220 a → w843220 b → (∀ t, w843220 (f · t)) → (∀ t, w843220 (f' · t)) →
    w516496 (129 * #L + 1) fun x => v777704 (o x = v777704 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι o a b f f' ho ha hb _ _
    exact (w722664 ho ha hb fun o a b => o = v777704 (a = 1 ∧ b = 1)).mono (by simp)
      fun x => w279204 (by simp)
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    refine (w757597 (κ := Unit) (G := fun x _ => v777704 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t))
      (fun _ => ih (w843220.v910903 _) (ha.w876644 Sum.inl) (hb.w876644 Sum.inl) (fun t => (hf t).w876644 Sum.inl)
        fun t => (hf' t).w876644 Sum.inl)
      (w817915 (ho.w876644 Sum.inl) (w843220.v910903 (.inr ())) ((hf t).w876644 Sum.inl) ((hf' t).w876644 Sum.inl)
        fun o w c c' => o = w * v777704 (c = c'))).mono
      (by simp [card_insert_of_notMem ht] <;> omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, w123454]
    congr 2
    exact w279204 (by rw [forall_mem_insert]; tauto)

variable {J w496529 Kv : Type} [Fintype J] [Fintype w496529] [Fintype Kv]

lemma w405627 (w648733 : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F}
    {f f' : (ι → F) → J → w496529 → F} {u o : (ι → F) → J → Kv → F}, (∀ a, w843220 (A · a)) →
    (∀ s, w843220 (B · s)) → (∀ a, w843220 (m · a)) → (∀ a t, w843220 (f · a t)) → (∀ s t, w843220 (f' · s t)) →
    (∀ a v, w843220 (u · a v)) → (∀ s v, w843220 (o · s v)) →
    w516496 ((400 * w648733.length + 1) * (card J * (card w496529 + card Kv + 1))) fun x =>
      v777704 ((∀ a, m x a = v777704 (w475379 (fun a s => ∀ t, f x a t = f' x s t) w648733 (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v =
          w043798 (fun _ => 1) (w475379 (fun a s => ∀ t, f x a t = f' x s t) w648733 (A x) (B x)) (u x · v)
            (some s)) := by
  induction w648733 with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    exact (w782360 (w624417 fun a => w722664 (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (w624417 fun s => w624417 fun v => w722664 (ho s v) (ho s v) (ho s v) fun c _ _ => c = 0)).mono
      (by simp only [List.length_nil]; nlinarith [Nat.zero_le (card J * card w496529)])
      fun x => by simp [w475379, w043798]
  | cons g w648733 ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have key : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    refine (w757597 (κ := J)
      (G := fun x a => v777704 (w571671 (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => w987486 (w547629 univ (w843220.v910903 (Sum.inr a))
        ((hA a).w876644 Sum.inl) ((hB (g a)).w876644 Sum.inl) (fun t => (hf a t).w876644 Sum.inl)
        fun t => (hf' (g a) t).w876644 Sum.inl) fun x => by simp [w571671])
      (w757597 (s := 128) (G := fun (y : ι ⊕ J → F) => let x := fun i => y (.inl i)
          Sum.elim (Sum.elim (fun a => A x a + y (.inr a)) fun s => B x s + y (.inr (g.symm s)))
            (Sum.elim (fun a => m x a + y (.inr a)) fun p : J × Kv =>
              o x p.1 p.2 + y (.inr (g.symm p.1)) * u x (g.symm p.1) p.2))
        (fun k => ?_) (ih (fun a => w843220.v910903 (.inr (.inl (.inl a))))
          (fun s => w843220.v910903 (.inr (.inl (.inr s))))
          (fun a => w843220.v910903 (.inr (.inr (.inl a)))) (fun a t => ((hf a t).w876644 Sum.inl).w876644 Sum.inl)
          (fun s t => ((hf' s t).w876644 Sum.inl).w876644 Sum.inl)
          (fun a v => ((hu a v).w876644 Sum.inl).w876644 Sum.inl)
          fun s v => w843220.v910903 (.inr (.inr (.inr (s, v))))))).mono ?_ fun x => ?_
    · rcases k with (a | s) | a | ⟨s, v⟩
      · exact w550935 (w722664 (w843220.v910903 _) (((hA a).w876644 Sum.inl).w876644 Sum.inl) (w843220.v910903 _)
          fun c a h => c = a + h) (by norm_num)
      · exact w550935 (w722664 (w843220.v910903 _) (((hB s).w876644 Sum.inl).w876644 Sum.inl) (w843220.v910903 _)
          fun c b h => c = b + h) (by norm_num)
      · exact w550935 (w722664 (w843220.v910903 _) (((hm a).w876644 Sum.inl).w876644 Sum.inl) (w843220.v910903 _)
          fun c a h => c = a + h) (by norm_num)
      · exact w817915 (w843220.v910903 _) (((ho s v).w876644 Sum.inl).w876644 Sum.inl) (w843220.v910903 _)
          (((hu (g.symm s) v).w876644 Sum.inl).w876644 Sum.inl) fun c o h w => c = o + h * w
    · simp only [List.length_cons, Fintype.card_sum, Fintype.card_prod, card_univ]
      nlinarith [Nat.zero_le (card J * card w496529), Nat.zero_le (card J * card Kv)]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      refine w279204 (and_congr (forall_congr' fun a => ?_)
        (forall_congr' fun s => forall_congr' fun v => ?_))
      · rw [w171123]; exact key _ _ _
      · rw [w406590]; exact key _ _ _

end w163636

open w163636 in
theorem w736204 : ∃ c, ∀ (J w496529 Kv : Type) [Fintype J] [Fintype w496529] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option w496529 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : w496529 → F),
        q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤
          card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤
          card J) ∧
      w516496 (c * q ^ 2 * card J * (card w496529 + card Kv + 1))
        fun x : Bool × J × Option w496529 ⊕ J ⊕ Bool × J × Kv → F =>
        v777704 ((∀ a, x (.inr (.inl a)) = v777704 (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = w043798 (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J w496529 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := w796764 (J := J) q
  refine ⟨fun k => w475379 (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) (fun s => k (true, s, none)), fun k a b s h h' => w100261 h h',
    fun k a s h => w322001 h, fun k γ => ?_, ?_⟩
  · by_contra! hc
    obtain ⟨r, a, ha, hs⟩ := hg _ _ hc.1 hc.2
    simp only [mem_filter, mem_univ, true_and] at ha hs
    exact w059723 (a := a) (s := g r a) ha.1
      hs.1 (fun t => (ha.2.1 t).trans (hs.2.1 t).symm) ha.2.2 hs.2.2 (g r) (by simp) rfl
  · have h2 := Nat.le_mul_of_pos_left (card J * (card w496529 + card Kv + 1)) (Nat.one_le_pow 2 q hq)
    refine (w405627 (ι := Bool × J × Option w496529 ⊕ J ⊕ Bool × J × Kv) (List.ofFn g)
      (fun a => w843220.v910903 (.inl (false, a, none))) (fun s => w843220.v910903 (.inl (true, s, none)))
      (fun a => w843220.v910903 (.inr (.inl a))) (fun a t => w843220.v910903 (.inl (false, a, some t)))
      (fun s t => w843220.v910903 (.inl (true, s, some t))) (fun a v => w843220.v910903 (.inr (.inr (false, a, v))))
      fun s v => w843220.v910903 (.inr (.inr (true, s, v)))).mono ?_ fun _ => rfl
    rw [List.length_ofFn]; nlinarith

end
end w357961.v810778
