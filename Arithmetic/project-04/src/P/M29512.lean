module

public import P.M08877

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

def o097893 {α : Type} [Fintype α] (p : α → Prop) : ℕ := #{x | p x}
lemma w831099 {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : o097893 p = #{x | p x} := by
  unfold o097893; congr
lemma w088442 {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : o097893 p = ∑ x, if p x then 1 else 0 := by
  rw [w831099, card_filter]
lemma w841574 {α : Type} [Fintype α] (p : α → Prop) [Fintype {x // p x}] : o097893 p = card {x // p x} :=
  (Fintype.card_of_subtype _ (by simp)).symm
lemma w280887 {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {q : β → Prop} (f : β → α)
    (h : ∀ a, p a → ∃ b, q b ∧ f b = a) : o097893 p ≤ o097893 q :=
  card_le_card_of_surjOn f fun a ha => by simpa using h a (by simpa using ha)
@[simp] lemma w501668 {α : Type} [Fintype α] : o097893 (fun _ : α => True) = card α := by simp [o097893]
@[simp] lemma w700236 {α : Type} [Fintype α] : o097893 (fun _ : α => False) = 0 := by simp [o097893]
lemma w404999 {α β : Type} (x : α ⊕ β) : (∃ a, x = .inl a) ∨ ∃ b, x = .inr b := by cases x <;> simp

structure w614186 where
  W : Type
  [w674330 : Fintype W] [w399631 : Zero W]
  w588642 : ∀ Λ : Type, ((Λ → W) → w654877) → Prop
  w876644 : ∀ {Λ Λ' f}, w588642 Λ f → ∀ r : Λ → Option Λ', w588642 Λ' fun a => f fun i => (r i).elim 0 a
  eq : ∀ {Λ} (i j : Λ), w588642 Λ fun a => v777704 (a i = a j)
  w220534 : ∀ {Λ} (c : w654877), c = 0 ∨ c = 1 → w588642 Λ fun _ => c
attribute [instance] w614186.w674330 w614186.w399631
variable {𝓦 : w614186} {Λ Λ' ι V P J : Type} [Fintype V] {N N' : ℕ} {en : P → Bool → V} {n n' : P → ℕ}
  {g g' : (V → Λ → 𝓦.W) → w654877}
lemma w614186.comp {f} (h : 𝓦.w588642 Λ f) (r : Λ → Λ') : 𝓦.w588642 Λ' fun a => f fun i => a (r i) :=
  𝓦.w876644 h fun i => some (r i)

def v133105 (en : P → Bool → V) (k : P ⊕ V) (v : V) : Prop := k.elim (fun p => ∃ b, en p b = v) (· = v)
def w765278 (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (g : (V → Λ → 𝓦.W) → w654877) : Prop :=
  ∃ (Θ C : Type) (_ : Fintype Θ) (_ : Fintype C) (k : Θ → P ⊕ V) (h : C → V) (A : C → (Λ ⊕ Θ → 𝓦.W) → w654877),
    card Θ + card C ≤ N ∧ (∀ p, o097893 (k · = .inl p) ≤ n p) ∧ (∀ c, 𝓦.w588642 _ (A c)) ∧
    (∀ c x θ θ', (∀ t, v133105 en (k t) (h c) → θ t = θ' t) → A c (Sum.elim x θ) = A c (Sum.elim x θ')) ∧
    ∀ x, g x = ∑ θ : Θ → 𝓦.W, ∏ c, A c (Sum.elim (x (h c)) θ)

lemma w765278.mono (h : w765278 N en n g) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) : w765278 N' en n' g := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3⟩ := h
  exact ⟨Θ, C, _, _, k, h, A, h1.trans hc, fun p => (h2 p).trans (hn p), h3⟩
lemma w765278.congr (h : w765278 N en n g) (e : ∀ x, g' x = g x) : w765278 N en n g' := by rwa [funext e]
lemma w765278.v227210 [Fintype ι] {g : ι → (V → Λ → 𝓦.W) → w654877} {n : ι → P → ℕ} {N : ι → ℕ}
    (h : ∀ i, w765278 (N i) en (n i) (g i)) : w765278 (∑ i, N i) en (fun p => ∑ i, n i p) fun x => ∏ i, g i x := by
  choose Θ C w674330 w399631 k h A h1 h2 h3 h4 h5 using h
  have e : ∀ i (x : Λ → 𝓦.W) (θ : (Σ i, Θ i) → 𝓦.W), (fun j => Sum.elim x θ (Sum.map id (Sigma.mk i) j))
      = Sum.elim x fun t => θ ⟨i, t⟩ := fun i x θ => by ext (j | j) <;> rfl
  refine ⟨Σ i, Θ i, Σ i, C i, inferInstance, inferInstance, fun t => k t.1 t.2, fun t => h t.1 t.2,
    fun c y => A c.1 c.2 fun j => y (j.map id (Sigma.mk c.1)), ?_, fun p => ?_,
    fun c => w614186.comp (h3 _ _) _, fun v x θ θ' H => ?_, fun x => ?_⟩
  · simp only [Fintype.card_sigma, ← sum_add_distrib]; exact sum_le_sum fun i _ => h1 i
  · rw [w088442, Fintype.sum_sigma]
    exact sum_le_sum fun i _ => w088442 (fun t => k i t = .inl p) ▸ h2 i p
  · simp only [e]; exact h4 _ _ _ _ _ fun t b => H ⟨_, t⟩ b
  · simp only [h5, ← w161527, e, Fintype.prod_sigma]
lemma w765278.mul (h : w765278 N en n g) (h' : w765278 N' en n' g') :
    w765278 (N + N') en (fun p => n p + n' p) fun x => g x * g' x := by
  simpa using w765278.v227210 (ι := Bool) (g := fun b => cond b g g') (n := fun b => cond b n n')
    (N := fun b => cond b N N') (by rintro (_ | _); exacts [h', h])
lemma w765278.v807956 (v : V) {f : (Λ → 𝓦.W) → w654877} (h : 𝓦.w588642 _ f) : w765278 1 en n fun x => f (x v) :=
  ⟨Empty, Unit, inferInstance, inferInstance, Empty.elim, fun _ => v, fun _ w => f fun i => w (.inl i),
    by simp, by simp [o097893], fun _ => w614186.comp h _, fun _ _ _ _ _ => rfl, fun x => by simp⟩
lemma w765278.w953038 [Fintype Λ'] {g : (V → Λ ⊕ Λ' → 𝓦.W) → w654877} (h : w765278 N en n g) (hm : Λ' → V) :
    w765278 (card Λ' + N) en n fun x => ∑ y : Λ' → 𝓦.W, g fun v => Sum.elim (x v) fun l => if hm l = v then y l else 0 := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Λ' ⊕ Θ, C, inferInstance, _, Sum.elim (fun l => .inr (hm l)) k, h, fun c w => A c (Sum.elim (Sum.elim
    (fun i => w (.inl i)) fun l => if hm l = h c then w (.inr (.inl l)) else 0) fun t => w (.inr (.inr t))),
    by simp; omega, fun p => le_trans (w280887 Sum.inr (by simp)) (h2 p), fun c => ?_, fun c x θ θ' H => ?_, fun x => ?_⟩
  · convert 𝓦.w876644 (Λ' := Λ ⊕ Λ' ⊕ Θ) (h3 c) (Sum.elim (Sum.elim (fun i => some (.inl i)) fun l => if hm l = h c then
      some (.inr (.inl l)) else none) fun t => some (.inr (.inr t))) using 3 with w
    ext ((i | l) | t) <;> simp; split_ifs <;> rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h4 c _ _ _ fun t => H (.inr t)]
    congr 3; ext l; split_ifs with e; exacts [H (.inl l) e, rfl]
  · simp only [h5, w968454]; rfl
lemma w765278.split {P' : Type} [Fintype P'] {m : ℕ} {e : Bool → V} {n' : P' → ℕ}
    (h : w765278 N (fun _ : Unit => e) (fun _ => m) g) (hm : m ≤ ∑ p, n' p) : w765278 N (fun _ : P' => e) n' g := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ : Nonempty ({t // k t = .inl ()} ↪ Σ p, Fin (n' p)) := Function.Embedding.nonempty_of_card_le
    (by simpa [← w841574] using (h2 ()).trans hm)
  obtain ⟨k', a, b⟩ : ∃ k' : Θ → P' ⊕ V, (∀ t v, k t = .inr v → k' t = .inr v) ∧
      ∀ t e, k' t = .inl (f ⟨t, e⟩).1 := by
    choose k' hk using fun t => show ∃ u : P' ⊕ V, (∀ v, k t = .inr v → u = .inr v) ∧ ∀ e, u = .inl (f ⟨t, e⟩).1 by
      rcases w404999 (k t) with ⟨_, e⟩ | ⟨v, e⟩
      exacts [⟨.inl (f ⟨t, e⟩).1, by simp [e], fun _ => rfl⟩, ⟨.inr v, by simp [e], by simp [e]⟩]
    exact ⟨k', fun t => (hk t).1, fun t => (hk t).2⟩
  refine ⟨Θ, C, _, _, k', h, A, h1, fun p => ?_, h3, fun c x θ θ' H => h4 _ _ _ _ fun t ht => H t ?_, h5⟩
  · refine le_trans (w280887 (q := fun t => (f t).1 = p) Subtype.val fun t ht => ?_)
      (le_trans (card_le_card_of_injOn (t := univ.image (Sigma.mk p)) f (fun t ht => ?_)
      f.injective.injOn) (card_image_le.trans (by simp)))
    · rcases e : k t with _ | v
      · exact ⟨⟨t, e⟩, by simpa [b t e] using ht, rfl⟩
      · simp [a t v e] at ht
    · obtain rfl : (f t).1 = p := by simpa using ht
      simp
  · rcases e : k t with _ | v <;> rw [e] at ht
    exacts [b t e ▸ ht, a t v e ▸ ht]

def w696482 (𝓦 : w614186) (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (a b : J → V) : Prop :=
  ∀ (Λ : Type) (cl w995636 : J → Λ), w765278 N en n fun x : V → Λ → 𝓦.W => v777704 (∀ j, x (a j) (cl j) = x (b j) (w995636 j))
variable {a b c : J → V} [Fintype J]
lemma w696482.mono (h : w696482 𝓦 N en n a b) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) : w696482 𝓦 N' en n' a b :=
  fun _ _ _ => (h _ _ _).mono hc hn
lemma w696482.trans (h : w696482 𝓦 N en n a b) (h' : w696482 𝓦 N' en n' b c) :
    w696482 𝓦 (card J + (N + N')) en (fun p => n p + n' p) a c := fun Λ cl w995636 =>
  (((h _ (fun j => .inl (cl j)) .inr).mul (h' _ .inr fun j => .inl (w995636 j))).w953038 b).congr fun x => by
    simp only [Sum.elim_inl, Sum.elim_inr, if_true, w123454]
    exact (w828571 (fun y h j => (h.1 j).trans (h.2 j)) fun h =>
      ⟨_, ⟨h, fun _ => rfl⟩, fun y h => funext h.2⟩).symm
lemma w696482.v859438 (k : J → Option P) (hk : ∀ j, (k j).elim (a j = b j) fun p => ∃ o o', en p o = a j ∧ en p o' = b j) :
    w696482 𝓦 (3 * card J) en (fun p => o097893 (k · = some p)) a b := fun Λ cl w995636 => by
  refine ⟨J, J × Bool, _, inferInstance, fun j => (k j).elim (.inr (a j)) .inl, fun c => cond c.2 a b c.1,
    fun c w => v777704 (w (.inl (cond c.2 cl w995636 c.1)) = w (.inr c.1)), by simp; omega, fun p => le_of_eq ?_,
    fun c => 𝓦.eq .., fun c x θ θ' H => ?_, fun x => ?_⟩
  · congr! 2 with j; dsimp only; cases k j <;> simp
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [H]
    have := hk c.1
    rcases c with ⟨j, _ | _⟩ <;> dsimp only at * <;> generalize k j = o at * <;> cases o <;>
      simp only [v133105, Option.elim, Sum.elim_inl, Sum.elim_inr, cond] at * <;> grind
  · simp only [w781523, Prod.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond]
    exact (w828571 (fun y h j => (h j).2.trans (h j).1.symm) fun h =>
      ⟨_, fun j => ⟨rfl, h j⟩, fun y h => funext fun j => (h j).1.symm⟩).symm

def w197049 {U C : Type} [Fintype U] [Fintype C] {z : ℕ} (N : ℕ) (en : P → Bool → V) (n : P → ℕ)
    (g : (V → Λ → 𝓦.W) → w654877) (cl : P × Fin z → U) (lv : V → U → Prop) (op : V → C → (Λ ⊕ U → 𝓦.W) → w654877) : Prop :=
  (∀ v c, 𝓦.w588642 _ (op v c)) ∧ ∑ v, (o097893 (lv v) + o097893 (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : V → U → 𝓦.W, (∏ v, v777704 (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * v777704 (w265480 en n fun v s => y v (cl s))

lemma w765278.v651521 [Fintype P] {z Z : ℕ} (h : w765278 N en n g) (hn : ∀ p, n p ≤ z) (w512847 : N ≤ Z) :
    ∃ lv, ∃ op : V → Fin Z → _, w197049 (U := P × Fin z ⊕ Fin Z) (card V * N) en n g Sum.inl lv op := by
  haveI := Val.v509967
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ : Nonempty (Θ ↪ Fin Z) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f'⟩ : Nonempty (C ↪ Fin Z) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hr : ∀ t p, k t = .inl p → v857391 (k · = .inl p) t < n p := fun t p e =>
    (w860225 (S := (k · = .inl p)) e).trans_le (h2 p)
  choose e a1 a2 using fun t => show ∃ u : P × Fin z ⊕ Fin Z, (∀ v, k t = .inr v → u = .inr (f t)) ∧
      ∀ p (e : k t = .inl p), u = .inl (p, ⟨_, (hr t p e).trans_le (hn p)⟩) by
    rcases w404999 (k t) with ⟨p, e⟩ | ⟨v, e⟩
    exacts [⟨.inl (p, ⟨_, (hr t p e).trans_le (hn p)⟩), by simp [e], fun _ h => by
      cases e.symm.trans h; rfl⟩, ⟨.inr (f t), by simp, by simp [e]⟩]
  have he : e.Injective := fun t t' H => by
    rcases b : k t with p | v <;> rcases b' : k t' with p' | v'
    · rw [a2 _ _ b, a2 _ _ b'] at H
      obtain ⟨rfl, H⟩ := Prod.ext_iff.1 (Sum.inl.inj H)
      exact w165958 b b' (congrArg Fin.val H)
    · simp [a2 _ _ b, a1 _ _ b'] at H
    · simp [a1 _ _ b, a2 _ _ b'] at H
    · simpa [a1 _ _ b, a1 _ _ b'] using H
  let Q : V → _ → Prop := fun v s => ∃ t, e t = s ∧ v133105 en (k t) v
  refine ⟨Q, fun v => Function.extend f' (fun c w => if h c = v then A c fun j => w (j.map id e) else 1) 1,
    fun v c => ?_, sum_le_card_nsmul _ _ _ fun v _ => le_trans (add_le_add ?_ ?_) h1, fun x => ?_⟩
  · simp only [Function.extend_def]; split_ifs
    exacts [w614186.comp (h3 _) _, 𝓦.w220534 1 (.inr rfl), 𝓦.w220534 1 (.inr rfl)]
  · exact (w280887 e fun u ⟨t, a, _⟩ => ⟨t, trivial, a⟩).trans_eq w501668
  · exact (w280887 f' fun u hu => by_contra fun hh =>
      hu (Function.extend_apply' _ _ _ (by simpa using hh))).trans_eq w501668
  let Y : (Θ → 𝓦.W) → V → _ → 𝓦.W := fun θ v s => if Q v s then Function.extend e θ 0 s else 0
  have hY : ∀ θ t v, v133105 en (k t) v → Y θ v (e t) = θ t := fun θ t v b => by
    simp only [Y]; rw [if_pos ⟨t, rfl, b⟩, he.extend_apply]
  let w573381 : Θ → V := fun t => (k t).elim (en · true) id
  have w136914 : ∀ t, v133105 en (k t) (w573381 t) := fun t => by
    simp only [w573381]; cases k t; exacts [⟨true, rfl⟩, rfl]
  rw [h5]
  refine Fintype.sum_of_injective Y (fun θ θ' h => funext fun t => by
    rw [← hY θ t _ (w136914 t), h, hY _ _ _ (w136914 t)]) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra w713276
    have w747348 := w703454 (right_ne_zero_of_mul w713276)
    have w583709 := fun v => w703454 (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul w713276) v (mem_univ v)))
    refine hy ⟨fun t => y (w573381 t) (e t), funext₂ fun v s => ?_⟩
    by_cases hQ : Q v s
    · obtain ⟨t, rfl, b⟩ := hQ
      rw [hY _ _ _ b]
      rcases q : k t with p | u <;> simp only [w573381, q] at b ⊢
      · obtain ⟨_ | _, rfl⟩ := b
        exacts [a2 _ _ q ▸ (w747348 p _ (hr t p q)).symm, rfl]
      · cases b; rfl
    · simp only [Y, if_neg hQ]; exact (w583709 v s hQ).symm
  · have w747348 : w265480 en n fun v s => Y θ v (.inl s) := fun p j _ => by
      by_cases ht : ∃ t, e t = .inl (p, j)
      · obtain ⟨t, ht⟩ := ht
        rcases q : k t with p' | u
        · obtain rfl : p' = p := by simp [a2 _ _ q] at ht; exact ht.1
          simp only [← ht]; rw [hY, hY] <;> exact q ▸ ⟨_, rfl⟩
        · simp [a1 _ _ q] at ht
      · simp only [Y]; rw [if_neg, if_neg] <;> exact fun ⟨t, h, _⟩ => ht ⟨t, h⟩
    simp only [w747348, w841908, mul_one]
    rw [prod_congr rfl fun (v : V) _ => by
      rw [w279204 (iff_true_intro fun s hs => by simp [Y, hs]), w841908, one_mul], prod_comm]
    refine Fintype.prod_of_injective f' f'.injective _ _ (fun c hc => by
      simp [Function.extend_apply' _ _ _ hc]) fun c => ?_
    simp only [f'.injective.extend_apply, prod_ite_eq, mem_univ, if_true]
    rw [h4 c _ θ (fun t => Y θ (h c) (e t)) fun t b => (hY _ _ _ b).symm]
    congr 1; ext (j | j) <;> rfl
end
end w357961.v810778.v900361
