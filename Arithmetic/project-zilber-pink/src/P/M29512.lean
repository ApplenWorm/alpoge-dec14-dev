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
lemma w088442 {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    o097893 p = ∑ x, if p x then 1 else 0 := by
  rw [w831099, card_filter]
lemma w841574 {α : Type} [Fintype α] (p : α → Prop) [Fintype {x // p x}] :
    o097893 p = card {x // p x} := by
  rw [o097893, Fintype.card_of_subtype] <;> simp
lemma w280887 {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {q : β → Prop} (f : β → α)
    (h : ∀ a, p a → ∃ b, q b ∧ f b = a) : o097893 p ≤ o097893 q :=
  card_le_card_of_surjOn f fun a ha => by simpa using h a (by simpa using ha)
@[simp] lemma w501668 {α : Type} [Fintype α] : o097893 (fun _ : α => True) = card α := by
  simp [o097893]
@[simp] lemma w700236 {α : Type} [Fintype α] : o097893 (fun _ : α => False) = 0 := by
  simp [o097893]
lemma w404999 {α β : Type} (x : α ⊕ β) : (∃ a, x = .inl a) ∨ ∃ b, x = .inr b := by
  cases x <;> simp

structure w614186 where
  W : Type
  [w674330 : Fintype W] [w399631 : Zero W]
  w588642 : ∀ Λ : Type, ((Λ → W) → w654877) → Prop
  w876644 : ∀ {Λ Λ' f}, w588642 Λ f → ∀ r : Λ → Option Λ', w588642 Λ' fun a => f fun i => (r i).elim 0 a
  eq : ∀ {Λ} (i j : Λ), w588642 Λ fun a => v777704 (a i = a j)
  w220534 : ∀ {Λ} (c : w654877), c = 0 ∨ c = 1 → w588642 Λ fun _ => c
attribute [instance] w614186.w674330 w614186.w399631
variable {𝓦 : w614186} {Λ Λ' ι V P J : Type} [Fintype V] {N N' : ℕ} {en : P → Bool → V}
  {n n' : P → ℕ} {g g' : (V → Λ → 𝓦.W) → w654877}
lemma w614186.comp {f} (h : 𝓦.w588642 Λ f) (r : Λ → Λ') : 𝓦.w588642 Λ' fun a => f fun i => a (r i) :=
  𝓦.w876644 h (some ∘ r)

def v133105 (en : P → Bool → V) (k : P ⊕ V) (v : V) : Prop :=
  k.elim (fun p => ∃ b, en p b = v) (· = v)
def w765278 (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (g : (V → Λ → 𝓦.W) → w654877) : Prop :=
  ∃ (Θ C : Type) (_ : Fintype Θ) (_ : Fintype C) (k : Θ → P ⊕ V) (h : C → V)
    (A : C → (Λ ⊕ Θ → 𝓦.W) → w654877),
    card Θ + card C ≤ N ∧ (∀ p, o097893 (k · = .inl p) ≤ n p) ∧ (∀ c, 𝓦.w588642 _ (A c)) ∧
    (∀ c x θ θ', (∀ t, v133105 en (k t) (h c) → θ t = θ' t) →
      A c (Sum.elim x θ) = A c (Sum.elim x θ')) ∧
    ∀ x, g x = ∑ θ : Θ → 𝓦.W, ∏ c, A c (Sum.elim (x (h c)) θ)

lemma w765278.mono (h : w765278 N en n g) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) : w765278 N' en n' g :=
  let ⟨Θ, C, i, i', k, hh, A, h1, h2, h3⟩ := h
  ⟨Θ, C, i, i', k, hh, A, h1.trans hc, fun p => (h2 p).trans (hn p), h3⟩
lemma w765278.congr (h : w765278 N en n g) (e : ∀ x, g' x = g x) : w765278 N en n g' :=
  let ⟨Θ, C, i, i', k, hh, A, h1, h2, h3, h4, h5⟩ := h
  ⟨Θ, C, i, i', k, hh, A, h1, h2, h3, h4, fun x => (e x).trans (h5 x)⟩
lemma w765278.v227210 [Fintype ι] {g : ι → (V → Λ → 𝓦.W) → w654877} {n : ι → P → ℕ} {N : ι → ℕ}
    (h : ∀ i, w765278 (N i) en (n i) (g i)) :
    w765278 (∑ i, N i) en (fun p => ∑ i, n i p) fun x => ∏ i, g i x := by
  unfold w765278 at h
  choose Θ C _ _ k hh A h1 h2 h3 h4 h5 using h
  refine ⟨Σ i, Θ i, Σ i, C i, inferInstance, inferInstance, fun t => k t.1 t.2,
    fun c => hh c.1 c.2, fun c a => A c.1 c.2 (a ∘ Sum.map id (Sigma.mk c.1)), ?_, fun p => ?_,
    fun c => w614186.comp (h3 c.1 c.2) _, fun c x θ θ' e => ?_, fun x => ?_⟩
  · simpa [← sum_add_distrib] using sum_le_sum fun i _ => h1 i
  · simp only [w088442, Fintype.sum_sigma] at h2 ⊢; exact sum_le_sum fun i _ => h2 i p
  · simp only [Sum.elim_comp_map, Function.comp_id]; exact h4 _ _ x _ _ fun t ht => e ⟨_, t⟩ ht
  · simp only [h5, Fintype.prod_sigma, ← w161527, Sum.elim_comp_map, Function.comp_id]; rfl
lemma w765278.mul (h : w765278 N en n g) (h' : w765278 N' en n' g') :
    w765278 (N + N') en (fun p => n p + n' p) fun x => g x * g' x := by
  refine ((w765278.v227210 (ι := Bool) (N := fun b => cond b N N') (n := fun b => cond b n n')
    (g := fun b => cond b g g') fun b => ?_).mono (by simp)
    fun p => by simp).congr fun x => by simp
  cases b; exacts [h', h]
lemma w765278.v807956 (v : V) {f : (Λ → 𝓦.W) → w654877} (h : 𝓦.w588642 _ f) : w765278 1 en n fun x => f (x v) := by
  exact ⟨Empty, Unit, inferInstance, inferInstance, nofun, fun _ => v, fun _ a => f (a ∘ .inl),
    by simp, fun p => by simp [o097893], fun _ => w614186.comp h _, fun _ _ _ _ _ => rfl, fun x => by simp⟩
lemma w765278.w953038 [Fintype Λ'] {g : (V → Λ ⊕ Λ' → 𝓦.W) → w654877} (h : w765278 N en n g) (hm : Λ' → V) :
    w765278 (card Λ' + N) en n fun x => ∑ y : Λ' → 𝓦.W,
      g fun v => Sum.elim (x v) fun l => if hm l = v then y l else 0 := by
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  let R (c : C) : (Λ ⊕ Λ') ⊕ Θ → Option (Λ ⊕ (Λ' ⊕ Θ)) := Sum.elim (Sum.elim (some ∘ .inl)
    fun l => if hm l = hh c then some (.inr (.inl l)) else none) (some ∘ .inr ∘ .inr)
  have hR (c x θ) : A c (fun i => (R c i).elim 0 (Sum.elim x θ)) =
      A c (Sum.elim (Sum.elim x fun l => if hm l = hh c then θ (.inl l) else 0) (θ ∘ .inr)) :=
    congrArg (A c) (funext fun i => by
      rcases i with (l | l) | t <;> simp [R] <;> split_ifs <;> rfl)
  refine ⟨Λ' ⊕ Θ, C, inferInstance, inferInstance, Sum.elim (fun l => .inr (hm l)) k, hh,
    fun c a => A c fun i => (R c i).elim 0 a, by simp; omega, fun p => ?_,
    fun c => 𝓦.w876644 (h3 c) (R c), fun c x θ θ' hθ => ?_, fun x => ?_⟩
  · exact (w280887 Sum.inr fun t ht => by cases t <;> simp_all).trans (h2 p)
  · beta_reduce; rw [hR, hR, show (fun l => if hm l = hh c then θ (.inl l) else 0) =
      fun l => if hm l = hh c then θ' (.inl l) else 0 from funext fun l => by
        split_ifs with hl; exacts [hθ (.inl l) hl, rfl]]
    exact h4 c _ _ _ fun s hs => hθ (.inr s) hs
  · rw [w968454]; simp only [h5, hR, Sum.elim_inl, Sum.elim_comp_inr]
lemma w765278.split {P' : Type} [Fintype P'] {m : ℕ} {e : Bool → V} {n' : P' → ℕ}
    (h : w765278 N (fun _ : Unit => e) (fun _ => m) g) (hm : m ≤ ∑ p, n' p) :
    w765278 N (fun _ : P' => e) n' g := by
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := {t // k t = .inl ()})
    (β := Σ p, Fin (n' p)) (by simpa [← w841574] using (h2 ()).trans hm)
  refine ⟨Θ, C, _, _, fun t => if ht : k t = .inl () then .inl (f ⟨t, ht⟩).1
    else .inr ((k t).elim (fun _ => e false) id), hh, A, h1, fun p => ?_, h3,
    fun c x θ θ' hθ => h4 c x θ θ' fun t ht => hθ t ?_, h5⟩
  on_goal 2 => cases h : k t <;> simpa [v133105, h] using ht
  refine (w280887 (q := fun s : {t // k t = .inl ()} => (f s).1 = p) Subtype.val
    fun t ht => ?_).trans ?_
  · by_cases h : k t = .inl () <;> simp [h] at ht
    exact ⟨⟨t, h⟩, ht, rfl⟩
  · unfold o097893
    refine (card_le_card_of_injOn f (t := univ.map ⟨Sigma.mk p, sigma_mk_injective⟩)
      (fun s hs => ?_) f.injective.injOn).trans (by simp)
    obtain rfl : (f s).1 = p := by simpa using hs
    exact mem_map.2 ⟨(f s).2, mem_univ _, rfl⟩

def w696482 (𝓦 : w614186) (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (a b : J → V) : Prop :=
  ∀ (Λ : Type) (cl w995636 : J → Λ),
    w765278 N en n fun x : V → Λ → 𝓦.W => v777704 (∀ j, x (a j) (cl j) = x (b j) (w995636 j))
variable {a b c : J → V} [Fintype J]
lemma w696482.mono (h : w696482 𝓦 N en n a b) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) :
    w696482 𝓦 N' en n' a b :=
  fun Λ cl w995636 => (h Λ cl w995636).mono hc hn
lemma w696482.trans (h : w696482 𝓦 N en n a b) (h' : w696482 𝓦 N' en n' b c) :
    w696482 𝓦 (card J + (N + N')) en (fun p => n p + n' p) a c := by
  intro Λ cl w995636
  refine (((h (Λ ⊕ J) (.inl ∘ cl) .inr).mul (h' (Λ ⊕ J) .inr (.inl ∘ w995636))).w953038 b).congr
    fun x => ?_
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, w123454]
  exact (w828571 (fun y hy j => (hy.1 j).trans (hy.2 j)) fun hp =>
    ⟨fun j => x (a j) (cl j), ⟨fun j => rfl, hp⟩, fun y hy => funext fun j => (hy.1 j).symm⟩).symm
lemma w696482.v859438 (k : J → Option P)
    (hk : ∀ j, (k j).elim (a j = b j) fun p => ∃ o o', en p o = a j ∧ en p o' = b j) :
    w696482 𝓦 (3 * card J) en (fun p => o097893 (k · = some p)) a b := by
  intro Λ cl w995636
  refine ⟨J, J × Bool, inferInstance, inferInstance, fun j => (k j).elim (.inr (a j)) .inl,
    fun c => if c.2 then a c.1 else b c.1,
    fun c y => v777704 (y (.inl (if c.2 then cl c.1 else w995636 c.1)) = y (.inr c.1)),
    by simp; omega,
    fun p => w280887 id fun j hj => ⟨j, by cases h : k j <;> simp_all, rfl⟩, fun c => 𝓦.eq _ _,
    fun c x θ θ' hθ => ?_, fun x => ?_⟩
  · obtain ⟨j, o⟩ := c
    refine congrArg (fun w => v777704 (x (if o then cl j else w995636 j) = w)) (hθ j ?_)
    beta_reduce
    cases h : k j <;> have := hk j <;>
      simp only [h, Option.elim_none, Option.elim_some] at this ⊢
    · cases o <;> simp [v133105, this]
    · obtain ⟨u, u', hu, hu'⟩ := this
      cases o; exacts [⟨u', hu'⟩, ⟨u, hu⟩]
  · simp only [Sum.elim_inl, Sum.elim_inr, w781523]
    exact (w828571 (fun θ hθ j => (hθ (j, true)).trans (hθ (j, false)).symm) fun hp =>
      ⟨fun j => x (a j) (cl j), fun ⟨j, o⟩ => by cases o; exacts [(hp j).symm, rfl],
        fun θ hθ => funext fun j => (hθ (j, true)).symm⟩).symm

def w197049 {U C : Type} [Fintype U] [Fintype C] {z : ℕ} (N : ℕ) (en : P → Bool → V) (n : P → ℕ)
    (g : (V → Λ → 𝓦.W) → w654877) (cl : P × Fin z → U) (lv : V → U → Prop)
    (op : V → C → (Λ ⊕ U → 𝓦.W) → w654877) : Prop :=
  (∀ v c, 𝓦.w588642 _ (op v c)) ∧ ∑ v, (o097893 (lv v) + o097893 (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : V → U → 𝓦.W, (∏ v, v777704 (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * v777704 (w265480 en n fun v s => y v (cl s))

lemma w765278.v651521 [Fintype P] {z Z : ℕ} (h : w765278 N en n g) (hn : ∀ p, n p ≤ z) (w512847 : N ≤ Z) :
    ∃ lv, ∃ op : V → Fin Z → _,
      w197049 (U := P × Fin z ⊕ Fin Z) (card V * N) en n g Sum.inl lv op := by
  haveI : Val := Val.v509967
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Θ) (β := Fin Z) (by simp; omega)
  obtain ⟨f'⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := Fin Z) (by simp; omega)
  have hr (t p) (ht : k t = .inl p) : v857391 (k · = .inl p) t < n p :=
    (w860225 (S := (k · = .inl p)) ht).trans_le (h2 p)
  let e (t : Θ) : P × Fin z ⊕ Fin Z := (k t).elim (fun p =>
    if h : v857391 (k · = .inl p) t < n p then .inl (p, ⟨_, h.trans_le (hn p)⟩) else .inr (f t))
    fun _ => .inr (f t)
  have he : e.Injective := fun t t' h => by
    rcases ht : k t with p | p <;> rcases ht' : k t' with q | q <;>
      simp [e, ht, ht', hr] at h
    · obtain ⟨rfl, h⟩ := h; exact w165958 (S := (k · = .inl p)) ht ht' h
    · exact h
  let ho t := (k t).elim (en · true) id
  have w059894 (t) : v133105 en (k t) (ho t) := by
    cases h : k t <;> simp [v133105, ho, h]
  let lv v s := ∃ t, e t = s ∧ v133105 en (k t) v
  let Y (θ : Θ → 𝓦.W) v s := if lv v s then Function.extend e θ 0 s else 0
  have w722820 (θ t v) (hi : v133105 en (k t) v) : Y θ v (e t) = θ t :=
    (if_pos (show lv v (e t) from ⟨t, rfl, hi⟩)).trans (he.extend_apply ..)
  let op (v : V) := Function.extend f' (fun c => if hh c = v then fun a => A c (a ∘ Sum.map id e)
    else fun _ => 1) fun _ _ => (1 : w654877)
  refine ⟨lv, op, fun v c' => ?_, (sum_le_card_nsmul univ _ N fun v _ => ?_).trans (by simp),
    fun x => ?_⟩
  · simp only [op, Function.extend_def]
    split_ifs <;> first | exact 𝓦.w220534 1 (.inr rfl) | exact w614186.comp (h3 _) (Sum.map id e)
  · refine (add_le_add (w280887 e (q := fun _ => True) fun s ⟨t, hs, _⟩ => ⟨t, trivial, hs⟩)
      (w280887 f' (q := fun _ => True) fun c' hc => ?_)).trans (by simpa using h1)
    simp only [op, Function.extend_def] at hc
    split_ifs at hc with h <;> first | exact ⟨_, trivial, h.choose_spec⟩ | exact (hc rfl).elim
  rw [h5]
  refine Fintype.sum_of_injective Y (fun θ θ' h => funext fun t => by
    simpa only [w722820 _ _ _ (w059894 t)] using congrFun (congrFun h (ho t)) (e t)) _ _
    (fun y hy => ?_) fun θ => ?_
  · by_contra w713276
    have hG : w265480 en n fun v s => y v (Sum.inl s) :=
      w703454 (K := w654877) fun h0 => w713276 (mul_eq_zero_of_right _ h0)
    refine hy ⟨fun t => y (ho t) (e t), funext fun v => funext fun s => ?_⟩
    by_cases hs : lv v s
    · obtain ⟨t, rfl, hi⟩ := hs
      rw [w722820 _ _ _ hi]
      rcases h : k t with p | p <;> simp only [v133105, ho, h, Sum.elim_inl,
        Sum.elim_inr, id] at hi ⊢
      · obtain ⟨_ | _, rfl⟩ := hi <;> simp only [e, h, Sum.elim_inl, dif_pos (hr _ _ h)]
        exact (hG p _ (hr _ _ h)).symm
      · rw [hi]
    · exact (if_neg hs).trans (w703454 (p := ∀ u, ¬ lv v u → y v u = 0) (K := w654877) (fun h0 =>
        w713276 (mul_eq_zero_of_left (prod_eq_zero (mem_univ v) (by rw [h0, zero_mul])) _)) s hs).symm
  · have hG : w265480 en n fun v s => Y θ v (Sum.inl s) := fun p j _ => by
      refine if_congr ⟨fun ⟨t, h, _⟩ => ⟨t, h, ?_⟩, fun ⟨t, h, _⟩ => ⟨t, h, ?_⟩⟩ rfl rfl <;>
        cases ht : k t <;> simp [e, ht, hr] at h <;> simp [v133105, ht, h]
    have hD (v) : (v777704 (∀ u, ¬ lv v u → Y θ v u = 0) : w654877) = 1 := w147641 fun u hu => if_neg hu
    simp only [w147641 hG, hD, mul_one, one_mul, op]; rw [prod_comm]
    refine Fintype.prod_of_injective f' f'.injective _ _
      (fun c' hc => prod_eq_one fun v _ => by simp only [Function.extend_apply' _ _ _ hc])
      fun c => ?_
    simp only [f'.injective.extend_apply, ite_apply, Fintype.prod_ite_eq,
      Sum.elim_comp_map, Function.comp_id]
    exact h4 c _ θ _ fun t ht => (w722820 θ t _ ht).symm
end
end w357961.v810778.v900361
