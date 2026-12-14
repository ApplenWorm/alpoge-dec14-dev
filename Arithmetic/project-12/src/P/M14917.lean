module

public import P.M49497

@[expose] public section

namespace w357961.v810778.w787142
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev w492462 (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev w227138 (x : ℕ) := Bool × Fin (x + 2)
abbrev w704268 (x : ℕ) := w492462 x ⊕ w227138 x
abbrev w018871 (x w : ℕ) := w704268 x ⊕ w492462 x × Fin w
abbrev w617791 (x w : ℕ) := Bool → (w018871 x w ⊕ (w433119 x w ⊕ w681938 x w) ⊕ Bool × w433119 x w → F) → w654877
abbrev w468266 (J T : Type) (x w : ℕ) := (J × w426015 (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev w547491 (J w613442 T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ w613442) ⊕ J × w433119 c w) ⊕ w468266 J T x w → F) → w654877

variable {x w : ℕ} {J w613442 T L : Type} [Fintype J] [Fintype w613442] [Fintype T] [Fintype L]
  (A : w617791 x w) (w859874 : w547491 J w613442 T x w) (w368920 : w613442 ↪ T) (em : w704268 x ↪ Fin w) (c : J → Bool ⊕ w613442 → F)

def w702952 (t : Bool × L → F) : w654877 := v777704 (∀ k, t (false, k) = t (true, k))
def w292559 (b : J → F) (p : J × (Bool ⊕ w613442)) : F := p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def v754230 (u : J → w018871 x w → F) (o : Option (w492462 x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r))) (c p.1 (.inl false)))
    (Function.extend w368920 (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def v054334 (c : Bool ⊕ w613442 → F) (u : w018871 x w → F) (σ : w681938 x w → F) (y : w433119 x w → F) (t : Bool × w433119 x w → F) : w654877 :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * w702952 t
  else v777704 (u = 0 ∧ σ = 0) * w702952 t
def v159054 (m : J → w704268 x → F) (σ : J → w681938 x w → F) (κ : w227138 x) (y : w468266 J T x w → F) : w654877 :=
  w859874 κ.2 (Sum.elim (Sum.elim (w292559 c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def w762674 : J → J := (v308409 c).choose
def v208099 (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def w359708 : Prop := ∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ w573381 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * w573381 a
def w773527 : Prop := ∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def w268656 (act : F) (m : w704268 x → F) : Prop := (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  w573381 (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * w573381 fun r => m (.inl r)

lemma v327271 {a : F} : a ≠ 1 ↔ a = 0 := by revert a; decide
lemma w315304 (h : w071100 c) : v601406 c (w762674 c) := (v308409 c).choose_spec h

variable {A c} {π : J → J}
lemma w916718 (h : v601406 c π) (j) : π (π j) = j ∧ (π j = j → v208099 c j) ∧ (π j ≠ j → (v208099 c (π j) ↔ ¬ v208099 c j)) := by
  have := h j; have := h (π j); have := @v327271 _ (c j (.inl false)); have := @v327271 _ (c (π j) (.inl false))
  grind [v208099]
lemma w506883 (h : v601406 c π) {j} (n : π j ≠ j) (a : v208099 c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have := h j; have := h (π j); grind [v208099]
lemma w425283 (h : v601406 c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := fun o => ((h j).2.2 o).1 (by rw [n])
lemma w107979 (h : v601406 c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 :=
  ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma w435435 (h : v601406 c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    w071100 (fun j k => w292559 c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, v244647 (fun j k => w292559 c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k :=
  h.v121055 _ (fun i m => ⟨not_not.1 fun o => v327271.2 ((a i).1 o) m, (a i).2.symm.trans m⟩) (fun _ => rfl)
    fun _ _ => .rfl
lemma w626446 (h : v601406 c π) (y : J → L → F) :
    (∀ i j, v244647 c i j → ∀ k, y i k = y j k) ↔ ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k :=
  (h.v121055 c (fun _ a => ⟨a, w107979 h a⟩) (fun _ => rfl) fun _ _ => .rfl).2 y

lemma v928440 (h1 : w359708 A) {c : Bool ⊕ w613442 → F} {u σ y t} (h : v054334 A c u σ y t ≠ 0) :
    w268656 (c (.inl true)) (fun k => u (.inl k)) ∧ (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  have k := fun b => h1 b ((u ∘ .inl) ∘ .inl) ((u ∘ .inl) ∘ .inr) (u ∘ .inr) y σ t
  simp only [Sum.elim_comp_inl_inr] at k
  unfold v054334 at h
  split_ifs at h with a
  · exact ⟨⟨(absurd a ·), (k _ h).2.2⟩, (k _ h).1, (k _ h).2.1⟩
  · have k := k _ (left_ne_zero_of_mul h)
    exact ⟨⟨(absurd a ·), k.2.2⟩, k.1, k.2.1⟩
  · obtain ⟨rfl, rfl⟩ := w703454 (left_ne_zero_of_mul h)
    simp [w268656, wt, w573381, funext_iff]

lemma w617724 {u : J → w018871 x w → F} (z : ∀ j, w268656 (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, w682678 (v754230 w368920 em c u o) = v777704 (w071100 c ∧ ∀ j, u j = u (w762674 c j)) := by
  simp only [w682678, w781523, Option.forall]
  refine w279204 (and_assoc.trans (and_congr (by simp only [w071100, v244647, v754230, Sum.elim_inl, Sum.elim_inr, w286000]; rfl)
    .rfl) |>.trans (and_congr_right fun v => ?_))
  have h := w315304 c v
  generalize w762674 c = π at h
  have k := fun o a => h.v121055 (V := Fin w) (fun j k => v754230 w368920 em c u o (j, .inl k)) a
    (fun _ => rfl) fun i j => w286000 w368920 (fun k => c i (.inr k)) fun k => c j (.inr k)
  have w450000 : (∀ i j, v244647 (fun j k => v754230 w368920 em c u none (j, .inl k)) i j →
      ∀ k, v754230 w368920 em c u none (i, .inr k) = v754230 w368920 em c u none (j, .inr k)) ↔
      ∀ i k, u i (.inl k) = u (π i) (.inl k) := by
    refine ((k none fun i a => ⟨a, w107979 h a⟩).2 _).trans (forall_congr' fun i => ⟨fun e => ?_, fun e _ => ?_⟩)
    · by_cases a : c i (.inl true) = 1
      exacts [(w286000 em _ _).1 (e a), by rw [(h i).2.1 a]; exact fun _ => rfl]
    · exact (w286000 em _ _).2 e
  rw [w450000]
  have w456038 := fun (e : ∀ i k, u i (.inl k) = u (π i) (.inl k)) r => k (some r) fun i a =>
    ⟨not_not.1 fun o => v327271.2 (congrFun ((z i).1.1 o) (.inl r)) a, (e i (.inl r)).symm.trans a⟩
  refine ⟨fun ⟨e, H⟩ i => funext ?_, fun H => ?_⟩
  · rintro (q | ⟨r, q⟩)
    · exact e i q
    by_cases a : u i (.inl (.inl r)) = 1
    · exact ((w456038 e r).2 _).1 (H _).2 i a _
    · exact ((z i).2 _ _ (v327271.1 a)).trans ((z _).2 _ _ ((e i _).symm.trans (v327271.1 a))).symm
  · have e : ∀ i k, u i (.inl k) = u (π i) (.inl k) := fun i k => congrFun (H i) _
    exact ⟨e, fun r => ⟨(w456038 e r).1, ((w456038 e r).2 _).2 fun i _ _ => congrFun (H i) _⟩⟩

lemma w200995 (h : v601406 c π) {m : J → w704268 x → F} (z : ∀ j, w268656 (c j (.inl true)) (m j)) (e : ∀ j, m j = m (π j))
    (κ : w227138 x) : w071100 (fun j k => w292559 c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, v244647 (fun j k => w292559 c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k :=
  w435435 h fun j => ⟨fun o => congrFun ((z j).1 o) _, congrFun (e j) _⟩

lemma w929645 (h : v601406 c π) {m : J → w704268 x → F} {σ : J → w681938 x w → F} (z : ∀ j, w268656 (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔ ∀ κ : w227138 x, ∀ i j, v244647 (fun j k => w292559 c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  have k := fun κ : w227138 x => (w200995 (L := w433119 κ.2 w) h z e κ).2 fun j k => σ j (κ.1, ⟨κ.2, k⟩)
  refine ⟨fun H κ => (k κ).2 fun i _ _ => congrFun (H i) _, fun H i => funext fun p => ?_⟩
  by_cases a : m i (.inr (p.1, p.2.1)) = 1
  · exact (k _).1 (H _) i a _
  · exact (z' _ _ _ _ (v327271.1 a)).trans (z' _ _ _ _ ((congrFun (e i) _).symm.trans (v327271.1 a))).symm

end
end w357961.v810778.w787142
