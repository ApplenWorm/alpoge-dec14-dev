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
def w292559 (b : J → F) (p : J × (Bool ⊕ w613442)) : F :=
  p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def v754230 (u : J → w018871 x w → F) (o : Option (w492462 x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r)))
      (c p.1 (.inl false)))
    (Function.extend w368920 (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def v054334 (c : Bool ⊕ w613442 → F) (u : w018871 x w → F) (σ : w681938 x w → F)
    (y : w433119 x w → F) (t : Bool × w433119 x w → F) : w654877 :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * w702952 t
  else v777704 (u = 0 ∧ σ = 0) * w702952 t
def v159054 (m : J → w704268 x → F) (σ : J → w681938 x w → F) (κ : w227138 x) (y : w468266 J T x w → F) : w654877 :=
  w859874 κ.2 (Sum.elim (Sum.elim (w292559 c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def w762674 : J → J := (v308409 c).choose
def v208099 (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def w359708 : Prop := ∀ b a m θ y σ t,
    A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ w573381 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * w573381 a
def w773527 : Prop := ∀ u y t t',
  A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def w268656 (act : F) (m : w704268 x → F) : Prop :=
  (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  w573381 (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * w573381 fun r => m (.inl r)

lemma v327271 {a : F} : a ≠ 1 ↔ a = 0 := by
  revert a; decide
lemma w315304 (h : w071100 c) : v601406 c (w762674 c) := by
  exact (v308409 c).choose_spec h

variable {A c} {π : J → J}
lemma w916718 (h : v601406 c π) (j) :
    π (π j) = j ∧ (π j = j → v208099 c j) ∧ (π j ≠ j → (v208099 c (π j) ↔ ¬ v208099 c j)) := by
  refine ⟨(h j).1, fun e a => (((h j).2.2 a).1 (by rw [e])).elim, fun n => ?_⟩
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  simp only [v208099, a1, ((m _).2 (.inr rfl)).2.1, true_implies]
  revert d; generalize c j (.inl false) = p, c (π j) (.inl false) = q; revert p q; decide
lemma w506883 (h : v601406 c π) {j} (n : π j ≠ j) (a : v208099 c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  exact ⟨a1, a a1, ((m _).2 (.inr rfl)).2.1, fun e => d (by rw [a a1, e])⟩
lemma w425283 (h : v601406 c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := by
  exact fun a => ((h j).2.2 a).1 (by rw [n])
lemma w107979 (h : v601406 c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 := by
  exact ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma w435435 (h : v601406 c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    w071100 (fun j k => w292559 c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, v244647 (fun j k => w292559 c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k := by
  refine h.v121055 _ (fun i e => ?_) (fun _ => rfl) fun _ _ => Iff.rfl
  change b i = 1 at e
  exact ⟨by_contra fun n => by simp [(a i).1 n] at e, (a i).2.symm.trans e⟩
lemma w626446 (h : v601406 c π) (y : J → L → F) :
    (∀ i j, v244647 c i j → ∀ k, y i k = y j k) ↔
      ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k := by
  exact (h.v121055 c (fun _ e => ⟨e, w107979 h e⟩) (fun _ => rfl) fun _ _ => Iff.rfl).2 y

lemma v928440 (h1 : w359708 A) {c : Bool ⊕ w613442 → F} {u σ y t} (h : v054334 A c u σ y t ≠ 0) :
    w268656 (c (.inl true)) (fun k => u (.inl k)) ∧
    (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  unfold v054334 at h
  split_ifs at h with h₁ h₂
  on_goal 3 =>
    obtain ⟨rfl, rfl⟩ := v810778.w703454 (left_ne_zero_of_mul h)
    simp [w268656, w573381, wt, funext_iff]
  on_goal 2 => replace h := left_ne_zero_of_mul h
  all_goals
    rw [← Sum.elim_comp_inl_inr u, ← Sum.elim_comp_inl_inr (u ∘ _)] at h
    have S := h1 _ _ _ _ y σ t h
    exact ⟨⟨(absurd h₁ ·), S.2.2.1, S.2.2.2⟩, S.1, S.2.1⟩

lemma w617724 {u : J → w018871 x w → F} (z : ∀ j, w268656 (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, w682678 (v754230 w368920 em c u o) = v777704 (w071100 c ∧ ∀ j, u j = u (w762674 c j)) := by
  have S := fun π (hI : v601406 c π) o
      (hm : ∀ r, o = some r → ∀ i, u i (.inl (.inl r)) = u (π i) (.inl (.inl r))) =>
    hI.v121055 (V := Fin w) (fun j k => v754230 w368920 em c u o (j, .inl k)) (fun i a => by
      rcases o with _ | r
      exacts [⟨a, w107979 hI a⟩, ⟨by_contra fun n => v327271.2 (congrFun ((z i).1.1 n) (.inl r)) a,
        (hm r rfl i).symm.trans a⟩])
      (fun _ => rfl) fun i j => w286000 w368920 (c i ∘ Sum.inr) (c j ∘ Sum.inr)
  simp only [w682678, w781523]
  refine w279204 ⟨fun H => ?_, fun ⟨w573381, hu⟩ o => ?_⟩
  · have w573381 : w071100 c := by simpa [w071100, v244647, v754230, w286000] using (H none).1
    have hI := w315304 c            w573381
    have hm : ∀ j k, u j (.inl k) = u (w762674 c j) (.inl k) := fun j k => by
      by_cases a : c j (.inl true) = 1
      · exact (w286000 em (u j ∘ Sum.inl) (u (w762674 c j) ∘ Sum.inl)).1
          (((S _ hI none fun _ => nofun).2 _).1 (H none).2 j a) k
      · rw [(hI j).2.1 a]
    refine ⟨w573381, fun j => funext ?_⟩
    rintro (k | ⟨r, i⟩)
    · exact hm j k
    by_cases b : u j (.inl (.inl r)) = 1
    · exact ((S _ hI _ fun _ e i => by cases e; exact hm i _).2 _).1 (H (some r)).2 j b i
    · rw [(z j).2 r i (v327271.1 b), (z _).2 r i (v327271.1 (by rwa [hm] at b))]
  · have T := S _ (w315304 c w573381) o fun _ _ i => congrFun (hu i) _
    exact ⟨T.1, (T.2 _).2 fun i _ k => by simp [v754230, hu i]⟩

lemma w200995 (h : v601406 c π) {m : J → w704268 x → F} (z : ∀ j, w268656 (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (π j))
    (κ : w227138 x) : w071100 (fun j k => w292559 c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, v244647 (fun j k => w292559 c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k := by
  exact w435435 h fun j => ⟨fun n => by simp [(z j).1 n], congrFun (e j) _⟩

lemma w929645 (h : v601406 c π) {m : J → w704268 x → F} {σ : J → w681938 x w → F}
    (z : ∀ j, w268656 (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔
    ∀ κ : w227138 x, ∀ i j, v244647 (fun j k => w292559 c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  refine ⟨fun H κ => ((w200995 h z e κ).2 _).2 fun i _ k => congrFun (H i) _,
    fun H j => funext fun ⟨b, c, k⟩ => ?_⟩
  by_cases a : m j (.inr (b, c)) = 1
  · exact ((w200995 h z e (b, c)).2 _).1 (H (b, c)) j a k
  · rw [z' j b c k (v327271.1 a), z' _ b c k (v327271.1 (by rwa [e j] at a))]

end
end w357961.v810778.w787142
