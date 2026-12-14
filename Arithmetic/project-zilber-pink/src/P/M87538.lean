module
public import P.M72641

@[expose] public section

namespace w357961.v810778.w092135
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

section w373349
variable {I G N A B T V : Type} {ac : I → Prop}

lemma w939928 (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {w723876 : G → N → F} {tg : G → N → T}
    {w161593 : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ w723876 (p i) (k i) ≠ w723876 (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, w394501 (fa g) (w723876 g) (tg g) (w161593 g)) ↔ ∀ i, ac i → w161593 (p i) (k i) = w161593 (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, fn, w482155, w057762, w687516, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 fn
    rcases (ht i j hi hj pj.symm).1 w482155 with rfl | rfl
    · exact absurd rfl w057762
    · exact w687516
  · intro H g n fn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha g n).1 fn
    obtain ⟨hs, w603763, w398963⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨σ i, hs, w603763, rfl⟩, (ht i (σ i) hi hs w603763.symm).2 (Or.inr rfl), w398963, H i hi,
      ?_⟩
    intro m w357546 e
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 w357546
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl <;> simp

lemma w976275 (p : I → G) (w488808 : I → A) (w091031 : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ w488808 i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ w091031 i = n)
    (ht : ∀ i, ac i → tb (p i) (w091031 i) = ta (p i) (w488808 i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (w488808 i) = ta (p j) (w488808 j) → i = j) :
    (∀ g, w394501 (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (w488808 i) = vb (p i) (w091031 i) := by
  have key : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (w488808 i) = ta (p i) (w488808 j) ↔ j = i) :=
    fun i j hi' hj w834499 => ⟨fun e => (hi i j hi' hj w834499 (by rw [← w834499]; exact e)).symm, by rintro rfl; rfl⟩
  have w153549 : ∀ i j, ac j → p i = p j → tb (p i) (w091031 j) = ta (p i) (w488808 j) := fun i j hj w834499 => by
    rw [w834499]; exact ht j hj
  refine (w939928 (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map w488808 w091031)
    (fa := fun g n => Sum.elim (fa g) (fb g) n = 1) (w723876 := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun g => Sum.elim (ta g) (tb g)) (w161593 := fun g => Sum.elim (va g) (vb g)) ?_ ?_ ?_).trans ?_
  · rintro g (n | n) <;> simp [ha, hb]
  · rintro (i | i) hi' <;> simp_all
  · rintro (i | i) (j | j) hi' hj w834499 <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
      Sum.swap_inl, Sum.swap_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hi' hj w834499 ⊢
    · exact key i j hi' hj w834499
    · rw [w153549 i j hj w834499]; exact key i j hi' hj w834499
    · rw [w153549 i i hi' rfl]; exact key i j hi' hj w834499
    · rw [w153549 i i hi' rfl, w153549 i j hj w834499]; exact key i j hi' hj w834499
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr]
    exact ⟨fun H => H.1, fun H => ⟨H, fun i hi' => (H i hi').symm⟩⟩
end w373349

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def v481252 (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma w178086 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : v481252 ac ν v (ν i) = v i := by
  unfold v481252
  split_ifs with e
  · exact congrArg v (hν _ _ e.choose_spec.1 h e.choose_spec.2)
  · exact absurd ⟨i, h, rfl⟩ e
lemma w656030 {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : v481252 ac ν v s = 0 := by
  simp [v481252, h]
lemma w747903 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = v481252 ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  constructor
  · rintro rfl; exact ⟨fun i hi => w178086 hν hi, fun s hs => w656030 hs⟩
  · rintro ⟨h1, h2⟩
    funext s
    by_cases hs : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [h1 i hi, w178086 hν hi]
    · rw [h2 s hs, w656030 hs]
lemma w030610 {R : Type} {v : I → R → F} {r : R} (w573381 : ∀ i, v i r = 1) (s : S) :
    v481252 ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold v481252; split_ifs with hs <;> simp [w573381, hs]
end mv

section w762674
variable {J w613442 Kv L : Type} {c : J → Bool ⊕ w613442 → F} {i j : J}

abbrev w696799 (c : J → Bool ⊕ w613442 → F) (i : J) : Prop := c i (.inl true) = 1
abbrev w052761 (c : J → Bool ⊕ w613442 → F) (i : J) : F := c i (.inl false)
def v804134 (c : J → Bool ⊕ w613442 → F) : J → J := (v308409 c).choose
def v341924 (c : J → Bool ⊕ w613442 → F) (i : J) : J := if w052761 c i = 0 then i else v804134 c i
def lead [Zero L] (c : J → Bool ⊕ w613442 → F) (w501155 : J → L) (i : J) : L := if w696799 c i then w501155 (v341924 c i) else 0

private lemma w559472 {x y : F} (hx : ¬ x = 0) (h : x ≠ y) : y = 0 := by
  revert x y; decide

lemma w468209 (h : w071100 c) : v601406 c (v804134 c) := (v308409 c).choose_spec h
lemma w709717 (h : w071100 c) (i : J) : v804134 c (v804134 c i) = i := ((w468209 h) i).1
lemma w814162 (h : w071100 c) (a : w696799 c i) : v244647 c i j ↔ j = i ∨ j = v804134 c i := (((w468209 h) i).2.2 a).2 j
lemma w668531 (h : w071100 c) (a : w696799 c i) : v244647 c i (v804134 c i) := (w814162 h a).2 (Or.inr rfl)
lemma w163743 (h : w071100 c) (a : w696799 c i) : w696799 c (v804134 c i) := (w668531 h a).2.1
lemma w285093 (h : w071100 c) (a : w696799 c i) : w052761 c i ≠ w052761 c (v804134 c i) := (((w468209 h) i).2.2 a).1
lemma w125966 (i : J) : v341924 c i = i ∨ v341924 c i = v804134 c i := by
  unfold v341924; split_ifs <;> simp
lemma w365854 (h : w071100 c) (a : w696799 c i) : w696799 c (v341924 c i) := by
  rcases w125966 (c := c) i with e | e <;> rw [e]; exacts [a, w163743 h a]
lemma w471549 (h : w071100 c) (a : w696799 c i) : w052761 c (v341924 c i) = 0 := by
  unfold v341924; split_ifs with h0; exacts [h0, w559472 h0 (w285093 h a)]
lemma w327846 (h : w071100 c) (a : w696799 c i) : v341924 c (v804134 c i) = v341924 c i := by
  have r := w285093 h a
  unfold v341924
  split_ifs with h1 h2 h2
  · exact absurd (h2.trans h1.symm) r
  · rfl
  · exact w709717 h i
  · exact absurd (w559472 h2 r) h1
lemma w341084 (h : w071100 c) (e : v341924 c i = v341924 c j) : j = i ∨ j = v804134 c i := by
  rcases w125966 (c := c) i with w070244 | w070244 <;> rcases w125966 (c := c) j with w626790 | w626790 <;>
    rw [w070244, w626790] at e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, w709717 h])
  · exact Or.inr e.symm
  · exact Or.inl (by rw [← w709717 h i, e, w709717 h])

lemma w414168 {V : Type} (w : J → V) : w394501 (w696799 c) (w052761 c) (fun j k => c j (.inr k)) w ↔
    w071100 c ∧ ∀ i, w696799 c i → w i = w (v804134 c i) := by
  by_cases h : w071100 c
  · rw [w805292 (w723876 := w052761 c) (tg := fun j k => c j (.inr k)) (v804134 c)
      fun i a => ⟨w163743 h a, w285093 h a, fun k w075445 => ?_⟩]
    · simp [h]
    · rw [← w814162 h a, v244647, funext_iff]
      exact ⟨fun e => ⟨a, w075445, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, w934057, w210497, rj, -, u⟩ := H i a
    exact ⟨j, ⟨a, w934057, congrFun w210497⟩, rj, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma w857245 (x : J × ((Bool ⊕ w613442) ⊕ Kv) → F) : w682678 x = v777704 (w071100 (fun j k => x (j, .inl k)) ∧
    ∀ i, w696799 (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (v804134 (fun j k => x (j, .inl k)) i, .inr k)) := by
  rw [w005883]
  exact w279204 (w414168 (c := fun j k => x (j, .inl k)) _)

lemma w780380 {G X w536022 V : Type} [Zero L] (h : w071100 c) (p : J → G) (k : J → w536022) (w501155 : J → L) {fb : G → F × w536022 → F}
    {ta : G → X → L} {tb : G → F × w536022 → L} {va : G → X → V} {vb : G → F × w536022 → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, w696799 c i ∧ p i = g ∧ (w052761 c i, k i) = n)
    (hp : ∀ i, w696799 c i → p (v804134 c i) = p i) (ht : ∀ i, w696799 c i → tb (p i) (w052761 c i, k i) = lead c w501155 i)
    (hi : ∀ i j, w696799 c i → w696799 c j → p i = p j → w052761 c i = w052761 c j → w501155 i = w501155 j → i = j) :
    (∀ g, w394501 (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, w696799 c i → vb (p i) (w052761 c i, k i) = vb (p (v804134 c i)) (w052761 c (v804134 c i), k (v804134 c i)) := by
  have w216153 : ∀ i, w696799 c i → p (v341924 c i) = p i := fun i a => by
    rcases w125966 (c := c) i with e | e <;> rw [e]
    exact hp i a
  have w153549 : ∀ i j, w696799 c j → p i = p j → tb (p i) (w052761 c j, k j) = w501155 (v341924 c j) := fun i j w934057 w834499 => by
    rw [w834499, ht j w934057]
    simp [lead, w934057]
  refine (w939928 (ac := w696799 c) (v804134 c) p (fun i => Sum.inr (w052761 c i, k i))
    (fa := fun g n => Sum.elim (fun _ => 0) (fb g) n = 1) (w723876 := fun _ => Sum.elim (fun _ => 0) Prod.fst)
    (tg := fun g => Sum.elim (ta g) (tb g)) (w161593 := fun g => Sum.elim (va g) (vb g)) ?_
    (fun i a => ⟨w163743 h a, hp i a, by simpa using w285093 h a⟩) ?_).trans ?_
  · rintro g (n | n) <;> simp [hb]
  · intro i j a w934057 w834499
    simp only [Sum.elim_inr]
    rw [w153549 i i a rfl, w153549 i j w934057 w834499]
    constructor
    · intro e
      refine w341084 h (hi _ _ (w365854 h a) (w365854 h w934057) ?_ ((w471549 h a).trans (w471549 h w934057).symm) e)
      rw [w216153 i a, w216153 j w934057, w834499]
    · rintro (rfl | rfl); exacts [rfl, congrArg w501155 (w327846 h a).symm]
  · simp only [Sum.elim_inr]
    exact forall₂_congr fun i a => by rw [hp i a]
end w762674

end
end w357961.v810778.w092135
