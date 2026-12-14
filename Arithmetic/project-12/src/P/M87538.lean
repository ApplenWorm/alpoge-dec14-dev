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
    obtain ⟨n, hn, e, r, v, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl
    exacts [absurd rfl r, v]
  · intro H g n hn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha _ _).1 hn
    obtain ⟨s1, s2, w624511⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨_, s1, s2, rfl⟩, (ht i _ hi s1 s2.symm).2 (.inr rfl), w624511, H i hi, fun n hn e => ?_⟩
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    exact ((ht i j hi hj pj.symm).1 e).imp (congrArg k) (congrArg k)

lemma w976275 (p : I → G) (w488808 : I → A) (w091031 : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ w488808 i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ w091031 i = n)
    (ht : ∀ i, ac i → tb (p i) (w091031 i) = ta (p i) (w488808 i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (w488808 i) = ta (p j) (w488808 j) → i = j) :
    (∀ g, w394501 (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (w488808 i) = vb (p i) (w091031 i) := by
  have tag : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (w488808 i) = ta (p j) (w488808 j) ↔ j = i) :=
    fun i j a b e => ⟨fun t => (hi i j a b e t).symm, by rintro rfl; rfl⟩
  refine (w939928 (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map w488808 w091031) ?_ ?_ ?_).trans ?_
  · rintro g (n | n)
    · simpa using ha g n
    · simpa using hb g n
  · rintro (i | i) a <;> simpa using a
  · rintro (i | i) (j | j) a b e <;> simp only [Sum.elim_inl, Sum.elim_inr] at a b e <;>
      have t := tag i j a b e <;> have w109547 := ht i a <;> have w210497 := ht j b <;>
      simp only [← e] at t w210497 <;> simp [t, w109547, w210497]
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i a => (h i a).symm⟩⟩
end w373349

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def v481252 (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma w178086 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : v481252 ac ν v (ν i) = v i := by
  have e : ∃ j, ac j ∧ ν j = ν i := ⟨i, h, rfl⟩
  rw [v481252, dite_eq_left e, hν _ _ e.choose_spec.1 h e.choose_spec.2]
lemma w656030 {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : v481252 ac ν v s = 0 := dite_eq_right h
lemma w747903 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = v481252 ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  refine ⟨?_, fun h => funext fun s => ?_⟩
  · rintro rfl
    exact ⟨fun i => w178086 hν, fun s => w656030⟩
  · by_cases e : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, a, rfl⟩ := e
      rw [w178086 hν a, h.1 i a]
    · rw [w656030 e, h.2 s e]
lemma w030610 {R : Type} {v : I → R → F} {r : R} (w573381 : ∀ i, v i r = 1) (s : S) :
    v481252 ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold v481252
  split_ifs with h <;> simp [h, w573381]
end mv

section w762674
variable {J w613442 Kv L : Type} {c : J → Bool ⊕ w613442 → F} {i j : J}

abbrev w696799 (c : J → Bool ⊕ w613442 → F) (i : J) : Prop := c i (.inl true) = 1
abbrev w052761 (c : J → Bool ⊕ w613442 → F) (i : J) : F := c i (.inl false)
def v804134 (c : J → Bool ⊕ w613442 → F) : J → J := (v308409 c).choose
def v341924 (c : J → Bool ⊕ w613442 → F) (i : J) : J := if w052761 c i = 0 then i else v804134 c i
def lead [Zero L] (c : J → Bool ⊕ w613442 → F) (w501155 : J → L) (i : J) : L := if w696799 c i then w501155 (v341924 c i) else 0

lemma w468209 (h : w071100 c) : v601406 c (v804134 c) := (v308409 c).choose_spec h
lemma w709717 (h : w071100 c) (i : J) : v804134 c (v804134 c i) = i := (w468209 h i).1
lemma w814162 (h : w071100 c) (a : w696799 c i) : v244647 c i j ↔ j = i ∨ j = v804134 c i := (((w468209 h) i).2.2 a).2 j
lemma w668531 (h : w071100 c) (a : w696799 c i) : v244647 c i (v804134 c i) := (w814162 h a).2 (.inr rfl)
lemma w163743 (h : w071100 c) (a : w696799 c i) : w696799 c (v804134 c i) := (w668531 h a).2.1
lemma w285093 (h : w071100 c) (a : w696799 c i) : w052761 c i ≠ w052761 c (v804134 c i) := (((w468209 h) i).2.2 a).1
lemma w125966 (i : J) : v341924 c i = i ∨ v341924 c i = v804134 c i := by
  unfold v341924
  split_ifs <;> simp
lemma w365854 (h : w071100 c) (a : w696799 c i) : w696799 c (v341924 c i) := by
  rcases w125966 (c := c) i with e | e <;> rw [e]
  exacts [a, w163743 h a]
lemma w471549 (h : w071100 c) (a : w696799 c i) : w052761 c (v341924 c i) = 0 := by
  have := w285093 h a
  unfold v341924
  split_ifs with r
  · exact r
  · exact (by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this
lemma w327846 (h : w071100 c) (a : w696799 c i) : v341924 c (v804134 c i) = v341924 c i := by
  have := w285093 h a
  unfold v341924
  rw [w709717 h]
  by_cases r : w052761 c i = 0
  · rw [ite_eq_left r, ite_eq_right fun e => this (r.trans e.symm)]
  · rw [ite_eq_right r, ite_eq_left ((by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this)]
lemma w341084 (h : w071100 c) (e : v341924 c i = v341924 c j) : j = i ∨ j = v804134 c i := by
  rcases w125966 (c := c) i with a | a <;> rcases w125966 (c := c) j with b | b <;> rw [a, b] at e
  · exact .inl e.symm
  · exact .inr (by rw [e, w709717 h])
  · exact .inr e.symm
  · exact .inl (by rw [← w709717 h j, ← e, w709717 h])

lemma w414168 {V : Type} (w : J → V) : w394501 (w696799 c) (w052761 c) (fun j k => c j (.inr k)) w ↔
    w071100 c ∧ ∀ i, w696799 c i → w i = w (v804134 c i) := by
  by_cases h : w071100 c
  · simp only [h, true_and]
    refine w805292 (v804134 c) fun i a => ⟨w163743 h a, w285093 h a, fun k b => ?_⟩
    rw [← w814162 h a, funext_iff]
    exact ⟨fun e => ⟨a, b, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, b, e, r, -, u⟩ := H i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma w857245 (x : J × ((Bool ⊕ w613442) ⊕ Kv) → F) : w682678 x = v777704 (w071100 (fun j k => x (j, .inl k)) ∧
    ∀ i, w696799 (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (v804134 (fun j k => x (j, .inl k)) i, .inr k)) :=
  (w005883 x).trans (w279204 (w414168 (c := fun j k => x (j, .inl k)) fun j k => x (j, .inr k)))

lemma w780380 {G X w536022 V : Type} [Zero L] (h : w071100 c) (p : J → G) (k : J → w536022) (w501155 : J → L) {fb : G → F × w536022 → F}
    {ta : G → X → L} {tb : G → F × w536022 → L} {va : G → X → V} {vb : G → F × w536022 → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, w696799 c i ∧ p i = g ∧ (w052761 c i, k i) = n)
    (hp : ∀ i, w696799 c i → p (v804134 c i) = p i) (ht : ∀ i, w696799 c i → tb (p i) (w052761 c i, k i) = lead c w501155 i)
    (hi : ∀ i j, w696799 c i → w696799 c j → p i = p j → w052761 c i = w052761 c j → w501155 i = w501155 j → i = j) :
    (∀ g, w394501 (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, w696799 c i → vb (p i) (w052761 c i, k i) = vb (p (v804134 c i)) (w052761 c (v804134 c i), k (v804134 c i)) := by
  have pl : ∀ i, w696799 c i → p (v341924 c i) = p i := fun i a => by
    rcases w125966 (c := c) i with e | e <;> rw [e]
    exact hp i a
  refine (w939928 (v804134 c) p (fun i => .inr (w052761 c i, k i)) ?_ (fun i a => ⟨w163743 h a, hp i a, w285093 h a⟩) ?_).trans
    (forall₂_congr fun i a => by rw [hp i a]; rfl)
  · rintro g (n | n)
    · simp
    · simpa only [Sum.elim_inr, Sum.inr.injEq] using hb g n
  · intro i j a b e
    have w210497 := ht j b
    rw [← e] at w210497
    simp only [Sum.elim_inr, ht i a, w210497, lead, ite_eq_left a, ite_eq_left b]
    refine ⟨fun t => w341084 h (hi _ _ (w365854 h a) (w365854 h b) ?_ ?_ t), ?_⟩
    · rw [pl i a, pl j b, e]
    · rw [w471549 h a, w471549 h b]
    · rintro (rfl | rfl)
      exacts [rfl, by rw [w327846 h a]]
end w762674

end
end w357961.v810778.w092135
