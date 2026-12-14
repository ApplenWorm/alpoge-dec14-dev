module
public import P.M53687
public import P.M82874
public import P.M88703
public import P.M37671
public import P.M74261

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w504676

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w567058

variable {w : w883580.w178017}

def w473002 {ι : Type} (l : List ι) (p : ι → w.A.M.F) : w.A.M.F := (l.map p).foldr (· ⊞₂ ·) 0

theorem w773372 {ι : Type} (p : ι → w.A.M.F) : w473002 [] p = 0 := rfl

theorem w374064 {ι : Type} (a : ι) (l : List ι) (p : ι → w.A.M.F) : w473002 (a :: l) p = p a ⊞₂ w473002 l p := rfl

theorem w181420 {ι : Type} (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, (p i).v463997 = 0) :
    (w473002 l p).v463997 = 0 := by
  induction l with
  | nil => exact w560912.w745794
  | cons a l ih =>
    rw [w374064, w560912.w115079, hp a List.mem_cons_self, ih fun i hi => hp i (List.mem_cons_of_mem a hi), add_zero]

theorem w101299 {ι Γ : Type} (Z : w131897 → Γ) (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, v050344 Z (p i)) :
    v050344 Z (w473002 l p) :=
  w920300.w224411.w045039 Z p l hp

theorem w717638 {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x x' y y' : w.A.M.F}
    (hx : x.v463997 = 0) (hx' : x'.v463997 = 0) (fx : v050344 Z x) (fx' : v050344 Z x') (w971534 : v050344 Z' y) (w197121 : v050344 Z' y') :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  (w986775 (W := w.A.tow058570) h (w518011 hx) (w518011 hx')
    (w518011 (by rw [w560912.w115079, hx, hx', add_zero])) fx fx' w971534 w197121).2.2

theorem w205935 {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y : w.A.M.F}
    (hx : x.v463997 = 0) (fx : v050344 Z x) (w971534 : v050344 Z' y) : w225675 (x ⊞₂ y) ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 := by
  have h0 : (0 : w.A.M.F).v463997 = 0 := w560912.w745794
  have h1 := (w986775 (W := w.A.tow058570) h (w518011 hx) (w518011 h0)
    (w518011 (by rw [w560912.w115079, hx, h0, add_zero])) fx (v887503.w918122 Z) w971534 (v887503.w918122 Z')).1
  rw [w360789] at h1
  simpa [w225675] using h1

theorem w281109 {ι Γ Δ : Type} (l : List ι) (p : ι → w.A.M.F) (c : ι → Prop) [DecidablePred c]
    {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (hm : ∀ i ∈ l, (p i).v463997 = 0)
    (w660186 : ∀ i ∈ l, c i → v050344 Z (p i)) (hout : ∀ i ∈ l, ¬ c i → v050344 Z' (p i)) :
    w473002 l p = w473002 (l.filter fun i => decide (c i)) p ⊞₂ w473002 (l.filter fun i => !decide (c i)) p := by
  induction l with
  | nil => simp [w773372, w360789]
  | cons a l ih =>
    have hm' : ∀ i ∈ l, (p i).v463997 = 0 := fun i hi => hm i (List.mem_cons_of_mem a hi)
    have w012825 : ∀ i ∈ l, c i → v050344 Z (p i) := fun i hi => w660186 i (List.mem_cons_of_mem a hi)
    have w454521 : ∀ i ∈ l, ¬ c i → v050344 Z' (p i) := fun i hi => hout i (List.mem_cons_of_mem a hi)
    have w171211 : (w473002 (l.filter fun i => decide (c i)) p).v463997 = 0 :=
      w181420 _ p fun i hi => hm' i (List.mem_of_mem_filter hi)
    have hfc : v050344 Z (w473002 (l.filter fun i => decide (c i)) p) :=
      w101299 Z _ p fun i hi => w012825 i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    have w044520 : v050344 Z' (w473002 (l.filter fun i => !decide (c i)) p) :=
      w101299 Z' _ p fun i hi => w454521 i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    rw [w374064, ih hm' w012825 w454521]
    by_cases hc : c a
    · simp only [List.filter_cons, hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, w374064]
      have e := w717638 h (hm a List.mem_cons_self) w171211 (w660186 a List.mem_cons_self hc) hfc
        (v887503.w918122 Z') w044520
      simpa only [w360789, w305512] using e
    · simp only [List.filter_cons, hc, decide_false, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, w374064]
      have e := w717638 h w560912.w745794 w171211 (v887503.w918122 Z) hfc
        (hout a List.mem_cons_self hc) w044520
      simpa only [w360789, w305512] using e

theorem w107544 {ι κ : Type} [DecidableEq κ] {A B : κ → Type} (p : ι → w.A.M.F) (b : ι → κ)
    (w556887 : ∀ k, w131897 → A k) (w253572 : ∀ k, w131897 → B k) (hind : ∀ k, Indep (w556887 k) (w253572 k))
    (hm : ∀ i, (p i).v463997 = 0) (w660186 : ∀ k i, b i = k → v050344 (w556887 k) (p i))
    (hout : ∀ k i, b i ≠ k → v050344 (w253572 k) (p i)) :
    ∀ (K : List κ), K.Nodup → ∀ l : List ι, (∀ i ∈ l, b i ∈ K) →
      w473002 l p = w473002 K fun k => w473002 (l.filter fun i => decide (b i = k)) p := by
  intro K
  induction K with
  | nil =>
    intro _ l hl
    have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by simpa using hl i hi
    subst this
    rfl
  | cons k K ih =>
    intro hK l hl
    have w966832 : k ∉ K := (List.nodup_cons.mp hK).1
    rw [w281109 l p (fun i => b i = k) (hind k) (fun i _ => hm i) (fun i _ hi => w660186 k i hi)
      (fun i _ hi => hout k i hi), w374064]
    congr 1
    rw [ih (List.nodup_cons.mp hK).2 _ (fun i hi => by
      have h1 := List.mem_filter.mp hi
      have h2 := hl i h1.1
      have h3 : b i ≠ k := by simpa using h1.2
      simpa [h3] using h2)]
    unfold w473002
    congr 1
    apply List.map_congr_left
    intro k' hk'
    have w713276 : k' ≠ k := fun h => w966832 (h ▸ hk')
    have hq : (List.filter (fun a => decide (b a = k') && !decide (b a = k)) l) =
        List.filter (fun i => decide (b i = k')) l := by
      apply List.filter_congr
      intro i _
      by_cases h : b i = k'
      · simp [h, w713276]
      · simp [h]
    rw [List.filter_filter, hq]

theorem w713953 {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a c : ι} (hac : a ≠ c)
    (hmem : ∀ i, i ∈ l ↔ i = a ∨ i = c) (p : ι → w.A.M.F) : w473002 l p = p a ⊞₂ p c := by
  have hf : l.toFinset = {a, c} := by
    ext i
    simp [hmem]
  have hlen : l.length = 2 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_pair hac]
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hlen
  have hxy : x ≠ y := by simpa using hl
  have hx := (hmem x).mp (by simp)
  have hy := (hmem y).mp (by simp)
  rw [w374064, w374064, w773372, w360789]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact w661912 _ _
  · exact absurd rfl hxy

theorem w080499 {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a : ι} (hmem : ∀ i, i ∈ l ↔ i = a)
    (p : ι → w.A.M.F) : w473002 l p = p a := by
  have hf : l.toFinset = {a} := by
    ext i
    simp [hmem]
  have hlen : l.length = 1 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_singleton]
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hx := (hmem x).mp (by simp)
  subst hx
  rw [w374064, w773372, w360789]

theorem w351062 {ι : Type} (l : List ι) {p q : ι → w.A.M.F} (h : ∀ i ∈ l, p i = q i) : w473002 l p = w473002 l q := by
  unfold w473002
  rw [List.map_congr_left h]

theorem w747687 {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} [∀ k, Fintype (Γ k)]
    {X : w131897 → ∀ k, Γ k} (hX : w369767 X) (q : κ → w.A.M.F) (hm : ∀ k, (q k).v463997 = 0)
    (hf : ∀ k, v050344 (fun o => X o k) (q k)) :
    ∀ l : List κ, l.Nodup → w225675 (w473002 l q) ^ 2 = (l.map fun k => w225675 (q k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp [w773372, w225675]
  | cons a l ih =>
    intro hl
    have w789970 : a ∉ l := (List.nodup_cons.mp hl).1
    have hsplit : w369767 (v908891 (fun o => X o a) fun o (β : {β // β ≠ a}) => X o β) :=
      v477383.w723595 (v477383.w546029 (Equiv.piSplitAt a Γ)) X hX
    have hind := w369767.v255836 hsplit
    have hfl : v050344 (fun o (β : {β // β ≠ a}) => X o β) (w473002 l q) := by
      apply w101299
      intro k hk
      have hka : k ≠ a := fun h => w789970 (h ▸ hk)
      refine v050344.mono (hf k) ?_
      intro ω ω' h
      exact congrFun h ⟨k, hka⟩
    rw [w374064, w205935 hind (hm a) (hf a) hfl, ih (List.nodup_cons.mp hl).2, List.map_cons,
      List.sum_cons]

end w920300.w504676
