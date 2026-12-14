module

public import P.M53093

@[expose] public section

namespace w357961.v810778.w733118
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a n w091031 : ℕ} {𝓜 : w988684 l} (e : ∀ k, 𝓜.w574571 k ↪ Fin (a + 1)) (cd : 𝓜.w227138 → Fin w091031 → F)

lemma w565327 {cd : 𝓜.w227138 → Fin w091031 → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → w689164 l) : v963957 e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma w601061 (Λ : Type) (f : (Λ → w689164 l) → w654877) :
    ∃ (w243276 : Fin w091031 → F) (sh : Fin (a + 1) × Fin l → F) (w464246 : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.w588642 Λ f → ∀ w, f w = v963957 e cd w243276 sh fun r => (w464246 r).elim 0 w := by
  by_cases hf : 𝓜.w588642 Λ f
  · obtain ⟨k, arg, s, hs⟩ := hf
    exact ⟨cd k, fun q => Function.extend (e k) s 0 q.1 q.2, Function.extend (e k) arg default,
      fun hc _ w => by simp [hs, v963957, hc.eq_iff, (e k).injective.extend_apply]⟩
  · exact ⟨0, 0, default, fun _ h => absurd h hf⟩

def w838393 {Λ : Type} (f : (Λ → w689164 l) → w654877) : Fin w091031 → F := (w601061 e cd Λ f).choose
def w268100 {Λ : Type} (f : (Λ → w689164 l) → w654877) : Fin (a + 1) × Fin l → F := (w601061 e cd Λ
    f).choose_spec.choose
def w120232 {Λ : Type} (f : (Λ → w689164 l) → w654877) : Fin (a + 1) → Option Λ :=
  (w601061 e cd Λ f).choose_spec.choose_spec.choose
lemma w941795 {Λ : Type} {f : (Λ → w689164 l) → w654877} (hc : cd.Injective) (h : 𝓜.w588642 Λ f) (w : Λ → w689164
    l) :
    f w = v963957 e cd (w838393 e cd f) (w268100 e cd f) fun r => (w120232 e cd f r).elim 0 w :=
  (w601061 e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → w689164 l) → w654877)

def w591572 : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def v089970 (b : Bool) (j : C ⊕ Λ) : Prop := cond b (w591572 st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def w844360 (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (w120232 e cd (op c) r).map st = some none then none else w120232 e cd (op c) r) some
def w653717 (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : w508236 w091031 l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => w838393 e cd (op c)) 0) (Sum.elim (j.elim (fun c => w268100 e cd (op c)) 0)
    fun p => cn (w844360 e cd st op j p.1) p.2)

lemma w207718 {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : v089970 st op b j) (r : Fin (a
    + 1)) :
    w844360 e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [w844360, Sum.elim_inl]; split_ifs with h <;> aesop
  · rintro ⟨⟩; cases b <;> simp [v089970, w591572, hi] at hj

lemma w343973 {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.w588642 Λ (op c)) {w : Λ
    → w689164 l}
    (hw : ∀ i, st i = none → w i = 0) :
    v963957 e cd (fun k => w653717 e cd st op cn (.inl c) (.inl k)) (fun k => w653717 e cd st op cn (.inl c)
      (.inr (.inl k)))
      (fun r => (w844360 e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [w941795 e cd hc h w]; congr 1; funext r; simp only [w844360, Sum.elim_inl]; split_ifs <;> aesop

variable {w809819 w758987 : Type} [Fintype w809819] [Fintype w758987] (w233073 : w809819 → Option (C ⊕ Λ)) (w415444 : w758987 → Option (C ⊕
    Λ))

def w573943 : w809819 × Fin (a + 1) ⊕ w758987 → Option Λ :=
  Sum.elim (fun j => (w233073 j.1).bind (w844360 e cd st op · j.2)) fun s => (w415444 s).bind (w844360 e cd st op · 0)

lemma w746170 (hi : ∀ j, v089970 st op false j ↔ ∃ s, w233073 s = some j) (ho : ∀ j, v089970 st op true j ↔ ∃ s,
    w415444 s = some j)
    (i : Λ) : (∀ j, w573943 e cd st op w233073 w415444 j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [w573943, hs', w844360])
  · rintro (⟨s, r⟩ | s) hj <;> obtain ⟨j, h1, h2⟩ := Option.bind_eq_some_iff.1 hj
    exacts [w207718 e cd st op hs ((hi j).2 ⟨s, h1⟩) r h2, w207718 e cd st op hs ((ho j).2
      ⟨s, h1⟩) 0 h2]

lemma w212796 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k,
    cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.w588642 Λ (op c)) (hi : ∀ j, v089970 st op false j ↔ ∃ s, w233073 s = some j)
    (hu : ∀ s s' j, w233073 s = some j → w233073 s' = some j → s = s') {w : Λ → w689164 l} (hw : ∀ i, st i = none →
      w i = 0) :
    ∏ s, v963957 e cd (fun k => (w233073 s).elim 0 (w653717 e cd st op cn) (.inl k))
      (fun k => (w233073 s).elim 0 (w653717 e cd st op cn) (.inr (.inl k)))
      (fun r => (w573943 e cd st op w233073 w415444 (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  trans ∏ s, (w233073 s).elim 1 (Sum.elim (op · w) 1)
  · refine prod_congr rfl fun s _ => ?_
    rcases hs : w233073 s with _ | c | i <;> try exact w565327 e h0 _ _
    simp only [w573943, Sum.elim_inl, hs]
    exact w343973 e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
  rw [← prod_filter_ne_one]
  refine (prod_image (f := fun o : Option (C ⊕ Λ) => o.elim 1 (Sum.elim (op · w) 1))
    fun s hs s' _ h' => ?_).symm.trans ((prod_subset (subset_univ _) fun o _ ho => ?_).trans
    (by simp))
  · rcases hj : w233073 s with _ | j; · simp [hj] at hs
    exact hu s s' j hj (h' ▸ hj)
  · rcases o with _ | c | i <;> try rfl
    by_contra w713276
    obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun h1 => w713276 (by simp [h1])
    exact ho (mem_image.2 ⟨s, by simpa [hs] using w713276, hs⟩)

lemma w177400 (ho : ∀ j, v089970 st op true j ↔ ∃ s, w415444 s = some j) (x : T → w689164 l) (w : Λ → w689164 l) :
    (∀ i, v795985 x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((w415444 s).bind (w591572 st)).elim 0 x = (w573943 e cd st op w233073 w415444 (.inr s)).elim 0 w := by
  constructor
  · refine fun H => ⟨fun i hi => by simpa [hi, v795985] using H i, fun s => ?_⟩
    rcases hs : w415444 s with _ | _ | i
    · simp [w573943, hs]
    · simpa [v089970, w591572] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩; have h2 := H i
      rcases hst : st i with _ | _ | t <;> simp_all [v089970, w591572, w573943, w844360, v795985]
  · rintro ⟨h1, h2⟩ i; rcases hst : st i with _ | _ | t
    iterate 2 simp_all [v795985]
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [v089970, w591572, hst])
      simpa [w573943, hs, w591572, w844360, hst, v795985, eq_comm] using h2 s

lemma w389193 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (w621878 : cn none = 0) (hc :
    cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.w588642 Λ (op c))
    (hi : ∀ j, v089970 st op false j ↔ ∃ s, w233073 s = some j) (ho : ∀ j, v089970 st op true j ↔ ∃ s, w415444 s =
      some j)
    (hu : ∀ s s' j, w233073 s = some j → w233073 s' = some j → s = s') (x : T → w689164 l) :
    w820043 e cd (fun s => (w233073 s).elim 0 (w653717 e cd st op cn))
      (fun s k => (w415444 s).elim 0 (w653717 e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((w415444 s).bind
        (w591572 st)).elim 0 x) =
      ∑ w, v777704 (∀ i, v795985 x (st i) (w i)) * ∏ c, op c w := by
  have hS := w177400 e cd st op w233073 w415444 ho x
  simp only [w820043, v777704, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine (congrArg (Finset.sum · _) (?_ : _ = image (fun w J => (w573943 e cd st op w233073 w415444 (.inl J)).elim
    0 w)
    (filter (fun w => ∀ i, v795985 x (st i) (w i)) univ))).trans ((sum_image fun w hw w' hw' h =>
    funext fun i => ?_).trans (sum_congr rfl fun w hw =>
    w212796 e cd st op w233073 w415444 hc h0 h hi hu ((hS w).1 (mem_filter.1 hw).2).1))
  · ext u; simp only [mem_filter, mem_univ, true_and, mem_image]
    refine (Iff.of_eq (congrArg (w290879 · _) (funext₂ fun J k => ?_))).trans
      ((w326076 w621878 (w573943 e cd st op w233073 w415444) _).trans ?_)
    · rcases J with ⟨s, r⟩ | s <;> simp only [w573943, Sum.elim_inl, Sum.elim_inr] <;>
        [cases w233073 s; cases w415444 s] <;> simp [w653717, w621878]
    simp only [w746170 e cd st op w233073 w415444 hi ho]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, hS, funext_iff, eq_comm, and_assoc, and_comm,
      and_left_comm]
  by_cases hs : st i = none
  · rw [((hS w).1 (by simpa using hw)).1 i hs, ((hS w').1 (by simpa using hw')).1 i hs]
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    simpa [w573943, hs', w844360] using congrFun h (s, 0)

end
end w357961.v810778.w733118
