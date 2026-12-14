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
  by_cases h : 𝓜.w588642 Λ f
  swap
  · exact ⟨0, 0, fun _ => none, fun _ h' => absurd h' h⟩
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨cd k, fun p => Function.extend (e k) sh 0 p.1 p.2, Function.extend (e k) arg fun _ => none,
    fun hc _ w => ?_⟩
  rw [v963957, Fintype.prod_eq_single k fun k' hk => ite_eq_right fun q => hk (hc q).symm, ite_eq_left rfl, h]
  simp only [(e k).injective.extend_apply]

def w838393 {Λ : Type} (f : (Λ → w689164 l) → w654877) : Fin w091031 → F := (w601061 e cd Λ f).choose
def w268100 {Λ : Type} (f : (Λ → w689164 l) → w654877) : Fin (a + 1) × Fin l → F := (w601061 e cd Λ f).choose_spec.choose
def w120232 {Λ : Type} (f : (Λ → w689164 l) → w654877) : Fin (a + 1) → Option Λ :=
  (w601061 e cd Λ f).choose_spec.choose_spec.choose
lemma w941795 {Λ : Type} {f : (Λ → w689164 l) → w654877} (hc : cd.Injective) (h : 𝓜.w588642 Λ f) (w : Λ → w689164 l) :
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

lemma w207718 {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : v089970 st op b j) (r : Fin (a + 1)) :
    w844360 e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [w844360, Sum.elim_inl]
    split_ifs with q
    · simp
    · intro d
      simp [d, hi] at q
  · rintro ⟨⟩
    cases b <;> simp [v089970, w591572, hi] at hj

lemma w343973 {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.w588642 Λ (op c)) {w : Λ → w689164 l}
    (hw : ∀ i, st i = none → w i = 0) :
    v963957 e cd (fun k => w653717 e cd st op cn (.inl c) (.inl k)) (fun k => w653717 e cd st op cn (.inl c) (.inr (.inl k)))
      (fun r => (w844360 e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [w941795 e cd hc h]
  refine congrArg (v963957 e cd _ _) (funext fun r => ?_)
  simp only [w844360, Sum.elim_inl]
  split_ifs with d
  · obtain ⟨i, hi, hs⟩ := Option.map_eq_some_iff.1 d
    rw [hi]
    exact (hw i hs).symm
  · rfl

variable {w809819 w758987 : Type} [Fintype w809819] [Fintype w758987] (w233073 : w809819 → Option (C ⊕ Λ)) (w415444 : w758987 → Option (C ⊕ Λ))

def w573943 : w809819 × Fin (a + 1) ⊕ w758987 → Option Λ :=
  Sum.elim (fun j => (w233073 j.1).bind (w844360 e cd st op · j.2)) fun s => (w415444 s).bind (w844360 e cd st op · 0)

lemma w746170 (hi : ∀ j, v089970 st op false j ↔ ∃ s, w233073 s = some j) (ho : ∀ j, v089970 st op true j ↔ ∃ s, w415444 s = some j)
    (i : Λ) : (∀ j, w573943 e cd st op w233073 w415444 j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun H => ?_⟩
  · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [w573943, hs, w844360])
  · rintro (⟨s, r⟩ | s) H' <;> obtain ⟨j, hj, hn⟩ := Option.bind_eq_some_iff.1 H'
    · exact w207718 e cd st op H ((hi j).2 ⟨_, hj⟩) _ hn
    · exact w207718 e cd st op H ((ho j).2 ⟨_, hj⟩) _ hn

lemma w212796 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.w588642 Λ (op c)) (hi : ∀ j, v089970 st op false j ↔ ∃ s, w233073 s = some j)
    (hu : ∀ s s' j, w233073 s = some j → w233073 s' = some j → s = s') {w : Λ → w689164 l} (hw : ∀ i, st i = none → w i = 0) :
    ∏ s, v963957 e cd (fun k => (w233073 s).elim 0 (w653717 e cd st op cn) (.inl k))
      (fun k => (w233073 s).elim 0 (w653717 e cd st op cn) (.inr (.inl k)))
      (fun r => (w573943 e cd st op w233073 w415444 (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  refine (prod_congr rfl fun s _ => ?_).trans ((w973816 w233073 (Sum.elim (op · w) 1) ?_).trans (by simp))
  · simp only [w573943, Sum.elim_inl]
    rcases hs : w233073 s with _ | c | i
    · exact w565327 e h0 _ _
    · exact w343973 e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
    · exact w565327 e h0 _ _
  · rintro (c | i) hc
    · obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun d => hc (congrFun d w)
      exact ⟨s, hs, fun t ht => hu _ _ _ ht hs⟩
    · exact absurd rfl hc

lemma w177400 (ho : ∀ j, v089970 st op true j ↔ ∃ s, w415444 s = some j) (x : T → w689164 l) (w : Λ → w689164 l) :
    (∀ i, v795985 x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((w415444 s).bind (w591572 st)).elim 0 x = (w573943 e cd st op w233073 w415444 (.inr s)).elim 0 w := by
  refine ⟨fun H => ⟨fun i hi => by simpa [hi, v795985] using H i, fun s => ?_⟩, fun H i => ?_⟩
  · rcases hs : w415444 s with _ | c | i
    · simp [w573943, hs]
    · simpa [v089970, w591572] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩
      have h2 := H i
      rcases d : st i with _ | _ | _ <;> simp_all [v089970, w591572, v795985, w573943, w844360]
  · rcases d : st i with _ | _ | u
    · exact H.1 i d
    · trivial
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [v089970, w591572, d])
      simpa [w573943, hs, w591572, d, w844360, v795985, eq_comm] using H.2 s

lemma w389193 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (w621878 : cn none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.w588642 Λ (op c))
    (hi : ∀ j, v089970 st op false j ↔ ∃ s, w233073 s = some j) (ho : ∀ j, v089970 st op true j ↔ ∃ s, w415444 s = some j)
    (hu : ∀ s s' j, w233073 s = some j → w233073 s' = some j → s = s') (x : T → w689164 l) :
    w820043 e cd (fun s => (w233073 s).elim 0 (w653717 e cd st op cn))
      (fun s k => (w415444 s).elim 0 (w653717 e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((w415444 s).bind (w591572 st)).elim 0 x) =
      ∑ w, v777704 (∀ i, v795985 x (st i) (w i)) * ∏ c, op c w := by
  have e1 : ∀ (o : Option (C ⊕ Λ)) r, (fun k => o.elim 0 (w653717 e cd st op cn) (.inr (.inr (r, k)))) =
      cn (o.bind (w844360 e cd st op · r)) := by
    rintro (_ | _) _
    · exact w621878.symm
    · rfl
  have e2 : Sum.elim (fun (j : w809819 × _) k => (w233073 j.1).elim 0 (w653717 e cd st op cn) (.inr (.inr (j.2, k))))
      (fun s k => (w415444 s).elim 0 (w653717 e cd st op cn) (.inr (.inr (0, k)))) =
      fun j => cn (w573943 e cd st op w233073 w415444 j) := by
    ext1 (_ | _) <;> exact e1 ..
  rw [w820043, e2]
  simp only [w326076 w621878, w746170 e cd st op w233073 w415444 hi ho]
  simp only [w177400 e cd st op w233073 w415444 ho, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine (w354934 (fun w j => (w573943 e cd st op w233073 w415444 (.inl j)).elim 0 w)
    (fun w H => ⟨⟨w, H.1, fun _ => rfl, H.2⟩, w212796 e cd st op w233073 w415444 hc h0 h hi hu H.1⟩)
    (fun w w' H H' d => funext fun i => ?_) fun u ⟨w, h1, h2, h3⟩ => ?_).symm
  · by_cases hs : st i = none
    · rw [H.1 i hs, H'.1 i hs]
    · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
      simpa [w573943, hs, w844360] using congrFun d (s, 0)
  · cases funext h2
    exact ⟨w, ⟨h1, h3⟩, rfl⟩

end
end w357961.v810778.w733118
