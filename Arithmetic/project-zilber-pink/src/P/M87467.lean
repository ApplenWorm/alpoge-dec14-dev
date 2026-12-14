module
public import P.M28274
public import P.M11483
public import P.M47972
public import P.M44202
public import P.M77058
public import P.M19620
public import P.M69815
public import P.M24757
public import P.M79006

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace w883580.Field.v690086.w761649
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w526773 {Δ : Type} {Z : w131897 → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (h0 : w080701.v050344 Z (0 : w.W.M.F)) (hu : ∀ i ∈ s, w080701.v050344 Z (u i)) :
    w080701.v050344 Z (w381257 s u) := by
  unfold w381257
  have key : ∀ l : List σ, (∀ i ∈ l, w080701.v050344 Z (u i)) →
      w080701.v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact w181844.w005887 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem w879462 {σ : Type} (s : Finset σ) {u : σ → w.W.M.F} (h0 : w521195 (0 : w.W.M.F))
    (hu : ∀ i ∈ s, w521195 (u i)) : w521195 (w381257 s u) := by
  unfold w381257
  have key : ∀ l : List σ, (∀ i ∈ l, w521195 (u i)) → w521195 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.w038301 w.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

end w883580.Field.v690086.w761649

namespace w883580.Field.v690086.w590952
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w370088 (p : v921748 L) {Γ₁ : Type} {W₁ : w131897 → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, w131897 → Θ α} (hV : w369767 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : w521195 Λ) (w961707 : w080701.v050344 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, w131897 → Γ α} (hE : ∀ α, w704569 (E α) W₁) (w952469 : w380137 E) (s : κ → ℝ≥0) :
    (w.v485645 p).b Λ ((w.v485645 p).v885041 (w883580.w392675 w.W (fun α => v908891 (E α) (V α)) s)) ≤
      (w.v485645 p).b Λ ((w.v485645 p).v885041 (w883580.w392675 w.W E s)) := by
  classical
  have hK : ∃ c : L, c ≠ 0 ∧ c ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  set Z' := w761649.w094845 E V with hZ'
  have w222497 : w380137 Z' := w761649.w926259 hV hVW hE w952469
  have w533373 : ∀ j, Loc (Z' j) := w222497.1
  set w014643 : Finset κ → κ ⊕ κ → ℝ≥0 := fun S => Sum.elim s fun α => if α ∈ S then s α else 0 with htS
  have w286148 : w883580.w392675 w.W (fun α => v908891 (E α) (V α)) s = w883580.w392675 w.W Z' (w014643 Finset.univ) := by
    have hα : ∀ α, s α • w851296 w.W (v908891 (E α) (V α)) =
        w883580.w392675 w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) := by
      intro α
      rw [w883580.w568908]
      have h := w883580.w853629 w.W w222497 w533373 (i := Sum.inl α) (j := Sum.inr α) Sum.inl_ne_inr
      rw [← h]
      rfl
    unfold w883580.w392675
    rw [show (fun α => s α • w851296 w.W (v908891 (E α) (V α))) = fun α =>
        w883580.w392675 w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) from funext hα]
    rw [w883580.w685882 w.W hK w222497 w533373]
    unfold w883580.w392675
    congr 2
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  have w082290 : w883580.w392675 w.W E s = w883580.w392675 w.W Z' (w014643 ∅) := by
    have hα : ∀ α, s α • w851296 w.W (E α) = w883580.w392675 w.W Z' (Pi.single (Sum.inl α) (s α)) := by
      intro α
      rw [w883580.w801805]
      rfl
    conv_lhs => unfold w883580.w392675
    rw [show (fun α => s α • w851296 w.W (E α)) = fun α => w883580.w392675 w.W Z' (Pi.single (Sum.inl α) (s α)) from
      funext hα]
    rw [w883580.w685882 w.W hK w222497 w533373]
    congr 1
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  rw [w286148, w082290]
  have hF0 : ∀ {Δ : Type} (w101007 : w131897 → Δ), w704569 W₁ w101007 → w080701.v050344 w101007 (0 : w.W.M.F) := by
    intro Δ w101007 hW
    have h := w181844.w979112 (v050344.mono (w866599 (W := w.W) hW₁) hW) (0 : ℝ≥0)
    rwa [w903466.zero_smul'] at h
  have w595136 : w521195 (0 : w.W.M.F) := by
    have h := (w386961 (W := w.W) hW₁).smul (0 : ℝ≥0)
    rwa [w903466.zero_smul'] at h
  have key : ∀ S : Finset κ, (w.v485645 p).b Λ ((w.v485645 p).v885041 (w883580.w392675 w.W Z' (w014643 S))) ≤
      (w.v485645 p).b Λ ((w.v485645 p).v885041 (w883580.w392675 w.W Z' (w014643 ∅))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert a S ha ih =>
      refine le_trans ?_ ih
      have hsplit : w014643 (insert a S) = w014643 S + Pi.single (Sum.inr a) (s a) := by
        funext j
        rcases j with β | β
        · simp [htS, Pi.single_apply]
        · by_cases hβ : β = a
          · subst hβ
            simp [htS, ha]
          · simp [htS, hβ, Pi.single_apply]
      rw [hsplit, w883580.w794198 w.W hK w222497 w533373, w883580.w801805]
      set w101007 : w131897 → Γ₁ × (∀ β : {β : κ // β ≠ a}, Θ β.1) := v908891 W₁ fun o β => V β.1 o with w179284
      have hW : w704569 W₁ w101007 := fun o o' h => congrArg Prod.fst h
      have hind : Indep (V a) w101007 := w761649.w400244 hV hVW a
      have w335024 : w080701.v050344 w101007 (w883580.w392675 w.W Z' (w014643 S)) := by
        unfold w883580.w392675
        refine w761649.w526773 w _ (hF0 w101007 hW) ?_
        intro j _
        rcases j with α | β
        · exact w181844.w979112 (v050344.mono (w866599 (W := w.W) (w533373 (Sum.inl α)))
            fun o o' h => hE α o o' (congrArg Prod.fst h)) _
        · by_cases hβ : β ∈ S
          · have w713276 : β ≠ a := fun h => ha (h ▸ hβ)
            exact w181844.w979112 (v050344.mono (w866599 (W := w.W) (w533373 (Sum.inr β)))
              fun o o' h => congrFun (congrArg Prod.snd h) ⟨β, w713276⟩) _
          · have h0 : w014643 S (Sum.inr β) = 0 := by simp [htS, hβ]
            rw [h0, w903466.zero_smul']
            exact hF0 w101007 hW
      have w769552 : w521195 (w883580.w392675 w.W Z' (w014643 S)) := by
        unfold w883580.w392675
        exact w761649.w879462 w _ w595136 fun j _ => (w386961 (W := w.W) (w533373 j)).smul _
      exact w273531 (w448696 w.tov166225) p (w761649.w264627 hV a) hind w335024 w769552
        (v050344.mono w961707 hW) hΛ (s a)
  exact key Finset.univ

end w883580.Field.v690086.w590952
