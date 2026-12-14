module
public import P.M58418
public import P.M91243
public import P.M97464
public import P.M17862
public import P.M11483
public import P.M52545
public import P.M47067
public import P.M30268
public import P.M74183
public import P.M88122

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace w883580.Field.v690086.w993584.w152663
open w357961 w357961.w080701 w903466 w883580

theorem w561902 {K : Type} [Field K] (W : w058570 K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, w131897 → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (w392675 W Z t).v463997 = 0 := by
  have key : ∀ l : List W.M.F, (∀ x ∈ l, x.v463997 = 0) → (l.foldr (· ⊞₂ ·) 0).v463997 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using w560912.w745794
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, w560912.w115079, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold w392675 w381257
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [w560912.w064075, w883580.w538099 W (hL j), mul_zero]

end w883580.Field.v690086.w993584.w152663

namespace w883580.Field.v690086.w993584.w524491
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w503013 (w : w178017 L) (p : v921748 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    (X : ∀ α, w131897 → w778835 w.D (q α)) (hX : w369767 fun o α => X α o) (y : w.W.M.F) (s t : κ → ℝ≥0) (w282358 : ℝ≥0)
    (hst : s = w282358 • t) :
    (w.v485645 p).b y ((w.v485645 p).v885041 (w464398 w p X s)) ≤
      w282358 * w530770 (w.w420401 p y) (w392675 (w.A.res p.1.P) (fun α => w487558 p (X α)) t) + 2 * w225675 y.w219048 := by
  have hU := w834876.mp hX
  have hL : ∀ α, Loc (w487558 p (X α)) := fun α => (hU.1 α).1.comp fun x => p.1.ι (w136914 (w.v072991 1) x)
  have hC : w380137 fun α => w487558 p (X α) := w908958 hU.2 fun _ x => p.1.ι (w136914 (w.v072991 1) x)
  have hs : w464398 w p X s = w282358 • w464398 w p X t := by
    rw [hst]
    exact w568908 w.W w282358 t
  have w418967 : w.w420401 p (w464398 w p X t) = w392675 (w.A.res p.1.P) (fun α => w487558 p (X α)) t :=
    w239031 w p hC hL t
  have hm : (w392675 (w.A.res p.1.P) (fun α => w487558 p (X α)) t).v463997 = 0 :=
    w152663.w561902 _ hL t
  have w749115 : w357961.v296260 ((w.A.res p.1.P).M.Sub Unit) = 1 := w322504.w948958.trans (w.A.res p.1.P).mass
  rw [hs]
  refine (w883580.Field.v640539.w337537 (w.res p) y (w464398 w p X t) w282358).trans (le_of_eq ?_)
  change w282358 * w530770 (w.w420401 p y).w219048 (w.w420401 p (w464398 w p X t)).w219048 + 2 * w225675 y.w219048 = _
  rw [w418967, w560912.w401340 w749115, hm, mul_zero, sub_zero]

end w883580.Field.v690086.w993584.w524491
