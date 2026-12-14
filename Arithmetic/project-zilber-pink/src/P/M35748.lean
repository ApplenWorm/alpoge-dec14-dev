module
public import P.M34093
public import P.M58418
public import P.M27684
import P.M47067
import P.M79006

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w252759
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w326594 (w : w178017 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, w521195 (u i)) : w521195 (w381257 s u) := by
  unfold w381257
  have key : ∀ l : List σ, (∀ i ∈ l, w521195 (u i)) → w521195 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.w175832
      exact w357961.w080701.w368836.w019281
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.w038301 w.tov166225.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem w048620 (w : w178017 L) {Δ : Type} {Z : w131897 → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, w080701.v050344 Z (u i)) : w080701.v050344 Z (w381257 s u) := by
  unfold w381257
  have key : ∀ l : List σ, (∀ i ∈ l, w080701.v050344 Z (u i)) →
      w080701.v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact w834850 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact w181844.w005887 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

open Classical in
theorem w781229 {w : w178017 L} {c c₂ cF : ℕ} {sc : w816080} {g : w566519} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA w563421 : κ → ℕ} {S : κ → v088177 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
    {X : ∀ α, w131897 → w778835 w.D (q α)} {V : ∀ α, w131897 → Θ α} {Ps : Finset (v921748 L)} {s : κ → v921748 L → ℝ}
    (hyp : w572497 w c sc g σ iA w563421 S q X V Ps s) (U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps)
    (p : v921748 L) (hp : p ∈ Ps) :
    letI := U.lv.w536504
    w741691 w J X V U.lv.w421579 s p ≤
      (w.v485645 p).b (U.lv.Λ.v749107 U.lv.w117843)
          ((w.v485645 p).v885041 (w464398 w p (fun α => U.lv.w117843 (w663863 ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.w536504
  set W₁ : w131897 → ∀ γ, w778835 w.D (w115894 (Ps := Ps) g sc.T sc.n q γ) := fun o γ => U.lv.w117843 γ o with w983782
  have w286148 := (w250976 (E := W₁) (E' := fun o α => V α o)).mp U.lv.w802675
  obtain ⟨w510606, w406998, hVW⟩ := w286148
  have w168011 := (w834876 (E := U.lv.w117843)).mp w510606
  have w990265 : ∀ γ, w704569 (U.lv.w117843 γ) W₁ := fun γ o o' h => congrFun h γ
  have hΛ : w521195 (U.lv.Λ.v749107 U.lv.w117843) :=
    w326594 w _ fun γ _ => U.lv.Λ.w252960 γ (U.lv.w117843 γ) (w168011.1 γ)
  have w961707 : w080701.v050344 W₁ (U.lv.Λ.v749107 U.lv.w117843) :=
    w048620 w _ fun γ _ => v050344.mono (U.lv.Λ.fix γ (U.lv.w117843 γ) (w168011.1 γ)) (w990265 γ)
  set E : ∀ _ : κ, w131897 → w637941 p.1.P := fun α o => p.1.ι (w.w623945 1 (X α) o) with w730890
  have hE : ∀ α, w704569 (E α) W₁ := by
    intro α o o' h
    have h1 := congrFun h (Sum.inl α)
    simp only [w983782, U.lv.w427814] at h1
    simp only [w730890, w178017.w623945, h1]
  have w090455 := ((w834876 (E := fun α o => (X α o, V α o))).mp hyp.w405995).2
  have w952469 : w380137 E := w908958 w090455 (fun α w139685 => p.1.ι (w136914 (w.v072991 1) w139685.1))
  have key := w.w795590 p w510606.1 w406998 hVW.symm hΛ w961707 hE w952469 (fun α => (s α p).toNNReal)
  have w257099 : w464398 w p (fun α => U.lv.w117843 (w663863 ⟨p, hp⟩ 0 α)) (fun α => (s α p).toNNReal) =
      w883580.w392675 w.W E (fun α => (s α p).toNNReal) := by
    have w512847 : (fun α o => p.1.ι (w.w623945 1 (U.lv.w117843 (w663863 (n := sc.n) ⟨p, hp⟩ 0 α)) o)) = E := by
      funext α o
      exact congrArg (fun Y : w131897 → w778835 w.D (w115894 (Ps := Ps) g sc.T sc.n q (Sum.inl α)) =>
        p.1.ι (w.w623945 1 Y o)) (U.lv.w427814 α)
    unfold w464398
    exact congrArg (fun Z => w883580.w392675 w.W Z (fun α => (s α p).toNNReal)) w512847
  have hsum : ∑ α, ((s α p).toNNReal : ℝ) * Real.log (Fintype.card (Θ α)) =
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hyp.weights α p).1]
  rw [w257099, ← hsum]
  unfold w741691
  rw [← U.lv.w971033]
  exact key

end w883580.Field.v690086.w252759
