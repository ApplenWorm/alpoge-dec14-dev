module
public import P.M58418
public import P.M27684
public import P.M03106

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w223619
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w677037 (w : w178017 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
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

theorem w615203 (w : w178017 L) {Δ : Type} {Z : w131897 → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, w080701.v050344 Z (u i)) : w080701.v050344 Z (w381257 s u) := by
  intro g hg
  rw [w093033]
  unfold w381257
  congr 1
  exact List.map_congr_left fun i hi => hu i (Finset.mem_toList.1 hi) g hg

end w883580.Field.v690086.w993584.w223619

namespace w883580.Field.v690086.w993584.w524491
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w431080 {c c₂ cF : ℕ} (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ)
    (hC : w572497 w c sc g σ iA w563421 S q X V Ps s) (U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps) (p : v921748 L) :
    letI := U.lv.w536504
    w741691 w J X V U.lv.w421579 s p ≤
      (w.v485645 p).b (U.lv.Λ.v749107 U.lv.w117843) ((w.v485645 p).v885041 (w464398 w p X fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.w536504
  have hu := w250976.mp U.lv.w802675
  have hW := w834876.mp hu.1
  have w990265 : ∀ γ, w704569 (U.lv.w117843 γ) (fun o γ' => U.lv.w117843 γ' o) := fun γ o o' h => congrFun h γ
  have hΛ : w521195 (U.lv.Λ.v749107 U.lv.w117843) :=
    w223619.w677037 w _ fun γ _ => U.lv.Λ.w252960 γ _ (hW.1 γ)
  have w961707 : w080701.v050344 (fun o γ' => U.lv.w117843 γ' o) (U.lv.Λ.v749107 U.lv.w117843) :=
    w223619.w615203 w _ fun γ _ => (U.lv.Λ.fix γ _ (hW.1 γ)).mono (w990265 γ)
  have hE : ∀ α, w704569 (fun o => p.1.ι (w.w623945 1 (X α) o)) (fun o γ' => U.lv.w117843 γ' o) := by
    intro α o o' h
    have h1 : X α o = X α o' := by
      have h2 : U.lv.w117843 (Sum.inl α) o = U.lv.w117843 (Sum.inl α) o' := congrFun h (Sum.inl α)
      rwa [U.lv.w427814] at h2
    simp only [w178017.w623945, h1]
  have w952469 : w380137 (fun α o => p.1.ι (w.w623945 1 (X α) o)) := by
    refine w883580.w380137.w318014 (w834876.mp hC.w405995).2 fun α o o' h => ?_
    have h1 : X α o = X α o' := congrArg Prod.fst h
    simp only [w178017.w623945, h1]
  have key := w178017.w795590 w p hu.1.1 hu.2.1 hu.2.2.symm hΛ w961707 hE w952469 (fun α => (s α p).toNNReal)
  have hs : ∀ α, ((s α p).toNNReal : ℝ) = s α p := fun α => Real.coe_toNNReal _ (hC.weights α p).1
  simp only [hs] at key
  unfold w741691 w464398
  rw [← U.lv.w971033]
  exact key

end w883580.Field.v690086.w993584.w524491
