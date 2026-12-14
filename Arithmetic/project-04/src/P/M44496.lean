import P.M40020

noncomputable section

open Set Filter Topology

namespace w439130.w705092.Order
open w772194 (v506607 w142498)

private theorem w394464 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} (h : v431334 G π univ) (Ω : Set X) : v431334 G π Ω where
  covering := h.covering.mono (subset_univ Ω)
  cont := h.cont
  inv := h.inv
  surj x _ := h.surj x (mem_univ x)
  trans z z' _ hz := h.trans z z' (mem_univ _) hz

private theorem w455822 {X : Type} [TopologicalSpace X] {d : ℕ} (C : w166840 X 1) (y : X → v506607 (d + 2))
    (hy : C.w919787 y) : C.w026923 (v034202 y) := by
  refine ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨?_, rfl⟩⟩
  show 0 < ∑ i, ‖y x i‖ ^ 2
  have h1 : ‖y x 1‖ ^ 2 = 1 := by rw [(hy.2.1 x).2.2]; simp
  calc (0 : ℝ) < ‖y x 1‖ ^ 2 := by rw [h1]; exact one_pos
    _ ≤ ∑ i, ‖y x i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)

theorem w212833 : w357914 := by
  intro w727006 w789915 w655931 shrink w222166 d A X Z _ _ _ C y π ι s L hC hy w275348 hL hs w335641
  have w300189 : ∀ Ω, v431334 A.G π Ω := w394464 w275348.1
  have hB : {t | ¬w233207 C π s (v749107 t)}.Finite := w655931 X Z A.G C π s L hC (w300189 _) hL hs w335641
  obtain ⟨Δ', w217862, w245098, w123776⟩ := shrink X C _ hC hB
  set C' : w166840 X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬w233207 C π s (v749107 t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  have w718987 : C.w021741 (v034202 y) := Submodule.subset_span (w455822 C y hy)
  obtain ⟨hL', w244574⟩ := w123776 L hL
  obtain ⟨w986102, w697358⟩ := w123776 _ w718987
  have hcont : ∀ φ, C'.w021741 φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((w727006.w998366 1 X C' w217862).2.2.2.2.2.2.2.2 φ hφ).1
  have w270241 : w736986 A.G C' π A.c s L := by
    refine ⟨w217862, w300189 _, A.w292255, A.w475532, ?_, hcont L hL', ?_⟩
    · exact ⟨fun O σ hσ => hs.1 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hsub (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩,
        hs.2.imp fun K hK x hx => hK x (hsub hx)⟩
    · intro ξ x hx
      have hA : w233207 C π s (v749107 (C.p x 0)) := by
        by_contra h
        exact hx.1.2 h
      have w167635 : C.p x = v749107 (C.p x 0) := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      exact hA x ⟨hx.1.1, w167635⟩
  obtain ⟨k, β, e, σ, r₀, w234761⟩ := w727006.w076362 X C' w217862
  have hE := w727006.w446309 X C' k β e σ r₀ w217862 w234761
  choose a ha using fun i => hE.2.2.2.1 (v034202 y) i w986102
  have w836948 : ∀ i, w197217 A.G π A.c (σ i) (-a i) := by
    intro i
    have w926604 : ∀ j, MeromorphicAt (fun t => (y ∘ σ i) t j) 0 := fun j =>
      (hE.2.1 _ (w245098 _ (hy.2.2 j)).1).mp (w245098 _ (hy.2.2 j)) i
    have key := w789915 d A (y ∘ σ i) (a i) w926604
      (Filter.Eventually.of_forall fun t => ⟨(hy.2.1 _).1, (hy.2.1 _).2.1⟩) (ha i)
    unfold w197217 at key ⊢
    filter_upwards [key] with r hr γ hγ w006247 g hg
    refine hr (ι ∘ γ) (w275348.2.1.comp_continuousOn hγ) (fun θ hθ => ?_) g ?_
    · simp only [Function.comp]
      rw [w275348.2.2.2, w006247 θ hθ]
    · simp only [Function.comp]
      rw [hg, w275348.2.2.1]
  have : Nonempty A.T := ⟨A.t₀⟩
  have w809152 : C'.w580764 L (C'.v838020 L) := ((w727006.degree X C' w217862).2.2.2.2 L hL').1
  have hbound := w222166 X Z A.G A.T C' π A.c s L (C'.v838020 L) k β e σ r₀ (fun i => -a i) w270241 w809152
    w234761 w836948
  have w571996 : C'.v838020 (v034202 y) = -∑ i, a i :=
    (w727006.degree X C' w217862).1 _ _ (hE.2.2.2.2.1 (v034202 y) a (hcont _ w986102) ha)
  rw [← w697358, ← w244574, w571996]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end w439130.w705092.Order
