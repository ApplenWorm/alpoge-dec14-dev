import P.M51216

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w057328
open _root_.w439130.w705092.Order

private theorem w169276 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω Ω' : Set X} (h : v431334 G π Ω) (w976298 : Ω' ⊆ Ω) : v431334 G π Ω' where
  covering := h.covering.mono w976298
  cont := h.cont
  inv := h.inv
  surj x hx := h.surj x (w976298 hx)
  trans z z' hz w808970 := h.trans z z' (w976298 hz) w808970

private theorem w191202 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    IsOpen (w940834 e r) ∧ w940834 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow e
  refine ⟨isOpen_ne.inter (isOpen_lt hc continuous_const), inter_mem_nhdsWithin _ ?_⟩
  exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [zero_pow he.ne'] using hr))

private theorem w291692 (β : Option ℂ) (e : ℕ) : MeromorphicAt (w946858 β e) 0 := by
  cases β with
  | none => exact ((MeromorphicAt.id 0).pow e).inv
  | some b => exact (analyticAt_const.add ((analyticAt_id).pow e)).meromorphicAt

private theorem w313028 {X : Type} [TopologicalSpace X] {C C' : w166840 X 1} (hp : C'.p = C.p)
    (w976298 : C'.Ω ⊆ C.Ω) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (w234761 : C'.w038698 β e σ r) (i : Fin k) : C.w650034 (σ i) := by
  obtain ⟨hr, -, hi, -⟩ := w234761
  obtain ⟨he, -, hcont, hmaps⟩ := hi i
  obtain ⟨hopen, hmem⟩ := w191202 he hr
  refine ⟨?_, fun j => ?_⟩
  · filter_upwards [hmem] with t ht
    exact ⟨hcont.continuousAt (hopen.mem_nhds ht), w976298 (hmaps t ht).1⟩
  · rw [Subsingleton.elim j 0]
    refine (w291692 (β i) (e i)).congr ?_
    filter_upwards [hmem] with t ht
    rw [← hp]
    exact ((hmaps t ht).2).symm

theorem w542174 : w994491 := by
  intro w727006 w655931 shrink w364316 X Z G T _ _ _ _ _ _ C π c s ψ L hC w300189 w214026 hc hψ hL hs w335641 w691869
  have hB : {t | ¬w233207 C π s (v749107 t)}.Finite := w655931 X Z G C π s L hC w300189 hL hs w335641
  obtain ⟨Δ', w217862, -, w123776⟩ := shrink X C _ hC hB
  set C' : w166840 X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬w233207 C π s (v749107 t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  obtain ⟨hL', w244574⟩ := w123776 L hL
  obtain ⟨hψ', w152758⟩ := w123776 ψ hψ
  have hcont : ∀ φ, C'.w021741 φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((w727006.w998366 1 X C' w217862).2.2.2.2.2.2.2.2 φ hφ).1
  have w270241 : w736986 G C' π c s L := by
    refine ⟨w217862, w169276 w300189 hsub, w214026, hc, ?_, hcont L hL', ?_⟩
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
  choose a ha using fun i => hE.2.2.2.1 ψ i hψ'
  have w498994 : ∀ i, w218170 G π (σ i) (w492574 c (-a i)) := fun i =>
    w691869 (σ i) (a i) (w313028 (C := C) (C' := C') rfl hsub w234761 i) (ha i)
  have w809152 : C'.w580764 L (C'.v838020 L) := ((w727006.degree X C' w217862).2.2.2.2 L hL').1
  have hbound := w364316 X Z G T C' π c s L (C'.v838020 L) k β e σ r₀ (fun i => -a i) w270241 w809152 w234761 w498994
  have w117169 : C'.v838020 ψ = -∑ i, a i :=
    (w727006.degree X C' w217862).1 _ _ (hE.2.2.2.2.1 ψ a (hcont _ hψ') ha)
  rw [← w152758, ← w244574, w117169]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end w439130.w705092.w057328
