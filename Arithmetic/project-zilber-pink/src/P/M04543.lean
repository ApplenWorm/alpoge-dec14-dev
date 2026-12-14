import Mathlib
import P.M36557

set_option autoImplicit false

namespace w581521.w632733

open Topology Filter Set

def w165293 {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B) (V : Set B) (s : B → E) : Prop := ContinuousOn s V ∧ ∀ c ∈ V, p (s c) = c

theorem w380205 {E B : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace B]
    {p : E → B} {U V : Set B} (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hVU : V ⊆ U) (hV : IsOpen V) (hVc : IsPreconnected V) {s s' : B → E}
    (hs : w165293 p V s) (hs' : w165293 p V s') {c₀ : B} (hc₀ : c₀ ∈ V) (h0 : s c₀ = s' c₀) :
    ∀ c ∈ V, s c = s' c := by
  set u := {c | ∀ᶠ c' in 𝓝 c, s c' = s' c'}
  set v := V ∩ (fun c => (s c, s' c)) ⁻¹' (Set.diagonal E)ᶜ
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have w573381 : IsOpen v := (hs.1.prodMk hs'.1).isOpen_inter_preimage hV isClosed_diagonal.isOpen_compl
  have hcover : V ⊆ u ∪ v := by
    intro c hc
    by_cases heq : s c = s' c
    · left
      have hmem : s c ∈ p ⁻¹' U := by
        show p (s c) ∈ U
        rw [hs.2 c hc]; exact hVU hc
      obtain ⟨e, hxe, hpe⟩ := hloc (s c) hmem
      have h1 : ∀ᶠ c' in 𝓝 c, s c' ∈ e.source :=
        (hs.1.continuousAt (hV.mem_nhds hc)).preimage_mem_nhds (e.open_source.mem_nhds hxe)
      have h2 : ∀ᶠ c' in 𝓝 c, s' c' ∈ e.source :=
        (hs'.1.continuousAt (hV.mem_nhds hc)).preimage_mem_nhds (e.open_source.mem_nhds (heq ▸ hxe))
      filter_upwards [h1, h2, hV.mem_nhds hc] with c' h1 h2 h3
      apply e.injOn h1 h2
      rw [← hpe, hs.2 c' h3, hs'.2 c' h3]
    · right; exact ⟨hc, fun h => heq h⟩
  have hdisj : V ∩ (u ∩ v) = ∅ := by
    ext c
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨-, hcu, w144612⟩
    exact w144612.2 hcu.self_of_nhds
  rcases (isPreconnected_iff_subset_of_disjoint.1 hVc) u v hu w573381 hcover hdisj with h | h
  · intro c hc; exact (h hc).self_of_nhds
  · exact absurd h0 (h hc₀).2

theorem w168339 {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} {U V : Set B} (hp : Continuous p) (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hVU : V ⊆ U) (hV : IsOpen V) {s : B → E} (hs : w165293 p V s) {W : Set B} (hWV : W ⊆ V)
    (hW : IsOpen W) : IsOpen (s '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨c, hc, rfl⟩
  have hmem : s c ∈ p ⁻¹' U := by
    show p (s c) ∈ U
    rw [hs.2 c (hWV hc)]; exact hVU (hWV hc)
  obtain ⟨e, hxe, hpe⟩ := hloc (s c) hmem
  have w494166 : IsOpen (W ∩ (V ∩ s ⁻¹' e.source)) :=
    hW.inter (hs.1.isOpen_inter_preimage hV e.open_source)
  have hO : IsOpen (e.source ∩ p ⁻¹' (W ∩ (V ∩ s ⁻¹' e.source))) :=
    e.open_source.inter (w494166.preimage hp)
  refine Filter.mem_of_superset (hO.mem_nhds ⟨hxe, ?_⟩) ?_
  · show p (s c) ∈ W ∩ (V ∩ s ⁻¹' e.source)
    rw [hs.2 c (hWV hc)]; exact ⟨hc, hWV hc, hxe⟩
  · rintro y ⟨hy, w072924, hyV, w336925⟩
    refine ⟨p y, w072924, ?_⟩
    apply e.injOn w336925 hy
    rw [← hpe, hs.2 _ hyV]

theorem w944550 {E B : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B]
    [LocallyConnectedSpace B]
    (p : E → B) (U : Set B) (G : Set (E → E)) (hp : Continuous p) (hU : IsOpen U)
    (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hG : ∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x)
    (hK : ∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) :
    IsCoveringMapOn p U := by
  intro b hb
  obtain ⟨K, hKc, w000881⟩ := hK b hb
  have w963781 : ∀ e ∈ K ∩ p ⁻¹' {b}, e ∈ p ⁻¹' U := fun e he => by
    have h2 : p e = b := he.2
    show p e ∈ U
    rw [h2]; exact hb
  choose ch w199896 w552236 using hloc
  have hFc : IsCompact (K ∩ p ⁻¹' {b}) := hKc.inter_right (isClosed_singleton.preimage hp)
  have w995398 : IsDiscrete (K ∩ p ⁻¹' {b}) :=
    IsDiscrete.of_openPartialHomeomorph p inter_subset_right
      (fun e he => ⟨ch e (w963781 e he), w199896 e (w963781 e he), (w552236 e (w963781 e he)).symm⟩)
  have w549770 : (K ∩ p ⁻¹' {b}).Finite := hFc.finite w995398
  have : Finite ↥(K ∩ p ⁻¹' {b}) := w549770.to_subtype
  set W := ⋃ k : ↥(K ∩ p ⁻¹' {b}), (ch k.1 (w963781 k.1 k.2)).source with w591657
  have w909655 : IsOpen W := isOpen_iUnion fun k => (ch k.1 (w963781 k.1 k.2)).open_source
  have hC : IsClosed (p '' (K \ W)) := ((hKc.diff w909655).image hp).isClosed
  have w532205 : b ∉ p '' (K \ W) := by
    rintro ⟨k, ⟨w966832, w074345⟩, hpk⟩
    apply w074345
    exact mem_iUnion.2 ⟨⟨k, w966832, hpk⟩, w199896 k _⟩
  have w390224 : ∀ k : ↥(K ∩ p ⁻¹' {b}), b ∈ (ch k.1 (w963781 k.1 k.2)).target := by
    intro k
    have h1 := (ch k.1 (w963781 k.1 k.2)).map_source (w199896 k.1 (w963781 k.1 k.2))
    rw [← w552236 k.1 (w963781 k.1 k.2)] at h1
    have h2 : p k.1 = b := k.2.2
    rwa [h2] at h1
  have hN : U ∩ (p '' (K \ W))ᶜ ∩ (⋂ k : ↥(K ∩ p ⁻¹' {b}), (ch k.1 (w963781 k.1 k.2)).target) ∩
      {b' | ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k} ∈ 𝓝 b :=
    inter_mem (inter_mem (inter_mem (hU.mem_nhds hb) (hC.isOpen_compl.mem_nhds w532205))
      ((Filter.iInter_mem).2 fun k => (ch k.1 (w963781 k.1 k.2)).open_target.mem_nhds (w390224 k))) w000881
  obtain ⟨V, ⟨hVo, w632953, w570581⟩, w805796⟩ := (LocallyConnectedSpace.open_connected_basis b).mem_iff.1 hN
  have hVU : V ⊆ U := fun c hc => (w805796 hc).1.1.1
  have w503237 : IsLocalHomeomorphOn p (p ⁻¹' U) := fun x hx => ⟨ch x hx, w199896 x hx, w552236 x hx⟩
  have w114966 : ∀ x, p x ∈ V → ∃ s, w165293 p V s ∧ s (p x) = x := by
    intro x hx
    obtain ⟨⟨⟨-, hxC⟩, w254762⟩, w895189⟩ := w805796 hx
    obtain ⟨g, hg, k, hk, rfl⟩ := w895189 x rfl
    have hpk : p k = p (g k) := ((hG g hg).2 k).symm
    have w074345 : k ∈ W := by
      by_contra w074345
      exact hxC ⟨k, ⟨hk, w074345⟩, hpk⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 w074345
    set e := ch j.1 (w963781 j.1 j.2) with he
    have w509353 : V ⊆ e.target := fun c hc => mem_iInter.1 (w805796 hc).1.2 j
    refine ⟨fun c => g (e.symm c), ⟨(hG g hg).1.comp_continuousOn (e.continuousOn_symm.mono w509353), ?_⟩, ?_⟩
    · intro c hc
      show p (g (e.symm c)) = c
      rw [(hG g hg).2, w552236 j.1 (w963781 j.1 j.2)]
      exact e.right_inv (w509353 hc)
    · show g (e.symm (p (g k))) = g k
      rw [← hpk, w552236 j.1 (w963781 j.1 j.2), ← he, e.left_inv hj]
  have hdisc : DiscreteTopology ↥(p ⁻¹' {b}) :=
    (IsDiscrete.of_openPartialHomeomorph p (subset_refl (p ⁻¹' {b}))
      (fun e he => by
        have hmem : e ∈ p ⁻¹' U := by
          have h2 : p e = b := he
          show p e ∈ U
          rw [h2]; exact hb
        exact ⟨ch e hmem, w199896 e hmem, (w552236 e hmem).symm⟩)).to_subtype
  rcases isEmpty_or_nonempty ↥(p ⁻¹' {b}) with hemp | w713276
  · refine IsEvenlyCovered.of_preimage_eq_empty _ (hVo.mem_nhds w632953) ?_
    ext x
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨s, hs, -⟩ := w114966 x hx
    exact hemp.false ⟨s b, hs.2 b w632953⟩
  · have hσ : ∀ i : ↥(p ⁻¹' {b}), ∃ s, w165293 p V s ∧ s b = i.1 := fun i => by
      have h2 : p i.1 = b := i.2
      obtain ⟨s, hs, hsi⟩ := w114966 i.1 (by rw [h2]; exact w632953)
      exact ⟨s, hs, by rw [h2] at hsi; exact hsi⟩
    choose σ w619246 w359668 using hσ
    have : Nonempty (B → E) := ⟨fun _ => (Classical.arbitrary ↥(p ⁻¹' {b})).1⟩
    have w102701 : ∀ i {W' : Set B}, W' ⊆ V → p ⁻¹' W' ∩ σ i '' V = σ i '' W' := by
      intro i W' hW'
      ext y
      constructor
      · rintro ⟨hy, c, hc, rfl⟩
        have : p (σ i c) = c := (w619246 i).2 c hc
        exact ⟨c, by rw [mem_preimage, this] at hy; exact hy, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, c, hW' hc, rfl⟩
        rw [mem_preimage, (w619246 i).2 c (hW' hc)]; exact hc
    have w789555 : ∀ i j : ↥(p ⁻¹' {b}), ∀ c ∈ V, ∀ c' ∈ V, σ i c = σ j c' → i = j := by
      intro i j c hc c' hc' h
      have hcc : c = c' := by
        have := congrArg p h
        rwa [(w619246 i).2 c hc, (w619246 j).2 c' hc'] at this
      subst hcc
      have := w380205 w503237 hVU hVo w570581.isPreconnected (w619246 i) (w619246 j) hc h b w632953
      apply Subtype.ext
      rw [← w359668 i, ← w359668 j, this]
    let t := hVo.trivializationDiscrete (f := p) (fun i : ↥(p ⁻¹' {b}) => σ i '' V) V
      (fun i W' hW' => by
        rw [w102701 i hW']
        constructor
        · intro w632005
          exact w168339 hp w503237 hVU hVo (w619246 i) hW' w632005
        · intro hO
          have h1 := (w619246 i).1.isOpen_inter_preimage hVo hO
          convert h1 using 1
          ext c
          constructor
          · intro hc; exact ⟨hW' hc, c, hc, rfl⟩
          · rintro ⟨hc, c', hc', hcc⟩
            have := congrArg p hcc
            rw [(w619246 i).2 c' (hW' hc'), (w619246 i).2 c hc] at this
            rw [← this]; exact hc'
            )
      (fun i => by
        rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
        have e1 := (w619246 i).2 c hc
        have e2 := (w619246 i).2 c' hc'
        rw [e1, e2] at h
        rw [h])
      (fun i c hc => ⟨σ i c, ⟨c, hc, rfl⟩, (w619246 i).2 c hc⟩)
      (fun i j hij => by
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
        exact hij (w789555 j i c' hc' c hc h).symm)
      (fun x hx => by
        obtain ⟨s, hs, hsx⟩ := w114966 x hx
        set i : ↥(p ⁻¹' {b}) := ⟨s b, hs.2 b w632953⟩
        have := w380205 w503237 hVU hVo w570581.isPreconnected hs (w619246 i) w632953 (w359668 i).symm (p x) hx
        exact mem_iUnion.2 ⟨i, p x, hx, by rw [← this, hsx]⟩)
    exact IsEvenlyCovered.of_trivialization (t := t) w632953


theorem w857014 : w696546 := by
  intro E B _ _ _ _ _
  exact w944550

end w581521.w632733
