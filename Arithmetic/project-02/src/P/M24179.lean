import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588
open scoped NNReal Classical Matrix

namespace v858877

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem w262406 (V : ValuationSubring F) (φ : w467740 F ρ →ₗ[F] F) {S : Set (w467740 F ρ)} {M : V.ValueGroup}
    (h : ∀ s ∈ S, V.valuation (φ s) ≤ M) {w : w467740 F ρ} (hw : w ∈ Submodule.span V S) : V.valuation (φ w) ≤ M := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx

theorem w121246 (V : ValuationSubring F) (κ : Fin ρ → Ω) {S : Set (w467740 F ρ)} {T : Submodule V (F × F)}
    (h : ∀ s ∈ S, w687699 κ s ∈ T) {w : w467740 F ρ} (hw : w ∈ Submodule.span V S) : w687699 κ w ∈ T := by
  rw [← w584171]
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact T.add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul]
    exact T.smul_mem c hx

def w739475 (c : F) (j : Fin ρ) : w467740 F ρ →ₗ[F] F where
  toFun g := g.1 j - g.2 * c
  map_add' g g' := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' a g := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem w470998 {d : Finset (w702225 Ω F ρ)} {s : w467740 F ρ} (h : s ∈ (w648733 d : Set (w467740 F ρ))) : ∃ i ∈ d, i.g = s := by
  simpa [w648733] using h

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem w673024 {d d' : Finset (w702225 Ω F ρ)} (hs : d ⊆ d') : (w648733 d : Set (w467740 F ρ)) ⊆ w648733 d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem w534902 {d d' : Finset (w702225 Ω F ρ)} (hs : d ⊆ d') : (w410163 d : Set (Fin ρ → Ω)) ⊆ w410163 d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

variable {b : Valuation Ω ℝ≥0} {d d' : Finset (w702225 Ω F ρ)} (hs : d ⊆ d') (hd : ∀ i ∈ d', i ∈ d ∨ v441415 b d i)
include hs hd

theorem w506160 {V : ValuationSubring F} (hH : w165908 b V) : w592866 d' V = w592866 d V := by
  unfold w592866
  exact le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.s) h) fun h => (h.1 V hH).2)
    (Finset.sup_mono hs)

theorem w782370 {V : ValuationSubring F} (hH : w165908 b V) : v458770 d' V = v458770 d V := by
  unfold v458770
  refine le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.g.2) h) fun h => ?_) (Finset.sup_mono hs)
  have := w262406 V (LinearMap.snd F (Fin ρ → F) F) (M := d.sup fun i => V.valuation i.g.2)
    (S := w648733 d) (fun s hs' => by
      obtain ⟨i', hi', rfl⟩ := w470998 hs'
      exact Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.g.2) hi') (h.1 V hH).1
  simpa using this

theorem w654462 {V : ValuationSubring F} (hH : w165908 b V) :
    Submodule.span V (w648733 d' : Set (w467740 F ρ)) = Submodule.span V (w648733 d : Set (w467740 F ρ)) := by
  refine le_antisymm (Submodule.span_le.2 fun s hs' => ?_) (Submodule.span_mono (w673024 hs))
  obtain ⟨i, hi, rfl⟩ := w470998 hs'
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact (h.1 V hH).1

theorem w375217 : Submodule.span b.integer (w410163 d' : Set (Fin ρ → Ω)) = Submodule.span b.integer (w410163 d) := by
  refine le_antisymm (Submodule.span_le.2 fun e he => ?_) (Submodule.span_mono (w534902 hs))
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ d', i.e = e := by simpa [w410163] using he
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact h.2.1

omit hs hd [Field F] [Algebra Ω F] in
theorem w916348 {U : Submodule b.integer (Fin ρ → Ω)} {v : Fin ρ → Ω} (h : ∀ i ∈ d, i.c • v ∈ U) {c : Ω}
    (hc : b c ≤ d.sup fun i => b i.c) : c • v ∈ U := by
  rcases d.eq_empty_or_nonempty with rfl | w713276
  · have : c = 0 := by simpa using hc
    simp [this]
  obtain ⟨i, hi, e⟩ := d.exists_mem_eq_sup w713276 fun i => b i.c
  rw [e] at hc
  by_cases h0 : i.c = 0
  · have : c = 0 := by simpa [h0] using hc
    simp [this]
  have hmem : c / i.c ∈ b.integer := by
    rw [Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ hc (by simp)
  have key := U.smul_mem (⟨c / i.c, hmem⟩ : b.integer) (h i hi)
  have e2 : (⟨c / i.c, hmem⟩ : b.integer) • (i.c • v) = c • v := by
    change (c / i.c) • (i.c • v) = c • v
    rw [smul_smul, div_mul_cancel₀ _ h0]
  rwa [e2] at key

theorem v276773 : v142819 b d' = v142819 b d := by
  ext v
  simp only [v142819, Set.mem_ofPred_eq, w375217 hs hd]
  refine ⟨fun h i hi => h i (hs hi), fun h i hi => ?_⟩
  rcases hd i hi with hi' | hD
  · exact h i hi'
  · exact w916348 h hD.2.2

variable (E : Ext Ω F ρ r) (n : ℕ)

theorem w046509 (h : w668408 E n d) : w668408 E n d' := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨i, hs hi, hc⟩
  · exact top_unique (h.base.2 ▸ Submodule.span_mono (w534902 hs))
  · have hH : w165908 b V := fun a _ => hV a
    obtain ⟨h1, h2, h3⟩ := h.sec V hV
    rw [w506160 hs hd hH, w782370 hs hd hH]
    refine ⟨h1, h2, fun i hi j => ?_⟩
    rcases hd i hi with hi' | hD
    · exact h3 i hi' j
    · have := w262406 V (w739475 (E.v674267 V j) j) (S := w648733 d) (fun s hs' => by
        obtain ⟨i', hi', rfl⟩ := w470998 hs'
        exact h3 i' hi' j) (hD.1 V hH).1
      exact this

theorem w636606 (t : Ω) {V : ValuationSubring F} (hH : w165908 b V) (h : w514595 t E b d V) : w514595 t E b d' V := by
  obtain ⟨u, x, σ, hu, hx, hσ, w573381, hxV, ⟨p, hp, ⟨c, p₀, hp₀, hpc⟩, w, hw⟩, he⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [w506160 hs hd hH]; exact w573381, hxV,
    ⟨p, by rw [v276773 hs hd]; exact hp, ⟨c, p₀, w534902 hs hp₀, hpc⟩, w, ?_⟩, he⟩
  rw [w654462 hs hd hH, v276773 hs hd]
  exact hw

theorem w135184 {V : ValuationSubring F} (hH : w165908 b V) (h : w411677 E d V) : w411677 E d' V := by
  intro i hi
  have hsub : Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • v231836 E.a E.X.D i''.φ} ≤
      Submodule.span V {ω | ∃ i' ∈ d', ∃ i'' ∈ d', ω = i'.s • v231836 E.a E.X.D i''.φ} :=
    Submodule.span_mono fun ω hω => by
      obtain ⟨i', hi', i'', hi'', e⟩ := hω
      exact ⟨i', hs hi', i'', hs hi'', e⟩
  rcases hd i hi with hi' | hD
  · exact hsub (h i hi')
  · refine hsub (w121246 V E.κ (S := w648733 d) (fun s hs' => ?_) (hD.1 V hH).1)
    obtain ⟨i', hi', rfl⟩ := w470998 hs'
    exact h i' hi'

theorem w724932 (t : Ω) (h : w042895 L t E n b d) : w042895 L t E n b d' where
  adm := w046509 hs hd E n h.adm
  w253013 V hV := w636606 hs hd E t hV (h.w253013 V hV)
  log V hV := w135184 hs hd E hV (h.log V hV)
  w422886 := by rw [v276773 hs hd]; exact h.w422886

theorem w604399 {z y : ℝ} (h : w711897 E b d z y) : w711897 E b d' z y := by
  unfold w711897 at h ⊢
  rw [v276773 hs hd]
  exact h

omit hs hd in
theorem w981349 [w030724 Ω F] (hC : w325526) (y : w877358 Ω F) {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.v494659 0 f ∧ b (y.val f) ≤ 1) : w165908 b V := by
  intro a ha
  rw [hV, y.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
  exact ⟨y.w133803 hC.w041664 a, ha⟩

theorem w846891 [w030724 Ω F] (hC : w325526) (t : Ω) {μ : w877358 Ω F → ℝ} (h : v148612 t E b d μ) :
    v148612 t E b d' μ := fun y V hV => by
  have hH := w981349 hC y hV
  rw [w506160 hs hd hH, w782370 hs hd hH]
  exact h y V hV

theorem v422658 [w030724 Ω F] (hC : w325526) (t : Ω) {μ : w877358 Ω F → ℝ} {𝒱 : Finset (ValuationSubring F)}
    {z : ℝ} (h : v028199 t E n b d μ 𝒱 z) : v028199 t E n b d' μ 𝒱 z where
  w765667 := h.w765667
  depth := w846891 hs hd E hC t h.depth
  top q hq h0 hV := h.top q hq h0 fun V hV' => (hV V hV').trans (w782370 hs hd (h.w765667 V hV'))
  twist q hq h0 hV := h.twist q hq h0 fun V hV' => (hV V hV').trans (w506160 hs hd (h.w765667 V hV'))
  can := h.can

end v858877

theorem w871752 : w177684 := by
  intro k L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE b n d d' y hG hs hd
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨v858877.w724932 hs hd E n t hF, z, μ, 𝒱, v858877.w604399 hs hd E hP,
    v858877.v422658 hs hd E n k.w482450 t hC⟩

end w439130.w893729.v024315
