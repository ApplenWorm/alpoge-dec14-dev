module
public import P.M92984

@[expose] public section

noncomputable section
namespace w387988.w897473
open Polynomial IntermediateField w439130.V

open w503824 in
theorem w553435 : w090293 := by
  intro w424931 k _ _ G G' ⟨E, _, _, t, y, s, w, hG, hG'⟩
  classical
  obtain ⟨P₁, Q₁, hQ₁, ht⟩ := w997823 (show t ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₂, Q₂, hQ₂, hy⟩ := w997823 (show y ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₃, Q₃, w769016, hs⟩ := w997823 (show s ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  obtain ⟨P₄, Q₄, w668474, hw⟩ := w997823 (show w ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  have hl : aeval t G.leadingCoeff ≠ 0 := w765690 hG.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG.natDegree_pos))
  have hl' : aeval s G'.leadingCoeff ≠ 0 := w765690 hG'.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG'.natDegree_pos))
  have hd := v341076 hG'
  obtain ⟨Γ₂, B₂, hB₂, -, w454255⟩ := w424931 k E G' s w 0 hG'
    {t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹}
  obtain ⟨Γ₁, B₁, hB₁, -, w680508⟩ := w424931 k E G t y 0 hG
    {t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹}
  refine ⟨Γ₁ ∪ Γ₂ ∪ (w965108 G ∪ w965108 G' ∪ w965108 (derivative G') ∪ w965108 (C G.leadingCoeff) ∪
    w965108 (C G'.leadingCoeff) ∪ w965108 P₁ ∪ w965108 Q₁ ∪ w965108 P₂ ∪ w965108 Q₂ ∪ w965108 P₃ ∪ w965108 Q₃ ∪
    w965108 P₄ ∪ w965108 Q₄), ?_⟩
  intro F _ w975828 w799057 K _ _ t₁ y₁ w245098
  have hc : ∀ P : k[X][X], (∀ c ∈ w965108 P, c ∈ Γ₁ ∪ Γ₂ ∪ (w965108 G ∪ w965108 G' ∪ w965108 (derivative G') ∪
      w965108 (C G.leadingCoeff) ∪ w965108 (C G'.leadingCoeff) ∪ w965108 P₁ ∪ w965108 Q₁ ∪ w965108 P₂ ∪ w965108 Q₂ ∪
      w965108 P₃ ∪ w965108 Q₃ ∪ w965108 P₄ ∪ w965108 Q₄)) → ∀ i j, (P.coeff i).coeff j ∈ w975828.A :=
    fun P hP => w993478 P fun c hc => w799057.1 c (hP c hc)
  have cG := hc G (by intro c hc; simp [hc])
  have w667526 := hc G' (by intro c hc; simp [hc])
  have w930378 := hc (derivative G') (by intro c hc; simp [hc])
  have cl : ∀ j, G.leadingCoeff.coeff j ∈ w975828.A := fun j => by
    simpa using hc (C G.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have w995636 : ∀ j, G'.leadingCoeff.coeff j ∈ w975828.A := fun j => by
    simpa using hc (C G'.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have c₁ := hc P₁ (by intro c hc; simp [hc])
  have d₁ := hc Q₁ (by intro c hc; simp [hc])
  have c₂ := hc P₂ (by intro c hc; simp [hc])
  have d₂ := hc Q₂ (by intro c hc; simp [hc])
  have c₃ := hc P₃ (by intro c hc; simp [hc])
  have d₃ := hc Q₃ (by intro c hc; simp [hc])
  have c₄ := hc P₄ (by intro c hc; simp [hc])
  have w451989 := hc Q₄ (by intro c hc; simp [hc])
  obtain ⟨z, w242274, w490566, hzt, hzy, -⟩ := w680508 K (push K w975828) ⟨fun g hg => w799057.1 g (by simp [hg]), w799057.2⟩ t₁ y₁
    (by rw [w721194, w973709]; exact w245098.root)
    (by rw [w901830, eval_map, ← aeval_def]; exact w765690 w245098.transcendental (w913325 w975828 hB₁))
  have w470140 : ∀ x ∈ ({t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹} : Finset E), x ∈ z.A :=
    w242274.1
  set s₁ := z.val s with hs₁
  set w₁ := z.val w with hw₁
  have ev : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ w975828.A) → ∀ a b : E, a ∈ z.A → b ∈ z.A →
      _ := fun P hP a b ha hb => w461018 w490566 P hP ha hb
  have ht₁ : t₁ = (spec w975828 P₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec w975828 Q₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₁ d₁ s w (w470140 s (by simp)) (w470140 w (by simp))
    rw [← hzt, v834441 z (w470140 t (by simp)) hQ.1 (w470140 _ (by simp)) hQ₁ ht,
      (ev P₁ c₁ s w (w470140 s (by simp)) (w470140 w (by simp))).2, hQ.2]
  have hy₁ : y₁ = (spec w975828 P₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec w975828 Q₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₂ d₂ s w (w470140 s (by simp)) (w470140 w (by simp))
    rw [← hzy, v834441 z (w470140 y (by simp)) hQ.1 (w470140 _ (by simp)) hQ₂ hy,
      (ev P₂ c₂ s w (w470140 s (by simp)) (w470140 w (by simp))).2, hQ.2]
  have w582542 : s₁ = (spec w975828 P₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec w975828 Q₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₃ d₃ t y (w470140 t (by simp)) (w470140 y (by simp))
    rw [hs₁, v834441 z (w470140 s (by simp)) hQ.1 (w470140 _ (by simp)) w769016 hs,
      (ev P₃ c₃ t y (w470140 t (by simp)) (w470140 y (by simp))).2, hQ.2, hzt, hzy]
  have w323657 : w₁ = (spec w975828 P₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec w975828 Q₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₄ w451989 t y (w470140 t (by simp)) (w470140 y (by simp))
    rw [hw₁, v834441 z (w470140 w (by simp)) hQ.1 (w470140 _ (by simp)) w668474 hw,
      (ev P₄ c₄ t y (w470140 t (by simp)) (w470140 y (by simp))).2, hQ.2, hzt, hzy]
  have w432456 : (spec w975828 G').eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ = 0 := by
    rw [← (ev G' w667526 s w (w470140 s (by simp)) (w470140 w (by simp))).2, hG'.root, v767216]
  have hlc : aeval s₁ (w972464 w975828 G'.leadingCoeff) ≠ 0 := by
    have h := w812383 w490566 _ w995636 (w470140 s (by simp))
    rw [← h.2]
    exact v422543 z h.1 (w470140 _ (by simp)) hl'
  have w083233 : (spec w975828 G').natDegree = G'.natDegree :=
    w125802 w975828 fun h => hlc (by rw [h, map_zero])
  have w339904 : (spec w975828 G').map (aeval s₁ : F[X] →ₐ[F] K).toRingHom ≠ 0 := w154081 w975828 _ hlc
  have w390249 : (spec w975828 G').map (w939622 s₁) ≠ 0 :=
    w154081 w975828 _ fun h => hlc (by rw [← w516786, h]; rfl)
  have w592256 : Transcendental F s₁ :=
    w499799 (spec w975828 G') (spec w975828 P₁) (spec w975828 Q₁) w339904 w432456 (ht₁ ▸ w245098.transcendental)
  have hmem : ∀ x ∈ ({s₁, w₁} : Set K), x ∈ F⟮s₁, w₁⟯ := fun x hx => subset_adjoin F _ hx
  have hadj : F⟮s₁, w₁⟯ = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← w245098.adjoin_eq, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    have h1 := hmem s₁ (by simp)
    have h2 := hmem w₁ (by simp)
    exact ⟨ht₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _),
      hy₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _)⟩
  have hint := w802934 w390249 w432456
  refine ⟨s₁, w₁, w592256, hadj, w432456, w083233 ▸ hG'.natDegree_pos, ?_⟩
  rw [v596929 hadj hint]
  refine le_antisymm ?_ (w372673 w390249 w432456)
  let ι := algebraMap K (AlgebraicClosure K)
  have w621429 : ∀ c : F, ι (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c :=
    fun c => (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) c).symm
  have w867660 : Transcendental F (ι s₁) := fun ⟨p, hp, h0⟩ =>
    w592256 ⟨p, hp, ι.injective (by rw [v259204 ι w621429, h0, map_zero])⟩
  have w529544 : (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom (w972464 w975828 G'.leadingCoeff) ≠ 0 := by
    change aeval (ι s₁) _ ≠ 0
    rw [← v259204 ι w621429]
    exact (_root_.map_ne_zero ι).mpr hlc
  have w192123 := natDegree_map_of_leadingCoeff_ne_zero (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom
    (show _ ≠ 0 by rw [leadingCoeff, w083233, w976776]; exact w529544)
  rw [← w192123]
  refine (w992583 (w154081 w975828 _ w529544)
    (Polynomial.map_ne_zero (f := ι.comp (algebraMap F⟮s₁⟯ K)) (minpoly.ne_zero hint)) fun w' hw' => ?_).trans (natDegree_map_le)
  have hw'' : (spec w975828 G').eval₂ (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom w' = 0 := by
    rwa [IsRoot, eval_map] at hw'
  obtain ⟨z', w466260, w376300, w893446, w094930, -⟩ := w454255 (AlgebraicClosure K) (push _ w975828)
    ⟨fun g hg => w799057.1 g (by simp [hg]), w799057.2⟩ (ι s₁) w' (by rw [w721194, w973709]; exact hw'')
    (by rw [w901830, eval_map, ← aeval_def]; exact w765690 w867660 (w913325 w975828 hB₂))
  have w274299 : ∀ x ∈ ({t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹} : Finset E), x ∈ z'.A := w466260.1
  have w521630 : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ w975828.A) → ∀ a b : E, a ∈ z'.A → b ∈ z'.A →
      _ := fun P hP a b ha hb => w461018 w376300 P hP ha hb
  set t' := z'.val t
  set y'' := z'.val y
  have w793207 : (spec w975828 G).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' = 0 := by
    rw [← (w521630 G cG t y (w274299 t (by simp)) (w274299 y (by simp))).2, hG.root, v767216]
  have hlt : aeval t' (w972464 w975828 G.leadingCoeff) ≠ 0 := by
    have h := w812383 w376300 _ cl (w274299 t (by simp))
    rw [← h.2]
    exact v422543 z' h.1 (w274299 _ (by simp)) hl
  have w401429 : ι s₁ = (spec w975828 P₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec w975828 Q₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := w521630 Q₃ d₃ t y (w274299 t (by simp)) (w274299 y (by simp))
    rw [← w893446, v834441 z' (w274299 s (by simp)) hQ.1 (w274299 _ (by simp)) w769016 hs,
      (w521630 P₃ c₃ t y (w274299 t (by simp)) (w274299 y (by simp))).2, hQ.2]
  have hwv : w' = (spec w975828 P₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec w975828 Q₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := w521630 Q₄ w451989 t y (w274299 t (by simp)) (w274299 y (by simp))
    rw [← w094930, v834441 z' (w274299 w (by simp)) hQ.1 (w274299 _ (by simp)) w668474 hw,
      (w521630 P₄ c₄ t y (w274299 t (by simp)) (w274299 y (by simp))).2, hQ.2]
  have ht' : Transcendental F t' :=
    w499799 (spec w975828 G) (spec w975828 P₃) (spec w975828 Q₃) (w154081 w975828 _ hlt) w793207 (w401429 ▸ w867660)
  let φ₀ : F⟮t₁⟯ →+* AlgebraicClosure K :=
    (algebraMap F⟮t'⟯ (AlgebraicClosure K)).comp (w223841 w245098.transcendental ht' : F⟮t₁⟯ →+* F⟮t'⟯)
  have hφ₀ : φ₀.comp (w939622 t₁) = (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom :=
    RingHom.ext fun p => by
      simp only [RingHom.comp_apply, φ₀, RingHom.coe_coe, w893472]
      exact w516786 t' p
  have hz₀ : (minpoly F⟮t₁⟯ y₁).eval₂ φ₀ y'' = 0 := w160184 w245098 φ₀ y'' (by rw [eval₂_map, hφ₀]; exact w793207)
  set σ := v973109 w245098 φ₀ y'' hz₀
  have w001928 : ∀ c : F, σ (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c := fun c => by
    rw [IsScalarTower.algebraMap_apply F F⟮t₁⟯ K, w438074]
    simp [φ₀]
  have w795788 : σ t₁ = t' := by
    have h1 : t₁ = algebraMap F⟮t₁⟯ K (w939622 t₁ X) := by simp [w939622]
    rw [h1, w438074, ← RingHom.comp_apply, hφ₀]
    simp
  have w180603 : σ y₁ = y'' := w075640 w245098 φ₀ y'' hz₀
  have w619246 : σ s₁ = ι s₁ := by
    rw [w401429, w582542, map_div₀, map_eval₂ σ w001928, map_eval₂ σ w001928, w795788, w180603]
  have w688636 : σ w₁ = w' := by
    rw [hwv, w323657, map_div₀, map_eval₂ σ w001928, map_eval₂ σ w001928, w795788, w180603]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.derivative_map, eval_map, ← w013080 w975828 G' w667526, ← w893446, ← w094930,
      ← (w521630 (derivative G') w930378 s w (w274299 s (by simp)) (w274299 w (by simp))).2]
    have h := w521630 (derivative G') w930378 s w (w274299 s (by simp)) (w274299 w (by simp))
    exact v422543 z' h.1 (w274299 _ (by simp)) hd
  · have hcomp : ι.comp (algebraMap F⟮s₁⟯ K) = σ.comp (algebraMap F⟮s₁⟯ K) :=
      RingHom.ext fun c => (w910425 σ ι w001928 w621429 w619246 c.2).symm
    rw [IsRoot, eval_map, hcomp, ← w688636, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

end w387988.w897473
