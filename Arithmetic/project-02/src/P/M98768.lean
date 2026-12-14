import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w332545

theorem w399178 {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (t : L)
    (h : ∀ a : L, ∃ s : L, KaehlerDifferential.D k L a = s • KaehlerDifferential.D k L t)
    (δ δ' : Derivation k L M) (e : δ t = δ' t) : δ = δ' := by
  ext a
  obtain ⟨s, hs⟩ := h a
  rw [← Derivation.liftKaehlerDifferential_comp_D δ a,
    ← Derivation.liftKaehlerDifferential_comp_D δ' a, hs, map_smul, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D, e]

theorem w126491 {k L : Type} [Field k] [Field L] [Algebra k L] (hL : w199692 k L)
    (d : Derivation k L L) (t : L) (ht : d t = 1) : Transcendental k t := by
  intro halg
  obtain ⟨c, hc⟩ := hL.2 t halg
  have h0 := d.map_algebraMap c
  rw [hc, ht] at h0
  exact one_ne_zero h0

theorem w399170 {k L M : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (hS : w281528) (hL : w199692 k L)
    (d : Derivation k L L) (t : L) (ht : d t = 1) (δ δ' : Derivation k L M)
    (e : δ t = δ' t) : δ = δ' := by
  have w592256 := w126491 hL d t ht
  obtain ⟨hfin, -, hbij⟩ := hS k L hL.1
  have := hfin t w592256
  have hsep : w903725 k t := ⟨w592256, inferInstance⟩
  refine w399178 t (fun a => ?_) δ δ' e
  obtain ⟨s, hs⟩ := (hbij t hsep).2 (KaehlerDifferential.D k L a)
  exact ⟨s, hs.symm⟩

end w332545

theorem w332545 : w216668 := by
  intro hL hS F E K₀ K₁ _ _ _ _ _ _ _ _ _ i t d₀ d₁ hF₀ hF₁ hi hadj ht₀ ht₁
  let _ : Algebra E w687479 := (IsAlgClosed.lift (R := ℚ) (S := E) (M := w687479)).toRingHom.toAlgebra
  let _ : Algebra F w687479 := ((algebraMap E w687479).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower ℚ E w687479 := IsScalarTower.of_algebraMap_eq fun q => by
    rw [← RingHom.comp_apply, Subsingleton.elim ((algebraMap E w687479).comp (algebraMap ℚ E))]
  have : Algebra.IsAlgebraic E w687479 := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  obtain ⟨K, _, _, _, _, _, _, hK⟩ := hS.w974589 E K₁ w687479
  obtain ⟨-, w379302, w208364⟩ := hS.w012388 E K₁ w687479 K hF₁ inferInstance hK
  have : w030724 w687479 K := ⟨inferInstance, inferInstance, w379302.1⟩
  have hx : Transcendental w687479 (algebraMap K₁ K (i t)) :=
    (w208364 (i t) (w332545.w126491 hF₁ d₁ (i t) ht₁)).1
  obtain ⟨D, hD⟩ := hL.w348956 w687479 K (algebraMap K₁ K (i t))
    (fun c hc => hx (hc ▸ isAlgebraic_algebraMap c))
  let _ : Algebra K₀ K := ((algebraMap K₁ K).comp i).toAlgebra
  let _ : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  have h1 : IsScalarTower F K₀ K := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap E K (algebraMap F E a) = algebraMap K₁ K (i (algebraMap F K₀ a))
    rw [hi]
    exact IsScalarTower.algebraMap_apply E K₁ K _
  have h2 : IsScalarTower F w687479 K := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap E K (algebraMap F E a) =
      algebraMap w687479 K (algebraMap E w687479 (algebraMap F E a))
    exact IsScalarTower.algebraMap_apply E w687479 K _
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, h1, h2, inferInstance, inferInstance,
    inferInstance, ⟨algebraMap K₁ K (i t), D, hD⟩, fun a => rfl, fun a => rfl, ?_, rfl, ?_,
    ?_⟩
  · rw [eq_top_iff, ← hK, adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ adjoin E (Set.range i) := hadj ▸ mem_top
    have hle : adjoin E (Set.range i) ≤
        ((adjoin w687479 (Set.range (algebraMap K₀ K))).restrictScalars E).comap
          (IsScalarTower.toAlgHom E K₁ K) := by
      rw [adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact subset_adjoin w687479 (Set.range (algebraMap K₀ K)) ⟨a, rfl⟩
    exact hle hy
  · intro a
    have h := w332545.w399170 hS.w346957 hF₀ d₀ t ht₀
      ((D.restrictScalars F).compAlgebraMap K₀)
      ((Algebra.linearMap K₀ K).compDer d₀) (by
        show D (algebraMap K₁ K (i t)) = algebraMap K₀ K (d₀ t)
        rw [hD, ht₀, map_one])
    exact DFunLike.congr_fun h a
  · intro a
    have h := w332545.w399170 hS.w346957 hF₁ d₁ (i t) ht₁
      ((D.restrictScalars E).compAlgebraMap K₁)
      ((Algebra.linearMap K₁ K).compDer d₁) (by
        show D (algebraMap K₁ K (i t)) = algebraMap K₁ K (d₁ (i t))
        rw [hD, ht₁, map_one])
    exact DFunLike.congr_fun h a

end w439130.w893729.Scheme
