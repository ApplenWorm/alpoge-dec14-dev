import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w021488

theorem map_smul' {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F w687479]
    [Algebra K₀ K] [Algebra w687479 K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F w687479 K]
    (c : F) (x : K₀) : algebraMap K₀ K (c • x) = algebraMap F w687479 c • algebraMap K₀ K x := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply F K₀ K,
    ← IsScalarTower.algebraMap_apply F w687479 K]

theorem w548834 {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
    [Algebra F w687479] [Algebra K₀ K] [Algebra w687479 K] [Algebra F K] [IsScalarTower F K₀ K]
    [IsScalarTower F w687479 K]
    (hind : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e →
      LinearIndependent w687479 (algebraMap K₀ K ∘ e))
    (S : Submodule F K₀) :
    finrank w687479 (Submodule.span w687479 (algebraMap K₀ K '' (S : Set K₀))) = finrank F S := by
  by_cases hfin : FiniteDimensional F S
  · let b := Module.finBasis F S
    have hli : LinearIndependent F (S.subtype ∘ b) :=
      b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have heq : Submodule.span w687479 (algebraMap K₀ K '' (S : Set K₀)) =
        Submodule.span w687479 (Set.range (algebraMap K₀ K ∘ S.subtype ∘ b)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hsum := b.sum_repr ⟨x, hx⟩
        have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : K₀) := by
          conv_lhs => rw [show x = ((⟨x, hx⟩ : S) : K₀) from rfl, ← hsum]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
        rw [hx', map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · apply Submodule.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨(b i : K₀), (b i).2, rfl⟩
    rw [heq, finrank_span_eq_card hQ, Fintype.card_fin]
  · rw [Module.finrank_of_not_finite hfin]
    by_contra w713276
    set T := Submodule.span w687479 (algebraMap K₀ K '' (S : Set K₀))
    have : FiniteDimensional w687479 T := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero w713276)
    let B := Basis.ofVectorSpace F S
    have : Infinite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hI
      rw [not_infinite_iff_finite] at hI
      exact hfin (Module.Finite.of_basis B)
    let m := finrank w687479 T
    let emb : Fin (m + 1) → Basis.ofVectorSpaceIndex F S :=
      fun i => Infinite.natEmbedding _ i
    have w246726 : Function.Injective emb := fun i j h =>
      Fin.ext ((Infinite.natEmbedding _).injective h)
    have hli : LinearIndependent F (S.subtype ∘ B ∘ emb) :=
      (B.linearIndependent.comp emb w246726).map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have hmem : ∀ i, (algebraMap K₀ K ∘ S.subtype ∘ B ∘ emb) i ∈ T := fun i =>
      Submodule.subset_span ⟨_, (B (emb i)).2, rfl⟩
    let g : Fin (m + 1) → T := fun i => ⟨_, hmem i⟩
    have hg : LinearIndependent w687479 g := by
      apply LinearIndependent.of_comp T.subtype
      exact hQ
    have := hg.fintype_card_le_finrank
    simp [m] at this

end w021488

theorem w021488 : w563477 := by
  intro w537204 w897379 w196243 w647993 w790223 w719260 F _ _ C n z G hG
  obtain ⟨hff, w694793, -, -⟩ := w537204.w395860 F C
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := w537204.w346957 F C.field hff.1
  obtain ⟨d, hdt, -, -, w238721, -⟩ := w897379 F C t ht.1
  obtain ⟨K, iK, w970763, w115040, w899661, w909050, w802106, w842346, w439988, t0, t1, t2, w823203, w459568, X, w974735, hi, hadj, hx,
    hD0, hD1⟩ := w719260 F F C.field C.field (RingHom.id _) t d d hff hff (fun a => rfl)
      (by rw [RingHom.coe_id, Set.range_id, IntermediateField.adjoin_univ]) hdt hdt
  clear hD1 hi w974735 t2 w823203
  clear w439988 w802106 w115040
  have hxr : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, hx.symm⟩
  obtain ⟨P, hH, w152520, w775088, -⟩ := w790223 F C.field hff K X d hadj hxr hD0 n z G hG
  obtain ⟨-, -, hind⟩ := w196243 F C.field hff K X d hadj hxr hD0
  obtain ⟨hR, hgen, -⟩ := w647993 F C.field hff K X d hadj hxr hD0 1
  refine ⟨K, iK, w970763, w899661, w459568, algebraMap C.field K, P, ⟨fun a => ?_, hadj⟩, ?_, hH, w152520, w775088⟩
  · rw [← IsScalarTower.algebraMap_apply F C.field K, IsScalarTower.algebraMap_apply F w687479 K]
  · let L : C.field →ₗ[F] Ω[C.field⁄F] :=
      (LinearMap.toSpanSingleton C.field _ (KaehlerDifferential.D F C.field t)).restrictScalars F
    have hL : Function.Bijective L := hbij t ht
    have hS : {φ | Scheme.w799124 d 1 φ} = ((C.w382262.comap L : Submodule F C.field) : Set C.field) := by
      ext φ
      simp [L, w238721]
    rw [← hgen]
    simp only [Nat.cast_one] at hR
    rw [hR, hS, w021488.w548834 hind,
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective L hL.1 _),
      Submodule.map_comap_eq_of_surjective hL.2]
    rfl

end w439130.w893729.w303889
