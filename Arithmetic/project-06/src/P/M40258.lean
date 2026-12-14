module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open IsLocalRing KaehlerDifferential TensorProduct

private theorem v055164 (O : Type) [CommRing O] [IsLocalRing O] :
    RingHom.ker (algebraMap O (ResidueField O)) = maximalIdeal O :=
  ker_residue

section w487651

variable {k O : Type} [Field k] [CommRing O] [IsLocalRing O] [Algebra k O]
  [Algebra.FormallySmooth k O] [Algebra.FormallyEtale k (ResidueField O)]

private theorem w283319 :
    Function.Bijective (kerCotangentToTensor k O (ResidueField O)) := by
  have hs : Function.Surjective (algebraMap O (ResidueField O)) := residue_surjective
  refine ⟨?_, fun w => ?_⟩
  · obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) hs).mp inferInstance
    exact Function.LeftInverse.injective (g := l) fun x => LinearMap.congr_fun hl x
  · exact ((exact_kerCotangentToTensor_mapBaseChange k O _ hs) w).mp (Subsingleton.elim _ _)

private theorem w890838 {c : ℕ} (y : Fin c → O)
    (hy : Ideal.span (Set.range y) = maximalIdeal O) :
    Submodule.span (ResidueField O)
      (Set.range fun i => (1 : ResidueField O) ⊗ₜ[O] KaehlerDifferential.D k O (y i)) = ⊤ := by
  have hT := w283319 (k := k) (O := O)
  have w441061 := v055164 O
  rw [eq_top_iff]
  rintro w -
  obtain ⟨t, rfl⟩ := hT.2 w
  obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.toCotangent_surjective _ t
  have ha' : a ∈ Ideal.span (Set.range y) := hy ▸ w441061 ▸ ha
  obtain ⟨r, hr⟩ := (Ideal.mem_span_range_iff_exists_fun).mp ha'
  have hyk : ∀ i, y i ∈ RingHom.ker (algebraMap O (ResidueField O)) := fun i =>
    w441061 ▸ hy ▸ Ideal.subset_span ⟨i, rfl⟩
  have : (⟨a, ha⟩ : RingHom.ker (algebraMap O (ResidueField O))) = ∑ i, r i • ⟨y i, hyk i⟩ := by
    ext
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, smul_eq_mul]
    exact hr.symm
  rw [this, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, map_smul]
  exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable [IsNoetherianRing O] [Module.Free O Ω[O⁄k]] [Module.Finite O Ω[O⁄k]]

private theorem w584800 :
    (maximalIdeal O).spanFinrank ≤ Module.finrank O Ω[O⁄k] := by
  have hT := w283319 (k := k) (O := O)
  let b := Module.finBasis (ResidueField O) (ResidueField O ⊗[O] Ω[O⁄k])
  choose z hz using fun j => hT.2 (b j)
  choose w hw using fun j => Ideal.toCotangent_surjective _ (z j)
  have w441061 := v055164 O
  have w477261 : Ideal.span (Set.range fun j => (w j : O)) = maximalIdeal O := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact w441061 ▸ (w j).2
    · refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal O)
        (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) ?_
      intro a ha
      have ha' : a ∈ RingHom.ker (algebraMap O (ResidueField O)) := w441061 ▸ ha
      set x := kerCotangentToTensor k O (ResidueField O)
        ((RingHom.ker (algebraMap O (ResidueField O))).toCotangent ⟨a, ha'⟩)
      choose μ hμ using fun j => residue_surjective (R := O) (b.repr x j)
      have hx : x = ∑ j, μ j • b j := by
        conv_lhs => rw [← b.sum_repr x]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hμ j, ← algebraMap_smul (ResidueField O) (μ j) (b j)]
        rfl
      have heq : (RingHom.ker (algebraMap O (ResidueField O))).toCotangent ⟨a, ha'⟩ =
          (RingHom.ker (algebraMap O (ResidueField O))).toCotangent (∑ j, μ j • w j) := by
        apply hT.1
        change x = _
        rw [hx, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, hw j, hz j]
      rw [Ideal.toCotangent_eq] at heq
      have heq2 : a - (↑(∑ j, μ j • w j) : O) ∈ maximalIdeal O ^ 2 := by
        rw [← w441061]
        exact heq
      have hsum : (↑(∑ j, μ j • w j) : O) ∈ Ideal.span (Set.range fun j => (w j : O)) := by
        rw [Submodule.coe_sum]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (Ideal.subset_span ⟨j, rfl⟩)
      have : a = (↑(∑ j, μ j • w j) : O) + (a - ↑(∑ j, μ j • w j)) := by ring
      rw [this]
      refine Submodule.add_mem_sup hsum ?_
      simpa [sq, Ideal.smul_eq_mul] using heq2
  calc (maximalIdeal O).spanFinrank
      = (Ideal.span (Set.range fun j => (w j : O))).spanFinrank := by rw [w477261]
    _ ≤ (Set.range fun j => (w j : O)).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)
    _ ≤ (Set.univ : Set (Fin (Module.finrank (ResidueField O)
          (ResidueField O ⊗[O] Ω[O⁄k])))).ncard := by
        rw [← Set.image_univ]
        exact Set.ncard_image_le Set.finite_univ
    _ = Module.finrank O Ω[O⁄k] := by rw [Set.ncard_univ, Nat.card_fin, Module.finrank_baseChange]

private theorem w748225 {K : Type} [Field K] [Algebra O K] [Algebra k K]
    [IsScalarTower k O K] (c : ℕ) (y : Fin c → O) (hy : w013894 O c y) :
    c = Module.finrank O Ω[O⁄k] ∧ ∀ a : O, ∃ e : Fin c → O,
      KaehlerDifferential.D k K (algebraMap O K a) =
        ∑ i, algebraMap O K (e i) • KaehlerDifferential.D k K (algebraMap O K (y i)) := by
  have hle : c ≤ Module.finrank O Ω[O⁄k] := by
    have h1 := ringKrullDim_le_spanFinrank_maximalIdeal O
    rw [← hy.2] at h1
    have h2 := w584800 (k := k) (O := O)
    have h3 : c ≤ (maximalIdeal O).spanFinrank := by exact_mod_cast h1
    omega
  have w217862 := w890838 (k := k) y hy.1
  have w112245 : Module.finrank O Ω[O⁄k] ≤ c := by
    have := finrank_le_of_span_eq_top w217862
    rwa [Module.finrank_baseChange, Fintype.card_fin] at this
  have hc : c = Module.finrank O Ω[O⁄k] := le_antisymm hle w112245
  refine ⟨hc, fun a => ?_⟩
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank w217862.ge
    (by rw [Fintype.card_fin, Module.finrank_baseChange, hc])
  let b := Module.Basis.mk hli w217862.ge
  have htop : Submodule.span O (Set.range fun i => KaehlerDifferential.D k O (y i)) = ⊤ :=
    span_eq_top_of_tmul_eq_basis _ b fun i => by simp [b]
  have hmem : KaehlerDifferential.D k O a ∈
      Submodule.span O (Set.range fun i => KaehlerDifferential.D k O (y i)) := htop ▸ trivial
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hmem
  refine ⟨e, ?_⟩
  have := congrArg (KaehlerDifferential.map k k O K) he
  simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraMap_smul]

end w487651

private theorem w189944 {A O : Type} [CommRing A] [CommRing O]
    [Algebra A O] (p : Ideal A) [p.IsMaximal] [IsLocalization.AtPrime O p] [IsLocalRing O] :
    Function.Surjective fun a : A => residue O (algebraMap A O a) := by
  intro ζ
  obtain ⟨b, rfl⟩ := residue_surjective ζ
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl b
  let := Ideal.Quotient.field p
  have hs : Ideal.Quotient.mk p s.1 ≠ 0 := fun h => s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk p s.1)⁻¹
  have hst : s.1 * t - 1 ∈ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ht, mul_inv_cancel₀ hs, map_one,
      sub_self]
  have hmem : algebraMap A O (s.1 * t - 1) ∈ maximalIdeal O :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff O p _).mpr hst
  have h1 : residue O (algebraMap A O s.1) * residue O (algebraMap A O t) = 1 := by
    have := (residue_eq_zero_iff _).mpr hmem
    rwa [map_sub, map_mul, map_one, map_sub, map_mul, map_one, sub_eq_zero] at this
  have h2 : IsLocalization.mk' O a s * algebraMap A O s.1 = algebraMap A O a :=
    IsLocalization.mk'_spec O a s
  refine ⟨a * t, ?_⟩
  dsimp only
  calc residue O (algebraMap A O (a * t))
      = residue O (algebraMap A O a) * residue O (algebraMap A O t) := by rw [map_mul, map_mul]
    _ = residue O (IsLocalization.mk' O a s) *
          (residue O (algebraMap A O s.1) * residue O (algebraMap A O t)) := by
        rw [← h2, map_mul]; ring
    _ = residue O (IsLocalization.mk' O a s) := by rw [h1, mul_one]

open AlgebraicGeometry CategoryTheory in
theorem w072966 : w890880 := by
  intro k _ _ V x hx c y hy
  obtain ⟨U, -, W, hW, hxW, e, w592180⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := V.dim)
      (f := V.toBase) x
  have hU : U = ⊤ := by
    rw [eq_top_iff]
    intro p _
    rw [Subsingleton.elim p (V.toBase x)]
    exact e hxW
  subst hU
  let φ : k →+* Γ(V.X, W) :=
    (V.toBase.appLE ⊤ W e).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let : Algebra k Γ(V.X, W) := φ.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension V.dim k Γ(V.X, W) :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv w592180
  let : Algebra Γ(V.X, W) (V.X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk V.X.presheaf (U := W) ⟨x, hxW⟩
  have : Algebra.IsStandardSmooth k Γ(V.X, W) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth V.dim
  have : Algebra.FormallySmooth k Γ(V.X, W) := Algebra.Smooth.formallySmooth
  let p := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  have : IsLocalization.AtPrime (V.X.presheaf.stalk x) p := hW.isLocalization_stalk ⟨x, hxW⟩
  have : p.IsMaximal := hW.primeIdealOf_isMaximal_of_isClosed ⟨x, hxW⟩ hx
  let : Algebra k (V.X.presheaf.stalk x) :=
    ((algebraMap Γ(V.X, W) (V.X.presheaf.stalk x)).comp (algebraMap k Γ(V.X, W))).toAlgebra
  have : IsScalarTower k Γ(V.X, W) (V.X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallySmooth Γ(V.X, W) (V.X.presheaf.stalk x) :=
    Algebra.FormallySmooth.of_isLocalization p.primeCompl
  have : Algebra.FormallySmooth k (V.X.presheaf.stalk x) :=
    Algebra.FormallySmooth.comp k Γ(V.X, W) _
  have : IsNoetherianRing Γ(V.X, W) := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing (V.X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  have : Nontrivial Γ(V.X, W) := (algebraMap Γ(V.X, W) (V.X.presheaf.stalk x)).domain_nontrivial
  have hbc : IsBaseChange (V.X.presheaf.stalk x)
      (KaehlerDifferential.map k k Γ(V.X, W) (V.X.presheaf.stalk x)) :=
    IsLocalizedModule.isBaseChange p.primeCompl _ _
  have : Module.Free (V.X.presheaf.stalk x) Ω[V.X.presheaf.stalk x⁄k] :=
    Module.Free.of_equiv hbc.equiv
  have : Module.Finite (V.X.presheaf.stalk x) Ω[V.X.presheaf.stalk x⁄k] :=
    Module.Finite.equiv hbc.equiv
  have hrank : Module.finrank (V.X.presheaf.stalk x) Ω[V.X.presheaf.stalk x⁄k] = V.dim := by
    rw [← hbc.equiv.finrank_eq, Module.finrank_baseChange]
    exact Module.finrank_eq_of_rank_eq
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential V.dim)
  have : Module.Finite k (ResidueField (V.X.presheaf.stalk x)) := by
    let := Ideal.Quotient.field p
    have : Module.Finite k (Γ(V.X, W) ⧸ p) := finite_of_finite_type_of_isJacobsonRing k _
    let g : (Γ(V.X, W) ⧸ p) →ₐ[k] ResidueField (V.X.presheaf.stalk x) :=
      Ideal.Quotient.liftₐ p (IsScalarTower.toAlgHom k Γ(V.X, W) _) fun a ha =>
        (residue_eq_zero_iff _).mpr
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p _).mpr ha)
    refine Module.Finite.of_surjective g.toLinearMap fun ζ => ?_
    obtain ⟨a, rfl⟩ := w189944 (O := V.X.presheaf.stalk x) p ζ
    exact ⟨Ideal.Quotient.mk p a, rfl⟩
  have : Algebra.FormallyEtale k (ResidueField (V.X.presheaf.stalk x)) :=
    Algebra.FormallyEtale.of_isSeparable k _
  have : IsScalarTower k (V.X.presheaf.stalk x) V.K := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [V.algebraMap_eq]
    ext r
    change _ = (V.X.presheaf.stalkSpecializes _).hom ((V.X.presheaf.germ W x hxW).hom
      ((V.toBase.appLE ⊤ W e).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r)))
    simp only [← CommRingCat.comp_apply, Category.assoc, TopCat.Presheaf.germ_stalkSpecializes,
      Scheme.Hom.appLE, TopCat.Presheaf.germ_res]
    rfl
  obtain ⟨hc, hD⟩ := w748225 (k := k) (K := V.K) c y hy
  rw [hrank] at hc
  subst hc
  exact ⟨rfl, fun a => by simpa using hD a⟩

end w439130.V.w052580
