import P.M83051

namespace w439130.w902588

open scoped Classical

namespace w934146

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private def w096915 (φ : w205338 k F F') : w205338 k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

private def w012019 (_φ : w205338 k F F') : Type := Ω[F'⁄k]

noncomputable local instance (φ : w205338 k F F') : AddCommGroup (w012019 φ) :=
  inferInstanceAs (AddCommGroup Ω[F'⁄k])

noncomputable local instance (φ : w205338 k F F') : Module F (w012019 φ) :=
  Module.compHom Ω[F'⁄k] φ.σ.toRingHom

noncomputable local instance (φ : w205338 k F F') : Module k (w012019 φ) :=
  Module.compHom Ω[F'⁄k] φ.τ.toRingHom

local instance (φ : w205338 k F F') : IsScalarTower k F (w012019 φ) where
  smul_assoc c a := by
    show ∀ m : Ω[F'⁄k], φ.σ (c • a) • m = φ.τ c • (φ.σ a • m)
    intro m
    rw [Algebra.smul_def, map_mul, φ.comm, mul_smul, algebraMap_smul]

private noncomputable def w457231 (φ : w205338 k F F') : Derivation k F (w012019 φ) where
  toFun a := (KaehlerDifferential.D k F' (φ.σ a) : Ω[F'⁄k])
  map_add' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a + b)) : Ω[F'⁄k]) =
      KaehlerDifferential.D k F' (φ.σ a) + KaehlerDifferential.D k F' (φ.σ b)
    rw [map_add, map_add]
  map_smul' c a := by
    show (KaehlerDifferential.D k F' (φ.σ (c • a)) : Ω[F'⁄k]) =
      φ.τ c • KaehlerDifferential.D k F' (φ.σ a)
    rw [Algebra.smul_def, map_mul, φ.comm, ← Algebra.smul_def, Derivation.map_smul]
  map_one_eq_zero' := by
    show (KaehlerDifferential.D k F' (φ.σ 1) : Ω[F'⁄k]) = 0
    rw [map_one, Derivation.map_one_eq_zero]
  leibniz' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a * b)) : Ω[F'⁄k]) =
      φ.σ a • KaehlerDifferential.D k F' (φ.σ b) + φ.σ b • KaehlerDifferential.D k F' (φ.σ a)
    rw [map_mul, Derivation.leibniz]

private noncomputable def w442993 (φ : w205338 k F F') (ω : Ω[F⁄k]) : Ω[F'⁄k] :=
  (w457231 φ).liftKaehlerDifferential ω

private theorem w777579 (φ : w205338 k F F') (s : F) :
    w442993 φ (KaehlerDifferential.D k F s) = KaehlerDifferential.D k F' (φ.σ s) :=
  (w457231 φ).liftKaehlerDifferential_comp_D s

private theorem w663323 (φ : w205338 k F F') : w442993 φ 0 = 0 :=
  map_zero (w457231 φ).liftKaehlerDifferential

private theorem w367416 (φ : w205338 k F F') (ω η : Ω[F⁄k]) :
    w442993 φ (ω + η) = w442993 φ ω + w442993 φ η :=
  map_add (w457231 φ).liftKaehlerDifferential ω η

private theorem w012878 (φ : w205338 k F F') (a : F) (ω : Ω[F⁄k]) :
    w442993 φ (a • ω) = φ.σ a • w442993 φ ω :=
  (w457231 φ).liftKaehlerDifferential.map_smul a ω

private theorem w158963 (φ : w205338 k F F') (c : k) (ω : Ω[F⁄k]) :
    w442993 φ (c • ω) = φ.τ c • w442993 φ ω := by
  rw [← algebraMap_smul F c ω, w012878, φ.comm, algebraMap_smul]

private theorem w914443 (φ : w205338 k F F') (ψ : w205338 k F' F)
    (h : ∀ a, ψ.σ (φ.σ a) = a) (ω : Ω[F⁄k]) : w442993 ψ (w442993 φ ω) = ω := by
  have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [w777579, w777579, h]
  | zero => rw [w663323, w663323]
  | add x y _ _ hx hy => rw [w367416, w367416, hx, hy]
  | smul a x _ hx => rw [w012878, w012878, h, hx]

private def w152585 (k F : Type) [Field k] [Field F] [Algebra k F] : Set (Ω[F⁄k]) :=
  {ω | ∀ P : w877358 k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

private theorem w498207 (φ : w205338 k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ w152585 k F) : w442993 φ ω ∈ w152585 k F' := by
  intro P'
  have hR : ∀ r : F, r ∈ (P'.v412612 (w096915 φ)).R → φ.σ r ∈ P'.R := by
    intro r hr
    rw [w877358.v412612, ValuationSubring.mem_comap] at hr
    simpa [w096915] using hr
  refine AddSubmonoid.closure_induction (motive := fun x _ => w442993 φ x ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P'.R, ∃ s ∈ P'.R, η = r • KaehlerDifferential.D k F' s}) ?_ ?_ ?_
    (hω (P'.v412612 (w096915 φ)))
  · rintro x ⟨r, hr, s, hs, rfl⟩
    rw [w012878, w777579]
    exact AddSubmonoid.subset_closure ⟨φ.σ r, hR r hr, φ.σ s, hR s hs, rfl⟩
  · rw [w663323]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [w367416]
    exact add_mem hx hy

private theorem w514516 (φ : w205338 k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ w139783 k F) : w442993 φ ω ∈ w139783 k F' := by
  induction hω using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (w498207 φ hx)
  | zero => rw [w663323]; exact zero_mem _
  | add x y _ _ hx hy => rw [w367416]; exact add_mem hx hy
  | smul c x _ hx => rw [w158963]; exact Submodule.smul_mem _ _ hx

private noncomputable def w388949 (φ : w205338 k F F') : w139783 k F ≃+ w139783 k F' where
  toFun ω := ⟨w442993 φ ω, w514516 φ ω.2⟩
  invFun η := ⟨w442993 (w096915 φ) η, w514516 (w096915 φ) η.2⟩
  left_inv ω := Subtype.ext (w914443 φ (w096915 φ) φ.σ.symm_apply_apply ω)
  right_inv η := Subtype.ext (w914443 (w096915 φ) φ φ.σ.apply_symm_apply η)
  map_add' ω η := Subtype.ext (w367416 φ ω η)

private theorem w858492 (φ : w205338 k F F') : w236986 k F' = w236986 k F := by
  unfold w236986
  rw [Module.finrank, Module.finrank,
    rank_eq_of_equiv_equiv φ.τ (w388949 φ) φ.τ.bijective fun c ω => Subtype.ext
      (w158963 φ c ω)]

private theorem w652438 (φ : w205338 k F F') (x : F) {a : F}
    (ha : a ∈ IntermediateField.adjoin k {x}) :
    φ.σ a ∈ IntermediateField.adjoin k {φ.σ x} := by
  let L : IntermediateField k F :=
    ((IntermediateField.adjoin k {φ.σ x}).toSubfield.comap φ.σ.toRingHom).toIntermediateField
      fun c => by
        show φ.σ (algebraMap k F c) ∈ IntermediateField.adjoin k {φ.σ x}
        rw [φ.comm]
        exact IntermediateField.algebraMap_mem _ _
  have hle : IntermediateField.adjoin k {x} ≤ L := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin k {φ.σ x} (Set.mem_singleton _)
  exact hle ha

private theorem w653551 (φ : w205338 k F F') {x : F} (hx : Transcendental k x) :
    Transcendental k (φ.σ x) := by
  rintro ⟨p, hp, hpx⟩
  apply hx
  refine ⟨p.map φ.τ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.τ.symm.injective).mpr hp, ?_⟩
  apply φ.σ.injective
  have hcomp : φ.σ.toRingHom.comp ((algebraMap k F).comp φ.τ.symm.toRingHom) = algebraMap k F' := by
    ext c
    simp [φ.comm]
  change φ.σ.toRingHom (Polynomial.aeval x (p.map φ.τ.symm.toRingHom)) = φ.σ 0
  rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomp,
    ← Polynomial.aeval_def]
  exact hpx

private theorem w206859 [hF : w030724 k F] (φ : w205338 k F F') : w030724 k F' := by
  obtain ⟨x, hx, hfin⟩ := hF.w059386
  refine ⟨hF.w026728, hF.w734117, φ.σ x, w653551 φ hx, ?_⟩
  have w266882 : ∀ b ∈ IntermediateField.adjoin k {φ.σ x},
      φ.σ.symm b ∈ IntermediateField.adjoin k {x} := fun b hb => by
    have := w652438 (w096915 φ) (φ.σ x) hb
    simpa [w096915] using this
  let restr : IntermediateField.adjoin k {x} →+* IntermediateField.adjoin k {φ.σ x} :=
    φ.σ.toRingHom.restrict _ _ fun a ha => w652438 φ x ha
  have hbij : Function.Bijective restr := by
    refine ⟨fun a b hab => Subtype.ext (φ.σ.injective (congrArg Subtype.val hab)), fun b => ?_⟩
    exact ⟨⟨φ.σ.symm b, w266882 b b.2⟩, Subtype.ext (φ.σ.apply_symm_apply b)⟩
  have hrank := rank_eq_of_equiv_equiv restr φ.σ.toAddEquiv hbij fun a m => by
    show φ.σ ((a : F) * m) = φ.σ (a : F) * φ.σ m
    exact map_mul φ.σ (a : F) m
  have hlt : Module.rank (IntermediateField.adjoin k {x}) F < Cardinal.aleph0 :=
    Module.rank_lt_aleph0_iff.mpr hfin
  rw [hrank] at hlt
  exact Module.rank_lt_aleph0_iff.mp hlt

end w934146

theorem w644999 : w296831 := by
  intro _ _ k F F' _ _ _ _ _ _ φ
  exact ⟨w934146.w206859 φ, w934146.w858492 φ⟩

end w439130.w902588
