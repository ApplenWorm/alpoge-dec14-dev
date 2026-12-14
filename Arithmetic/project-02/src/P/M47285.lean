import P.M58238

noncomputable section

namespace w439130.w285463.v861911




namespace w385879

variable {A B S M : Type} [CommRing A] [CommRing B] [Algebra A B] [CommRing S] [Algebra B S]
  [AddCommGroup M] [Module S M]

theorem v407508 (hC : w199437) (δ : Derivation A B B) (hδ : w251316 δ) (u : B) (D : S →+ M)
    (hD : ∀ x y, D (x * y) = x • D y + y • D x)
    (hA : ∀ a : A, D (algebraMap B S (algebraMap A B a)) = 0) (hu : D (algebraMap B S u) = 0)
    (hunit : IsUnit (algebraMap B S (δ u))) (f : B) : D (algebraMap B S f) = 0 := by
  let : Module B M := Module.compHom M (algebraMap B S)
  let : Module A M := Module.compHom M ((algebraMap B S).comp (algebraMap A B))
  have : IsScalarTower A B M := ⟨fun a b m => by
    show algebraMap B S (a • b) • m =
      algebraMap B S (algebraMap A B a) • algebraMap B S b • m
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let d : Derivation A B M :=
    { toFun := fun f => D (algebraMap B S f)
      map_add' := fun x y => by simp
      map_smul' := fun a x => by
        show D (algebraMap B S (a • x)) =
          algebraMap B S (algebraMap A B a) • D (algebraMap B S x)
        rw [Algebra.smul_def, map_mul, hD, hA, smul_zero, add_zero]
      map_one_eq_zero' := by
        show D (algebraMap B S 1) = 0
        simpa using hA 1
      leibniz' := fun x y => by
        show D (algebraMap B S (x * y)) =
          algebraMap B S x • D (algebraMap B S y) + algebraMap B S y • D (algebraMap B S x)
        rw [map_mul, hD] }
  have h := hC A B δ hδ M d u f
  have hdu : d u = 0 := hu
  rw [hdu, smul_zero] at h
  exact (hunit.smul_eq_zero).mp h

end w385879

theorem w385879 : w057041 := by
  intro _ hC w634891 A B _ _ _ δ hδ u
  obtain ⟨n, P, -⟩ := id hδ
  have : Algebra.FiniteType A B := P.finiteType
  let S := Localization.Away (δ u)
  let : Algebra (Polynomial A) S :=
    ((algebraMap B S).comp (Polynomial.aeval u).toRingHom).toAlgebra
  have hRS : ∀ p : Polynomial A,
      algebraMap (Polynomial A) S p = algebraMap B S (Polynomial.aeval u p) :=
    fun _ => rfl
  have : IsScalarTower A (Polynomial A) S := IsScalarTower.of_algebraMap_eq fun a => by
    rw [hRS, Polynomial.algebraMap_apply, Polynomial.aeval_C, IsScalarTower.algebraMap_apply A B S]
    rfl
  have : Algebra.FiniteType (Polynomial A) S :=
    Algebra.FiniteType.of_restrictScalars_finiteType A (Polynomial A) S
  have hunit : IsUnit (algebraMap B S (δ u)) := IsLocalization.Away.algebraMap_isUnit (δ u)
  have : Algebra.FormallyUnramified (Polynomial A) S := by
    constructor
    let D := KaehlerDifferential.D (Polynomial A) S
    have hA : ∀ a : A, D (algebraMap B S (algebraMap A B a)) = 0 := fun a => by
      have : algebraMap B S (algebraMap A B a) = algebraMap (Polynomial A) S (Polynomial.C a) := by
        rw [hRS, Polynomial.aeval_C]
      rw [this, Derivation.map_algebraMap]
    have hu : D (algebraMap B S u) = 0 := by
      have : algebraMap B S u = algebraMap (Polynomial A) S Polynomial.X := by
        rw [hRS, Polynomial.aeval_X]
      rw [this, Derivation.map_algebraMap]
    have hB : ∀ f : B, D (algebraMap B S f) = 0 := fun f =>
      w385879.v407508 (M := Ω[S⁄Polynomial A]) hC δ hδ u D.toLinearMap.toAddMonoidHom
        (fun x y => D.leibniz x y) hA hu hunit f
    have w264725 : ∀ s : S, D s = 0 := by
      intro s
      obtain ⟨⟨b, m⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (δ u)) s
      have hm : IsUnit (algebraMap B S m) := IsLocalization.map_units S m
      have h1 := congrArg D hs
      rw [D.leibniz, hB, hB, smul_zero, zero_add] at h1
      exact hm.smul_eq_zero.mp h1
    have htop : (⊤ : Submodule S (Ω[S⁄Polynomial A])) = ⊥ := by
      rw [eq_bot_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      simp [D, w264725 s]
    exact subsingleton_of_forall_eq 0 fun x => by
      simpa [htop] using (Submodule.mem_top : x ∈ (⊤ : Submodule S (Ω[S⁄Polynomial A])))
  have : Algebra.QuasiFinite (Polynomial A) S := inferInstance
  obtain ⟨N, hN⟩ := w634891 (Polynomial A) S inferInstance inferInstance
  refine ⟨N, fun E L _ _ _ t ρ hgen hw => ?_⟩
  let K := IntermediateField.adjoin E ({ρ u} : Set L)
  let t' : Polynomial A →+* K :=
    Polynomial.eval₂RingHom ((algebraMap E K).comp t)
      ⟨ρ u, IntermediateField.mem_adjoin_simple_self E (ρ u)⟩
  let ρ' : S →+* L := IsLocalization.Away.lift (δ u) (g := ρ) hw.isUnit
  have w694965 : ∀ b, ρ' (algebraMap B S b) = ρ b := IsLocalization.Away.lift_eq (δ u) hw.isUnit
  apply hN K L t' ρ'
  refine ⟨?_, ?_⟩
  · apply Polynomial.ringHom_ext
    · intro a
      have h1 := congrArg (fun g => g a) hgen.1
      simp only [RingHom.comp_apply] at h1 ⊢
      rw [hRS, Polynomial.aeval_C, w694965, h1, IsScalarTower.algebraMap_apply E K L]
      congr 1
      simp [t', Polynomial.eval₂_C]
    · simp only [RingHom.comp_apply]
      rw [hRS, Polynomial.aeval_X, w694965]
      simp [t', Polynomial.eval₂_X]
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin E (Set.range ρ) := by
      rw [hgen.2]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin E (Set.range ρ) ≤
        (IntermediateField.adjoin K (Set.range ρ')).restrictScalars E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨b, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin K _ ⟨algebraMap B S b, w694965 b⟩
    exact (IntermediateField.mem_restrictScalars E).mp (hle hx)

end w439130.w285463.v861911
