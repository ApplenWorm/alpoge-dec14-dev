import P.M48535

namespace w595962

open CategoryTheory AlgebraicGeometry w807688 Limits

private theorem v815322 {F : Type} [Field F] (A : w589644 F) {g : ℕ} (hg : topologicalKrullDim A.X.left ≤ g) : dim A ≤ g := by
  unfold dim
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem w298954 {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : w589644 F) :
    dim (v973507 φ.toRingHom A) = dim A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (w756521 φ.toRingHom) : Scheme) = topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (w756521 φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem w294281 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem w959753 {F K : Type} [Field F] [Field K] (j : F →+* K) [Epi (w756521 j)] (A : w589644 F) :
    {P : w300491 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : w300491 (v973507 j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := w639898 j A (RingHom.id K)
  refine le_trans (w294281
    (w300491.map A (i := RingHom.id F) (i' := (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => w300491.ext ?_) (w294281 u.toAddMonoidHom u.injective)
  have k : w756521 j ≫ P.v207258 = w756521 j ≫ Q.v207258 := congrArg w300491.v207258 e
  exact (cancel_epi _).1 k

private theorem w364242 {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : w589644 F) :
    {P : w300491 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : w300491 (v973507 φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact w959753 φ.toRingHom A

theorem w296817.v900834 {g d t : ℕ} (h : w296817 g d t) (F : Type) [Field F] [NumberField F] (A : w589644 F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : w300491 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : w870640, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] w340002).fieldRange, ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] w340002)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (w364242 φ.toRingEquiv A).trans
    (h K _ hK ((w298954 φ.toRingEquiv A).trans_le (v815322 A hg))).1

end w595962
