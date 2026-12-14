import P.M01596
import P.M13217

namespace w595962

open w807688 CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace

private theorem w440128 (X : Type) [TopologicalSpace X] [NoetherianSpace X] : Finite (Clopens X) := by
  have := (NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  let f (U : Clopens X) : Set (irreducibleComponents X) := {Z | Z.1 ⊆ (U : Set X)}
  have le {U V : Clopens X} (h : f U = f V) : U ≤ V := fun x hx =>
    (Set.ext_iff.1 h ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩).1
      (isIrreducible_irreducibleComponent.2.isPreconnected.subset_isClopen U.isClopen ⟨x, mem_irreducibleComponent, hx⟩)
      mem_irreducibleComponent
  exact .of_injective _ fun U V h => le_antisymm (le h) (le h.symm)

private theorem w220590 {κ : Type} [Field κ] [IsAlgClosed κ] (H : Over (Spec (.of κ))) [GrpObj H]
    [IsProper H.hom] (h : ∀ n : ℕ, n ≠ 0 → Surjective (𝟙 H ^ n).left) : ConnectedSpace H.left := by
  have := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have := QuasiCompact.compactSpace_of_compactSpace H.hom
  have : IsNoetherian H.left := {}
  have := w440128 H.left
  have := LocallyOfFiniteType.jacobsonSpace H.hom
  let o : Spec (.of κ) := IsLocalRing.closedPoint κ
  have point {C : Set H.left} (hC : IsClosed C) (ne : C.Nonempty) : ∃ x : 𝟙_ _ ⟶ H, x.left o ∈ C := by
    obtain ⟨z, hz, closed⟩ := nonempty_inter_closedPoints ne hC.isLocallyClosed
    exact ⟨Over.homMk _ (pointOfClosedPoint_comp H.hom z closed), (pointOfClosedPoint_apply H.hom z closed o).symm ▸ hz⟩
  let t (x : 𝟙_ _ ⟶ H) : H ⟶ H := 𝟙 H * toUnit H ≫ x
  let _ : MulAction (𝟙_ _ ⟶ H) (Clopens H.left) :=
    { smul x U := ⟨(t x).left ⁻¹' U, U.isClopen.preimage (t x).left.continuous⟩
      one_smul U := Clopens.ext (congrArg (fun f : H ⟶ H => f.left ⁻¹' U) (show t 1 = 𝟙 H by simp [t]))
      mul_smul x y U := Clopens.ext (congrArg (fun f : H ⟶ H => f.left ⁻¹' U) (show t (x * y) = t x ≫ t y by
        simp [t, comp_mul, _root_.mul_assoc, ← Category.assoc])) }
  have fixed (x : 𝟙_ _ ⟶ H) (U : Clopens H.left) : x • U = U := by
    have := h _ (Nat.card_pos (α := Equiv.Perm (Clopens H.left))).ne'
    have : IsClosedImmersion x.left := isClosedImmersion_of_comp_eq_id (Y := Spec (.of κ)) H.hom _ (Over.w x)
    obtain ⟨y, hy⟩ := point (C := (𝟙 H ^ Nat.card (Equiv.Perm (Clopens H.left))).left ⁻¹' Set.range x.left)
      (x.left.isClosedEmbedding.isClosed_range.preimage (Scheme.Hom.continuous _))
      ((Set.nonempty_of_mem (Set.mem_range_self o)).preimage (Scheme.Hom.surjective _))
    obtain rfl : y ≫ 𝟙 H ^ _ = x := Over.OverMorphism.ext (ext_of_apply_closedPoint_eq H.hom (Over.w _) (Over.w _)
      (hy.choose_spec.symm.trans (congrArg x.left (Subsingleton.elim (α := Spec (.of κ)) _ _))))
    rw [comp_pow, ← MulAction.toPerm_apply, ← MulAction.toPermHom_apply, map_pow, pow_card_eq_one', Equiv.Perm.one_apply]
  refine { isPreconnected_univ := fun u v hu w573381 cover ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by_contra fun c => ?_
           toNonempty := ⟨η[H].left o⟩ }
  obtain rfl : v = uᶜ := Set.ext fun z => ⟨fun p q => c ⟨z, trivial, q, p⟩, (cover trivial).resolve_left⟩
  obtain ⟨x, hx⟩ := point (isOpen_compl_iff.1 w573381) ⟨a, ha⟩
  obtain ⟨y, hy⟩ := point hu.isClosed_compl ⟨b, hb⟩
  have : (x ≫ t (x⁻¹ * y)).left o ∈ u := (fixed (x⁻¹ * y) ⟨u, isOpen_compl_iff.1 w573381, hu⟩).ge hx
  rw [show x ≫ t (x⁻¹ * y) = y by simp [t, comp_mul, ← Category.assoc]] at this
  exact hy this

variable {K : w870640} {A : w589644 K} {O : ValuationSubring K} {G : Grp (Over (Spec (.of O)))}

private theorem w470515 (A : w589644 K) {n : ℕ} (n₀ : n ≠ 0) : IsDominant (𝟙 A.X ^ n).left := by
  refine ⟨dense_iff_inter_open.2 fun U hU ne => ?_⟩
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := w123946.v896483 (algebraMap K w340002) A.X _ U isClosed_univ hU (by rwa [Set.univ_inter])
  obtain ⟨Q, rfl⟩ : ∃ Q, Q ≫ 𝟙 A.X ^ n = P := ((w123946.v490912 K (w357067.w664428.w321856 A) n n₀).1 P).imp fun Q h => by
    rw [comp_pow, Category.comp_id]
    exact h
  exact ⟨_, (hP ⟨IsLocalRing.closedPoint w340002, rfl⟩).2, Q.left _, rfl⟩

theorem w121221 [IsProper G.X.hom] [Flat G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (w756521 O.subtype)).mapGrp.obj G) : GeometricallyConnected G.X.hom := by
  have power {S : Scheme} (f : S ⟶ _) (n : ℕ) :
      (Over.pullback f).map (𝟙 G.X ^ n) = 𝟙 ((Over.pullback f).mapGrp.obj G).X ^ n := by
    let _ : GrpObj ((Over.pullback f).obj G.X) := Functor.grpObjObj
    exact (map_pow (Over.pullback f).homMonoidHom _ n).trans (congrArg (· ^ n) ((Over.pullback f).map_id _))
  have w069986 (n : ℕ) (n₀ : n ≠ 0) : Surjective (𝟙 G.X ^ n).left := by
    have := w483755 O
    have := w470515 A n₀
    have : IsIso φ.hom.hom.hom.left := (((Grp.forget _) ⋙ Over.forget _).mapIso φ).isIso_hom
    let f : A.X.left ⟶ pullback G.X.hom (w756521 O.subtype) := φ.hom.hom.hom.left
    have : IsIso f := this
    have e : φ.hom.hom.hom ≫ 𝟙 _ ^ n = (𝟙 _ ^ n) ≫ φ.hom.hom.hom := by
      rw [comp_pow, pow_comp, Category.comp_id, Category.id_comp]
    replace e : f ≫ ((Over.pullback _).map (𝟙 G.X ^ n)).left = (𝟙 A.X ^ n).left ≫ f :=
      congrArg Over.Hom.left ((congrArg _ (power _ n)).trans e)
    have : IsDominant ((f ≫ pullback.fst _ _) ≫ (𝟙 G.X ^ n).left) := by
      rw [show (f ≫ pullback.fst _ _) ≫ (𝟙 G.X ^ n).left = ((𝟙 A.X ^ n).left ≫ f) ≫ pullback.fst _ _ by
        simp [← e, pullback.lift_fst]]
      infer_instance
    have := IsDominant.of_comp (f ≫ pullback.fst _ _) (𝟙 G.X ^ n).left
    have : IsProper ((𝟙 G.X ^ n).left ≫ G.X.hom) := by rwa [Over.w]
    have := IsProper.of_comp (𝟙 G.X ^ n).left G.X.hom
    exact surjective_of_isDominant_of_isClosed_range _ (Scheme.Hom.isClosedMap _).isClosed_range
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.2 fun k _ y => ?_⟩
  let i := w756521 (algebraMap k (AlgebraicClosure k))
  have : Surjective i := ⟨Function.surjective_to_subsingleton _⟩
  have : IsProper ((Over.pullback (i ≫ y)).mapGrp.obj G).X.hom := inferInstanceAs (IsProper (pullback.snd _ _))
  have : ConnectedSpace (pullback G.X.hom (i ≫ y) :) := w220590
    ((Over.pullback (i ≫ y)).mapGrp.obj G).X fun n n₀ => power _ n ▸ MorphismProperty.overPullbackMap _ _ (w069986 n n₀)
  exact ((pullbackLeftPullbackSndIso G.X.hom y i).inv ≫ pullback.fst _ _).surjective.connectedSpace
    (Scheme.Hom.continuous _)

end w595962
