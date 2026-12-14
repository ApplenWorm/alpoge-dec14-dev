import P.M70347
import P.M17448

noncomputable section
namespace w439130.w611278.w732448
open CategoryTheory AlgebraicGeometry Limits NumberField w681870

namespace w713608

theorem w654252 {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsIrreducible U) : IrreducibleSpace X := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, hU, hx, hi⟩ := h x₀
  have w512847 : IsClopen (closure U) := by
    refine ⟨isClosed_closure, isOpen_iff_forall_mem_open.2 fun z hz => ?_⟩
    obtain ⟨V, hV, hzV, w021286⟩ := h z
    have w713276 : (V ∩ U).Nonempty := mem_closure_iff.1 hz V hV hzV
    exact ⟨V, fun v w573381 => closure_mono Set.inter_subset_right
      (subset_closure_inter_of_isPreirreducible_of_isOpen w021286.isPreirreducible hU w713276 w573381), hV, hzV⟩
  have huniv : closure U = Set.univ :=
    (isClopen_iff.1 w512847).resolve_left (Set.Nonempty.ne_empty ⟨x₀, subset_closure hx⟩)
  exact (irreducibleSpace_def X).2 (by rw [Set.top_eq_univ, ← huniv]; exact hi.closure)

theorem w944468 {k : Type} [Field k] {Y : Scheme.{0}} (y : Y ⟶ Spec (.of k)) [Smooth y]
    [ConnectedSpace Y] : IsIntegral Y := by
  have : IrreducibleSpace Y := w654252 fun x => by
    obtain ⟨B, _, _, _, _, κ, q, _, rfl, -⟩ := v651840.w196662 y x
    refine ⟨Set.range κ, κ.isOpenEmbedding.isOpen_range, ⟨q, rfl⟩, ?_⟩
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum B)).image _ κ.continuous.continuousOn
  have : ∀ x : Y, _root_.IsReduced (Y.presheaf.stalk x) := fun x => by
    obtain ⟨B, _, _, _, _, κ, q, _, rfl, -⟩ := v651840.w196662 y x
    exact isReduced_of_injective _ (asIso (κ.stalkMap q)).commRingCatIsoToRingEquiv.injective
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

theorem w332207 {k Ω : Type} [Field k] [Field Ω] (a : k →+* Ω) :
    Surjective (Spec.map (CommRingCat.ofHom a)) :=
  ⟨fun _ => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩

end w713608

open w713608 in
theorem w104161 : w984287 := by
  intro w225198 _ w709167 w947021 K _ A 𝒩 law w031074 w451795
  have := 𝒩.smooth
  let G : w873680 (𝓞 K) := .mk (Over.mk 𝒩.hom)
  have e0 : Nonempty (Grp.mk A.toOver ≅ v288993 (algebraMap (𝓞 K) K) G) := by
    obtain ⟨φ, hφ⟩ := w451795
    have hl : φ.hom.hom.left = 𝒩.isPullback.isoPullback.hom := by
      apply pullback.hom_ext
      · exact hφ.trans (IsPullback.isoPullback_hom_fst _).symm
      · exact (Over.w φ.hom.hom).trans (IsPullback.isoPullback_hom_snd _).symm
    have : IsIso ((Over.forget _).map φ.hom.hom) := by
      change IsIso φ.hom.hom.left; rw [hl]; exact Iso.isIso_hom _
    have : IsIso φ.hom.hom := isIso_of_reflects_iso _ (Over.forget _)
    exact ⟨Grp.mkIso' (asIso φ.hom.hom)⟩
  obtain ⟨e0⟩ := e0
  have hconn : ∀ (k : Type) [Field k] (a : 𝓞 K →+* k),
      ConnectedSpace (pullback 𝒩.hom (Spec.map (CommRingCat.ofHom a)) : Scheme.{0}) := by
    intro k _ a
    let Ω := AlgebraicClosure k
    obtain ⟨O, e, h, he⟩ := w225198 (𝓞 K) K Ω (algebraMap (𝓞 K) K) ((algebraMap k Ω).comp a)
      (IsFractionRing.injective (𝓞 K) K)
    let ι : 𝓞 K →+* O := (algebraMap (𝓞 K) K).codRestrict O h
    have hcomp : Spec.map (CommRingCat.ofHom O.subtype) ≫ Spec.map (CommRingCat.ofHom ι) =
        Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
    have w674330 : Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) ≅
        Over.pullback (Spec.map (CommRingCat.ofHom ι)) ⋙ Over.pullback (Spec.map (CommRingCat.ofHom O.subtype)) := by
      rw [← hcomp]; exact Over.pullbackComp _ _
    have e1 : Grp.mk A.toOver ≅ v288993 O.subtype (v288993 ι G) :=
      e0 ≪≫ (Functor.mapGrpNatIso w674330).app G ≪≫ Functor.mapGrpCompIso.app G
    have w783857 : GeometricallyConnected (v288993 ι G).X.hom :=
      w947021 K A O (v288993 ι G) (by change IsProper (pullback.snd 𝒩.hom _); infer_instance)
        (by change Flat (pullback.snd 𝒩.hom _); infer_instance) ⟨e1⟩
    have c1 : ConnectedSpace (pullback (pullback.snd 𝒩.hom (Spec.map (CommRingCat.ofHom ι)))
        (Spec.map (CommRingCat.ofHom e)) : Scheme.{0}) :=
      pullback_of_geometrically w783857.geometrically_connectedSpace Ω _
    have w694865 : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom ι) =
        Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ Spec.map (CommRingCat.ofHom a) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg _ (congrArg _ (RingHom.ext he))
    have := w332207 (algebraMap k Ω)
    let m := (pullbackLeftPullbackSndIso 𝒩.hom _ (Spec.map (CommRingCat.ofHom e))).hom ≫
      (pullback.congrHom rfl w694865).hom ≫
      (pullbackLeftPullbackSndIso 𝒩.hom _ (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).inv ≫
        pullback.fst _ _
    exact Function.Surjective.connectedSpace m.surjective m.continuous
  have hint : GeometricallyIntegral 𝒩.hom := by
    refine ⟨geometrically_iff_of_commRing.2 fun k _ _ Y fst snd h => ?_⟩
    have : Smooth snd := by rw [← h.isoPullback_hom_snd]; infer_instance
    have := hconn k (algebraMap (𝓞 K) k)
    have : ConnectedSpace Y :=
      Function.Surjective.connectedSpace h.isoPullback.inv.surjective h.isoPullback.inv.continuous
    exact w944468 snd
  refine ⟨hint, law, w451795, fun κ _ e _ => ⟨v288993 e G, 𝟙 _, by dsimp; infer_instance, ?_⟩⟩
  have hi : GeometricallyIntegral (v288993 e G).X.hom := by
    change GeometricallyIntegral (pullback.snd 𝒩.hom _); infer_instance
  have hp : IsProper (v288993 e G).X.hom := by
    change IsProper (pullback.snd 𝒩.hom _); infer_instance
  exact (w709167 κ).2 ⟨(v288993 e G).X, inferInstance, hp, hi⟩

end w439130.w611278.w732448
