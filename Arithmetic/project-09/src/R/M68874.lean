import Mathlib
import R.M27865
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

namespace w541013

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : w129261 X}

theorem w122075 (d : w541013 k f s) (i : d.cover.I₀) :
    IsPullback (d.w174448 i) ((d.seq i).v387898) s.v387898 (d.cover.f i) := by
  have hsq : CommSq ((d.seq i).v387898) (d.w174448 i) (d.cover.f i) s.v387898 :=
    ⟨(d.w159663 i).symm⟩
  have h : IsPullback ((d.seq i).v387898) (d.w174448 i) (d.cover.f i) s.v387898 :=
    IsPullback.of_iso_pullback hsq (d.v836489 i) (d.w232685 i)
      (d.w899011 i).symm
  exact h.flip

private theorem w691243 (d : w541013 k f s) (i : d.cover.I₀) :
    IsIso (pullback.snd (s.v387898 ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
  have hp := isPullback_morphismRestrict s.v387898 f.smoothLocus
  have hc := isPullback_morphismRestrict (d.cover.f i) f.smoothLocus
  have ht := isPullback_morphismRestrict ((d.seq i).v387898) (d.cover.f i ⁻¹ᵁ f.smoothLocus)
  have w619423 := ht.paste_vert (d.w122075 i).flip
  have hw : (((d.seq i).v387898 ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) ≫
        (d.cover.f i ∣_ f.smoothLocus)) ≫ f.smoothLocus.ι
      = ((((d.seq i).v387898 ⁻¹ᵁ (d.cover.f i ⁻¹ᵁ f.smoothLocus)).ι) ≫ d.w174448 i)
        ≫ s.v387898 := by
    rw [Category.assoc, hc.w]
    exact w619423.w
  have hsq : IsPullback ((d.seq i).v387898 ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus))
      (hp.lift _ _ hw) (d.cover.f i ∣_ f.smoothLocus) (s.v387898 ∣_ f.smoothLocus) := by
    refine IsPullback.of_bot ?_ ?_ hp
    · rw [hp.lift_snd, hc.w]
      exact w619423
    · rw [hp.lift_fst]
  have hiso : IsIso ((d.seq i).v387898 ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) := by
    rw [d.w273004 i]
    exact (d.w246929 i).2.2.1
  have hcomp : IsIso (hsq.flip.isoPullback.hom ≫
      pullback.snd (s.v387898 ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
    rw [hsq.flip.isoPullback_hom_snd]
    exact hiso
  exact IsIso.of_isIso_comp_left hsq.flip.isoPullback.hom
    (pullback.snd (s.v387898 ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus))

private theorem w502567 (d : w541013 k f s) :
    ∀ x : ↥(f.smoothLocus.toScheme), ∃ (i : d.cover.I₀)
      (y : ↥((d.cover.f i ⁻¹ᵁ f.smoothLocus).toScheme)),
        (d.cover.f i ∣_ f.smoothLocus) y = x := by
  intro x
  have hsup : (⨆ i, (d.cover.f i).opensRange) = ⊤ := d.cover.iSup_opensRange
  have hx : (x.1 : ↥X) ∈ (⨆ i, (d.cover.f i).opensRange : X.Opens) := by
    rw [hsup]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hi' : (x.1 : ↥X) ∈ Set.range (d.cover.f i).base := hi
  obtain ⟨y₀, hy₀⟩ := hi'
  have hmem : y₀ ∈ (d.cover.f i ⁻¹ᵁ f.smoothLocus) := by
    show (d.cover.f i).base y₀ ∈ f.smoothLocus
    rw [hy₀]
    exact x.2
  refine ⟨i, ⟨y₀, hmem⟩, ?_⟩
  have h2 := congrFun (morphismRestrict_base (d.cover.f i) f.smoothLocus) ⟨y₀, hmem⟩
  refine h2.trans (Subtype.ext ?_)
  exact hy₀

private def w159544 (d : w541013 k f s) :
    Scheme.OpenCover.{u, u} (f.smoothLocus.toScheme) :=
  Scheme.Cover.mkOfCovers d.cover.I₀
    (fun i => (d.cover.f i ⁻¹ᵁ f.smoothLocus).toScheme)
    (fun i => d.cover.f i ∣_ f.smoothLocus)
    (w502567 d)
    (fun i => show IsOpenImmersion (d.cover.f i ∣_ f.smoothLocus) from inferInstance)

theorem w799469 (d : w541013 k f s) :
    IsIso (s.v387898 ∣_ f.smoothLocus) := by
  have hh : ∀ i : d.cover.I₀, MorphismProperty.isomorphisms Scheme.{u}
      (Scheme.Cover.pullbackHom (w159544 d) (s.v387898 ∣_ f.smoothLocus) i) := by
    intro i
    exact w691243 d i
  have key : MorphismProperty.isomorphisms Scheme.{u} (s.v387898 ∣_ f.smoothLocus) :=
    IsZariskiLocalAtTarget.of_openCover (w159544 d) hh
  exact key

end w541013

end w947660

end
