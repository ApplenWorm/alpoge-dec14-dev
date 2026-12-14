import Mathlib
import R.M25534
import R.M08729
import R.M59985
import R.M88821
import R.M25199
import R.M22456
import R.M43004
import R.M21731
import R.M56705
import R.M91250
import R.M50658
import R.M99152
import R.M31313

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

structure w288593 {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} {w119351 : V ⟶ Spec (CommRingCat.of k)}
    {G : w716446 k Y w864074} (P : w537749 G) (H : w716446 k V w119351)
    (u : V ⟶ Y) (r : ℕ) (y : ↥V) extends w895502 G H u y where
  threshold : ℕ
  presentation : ∀ N : ℕ, threshold ≤ N →
    ∃ σ : w210473 ⟶ w776099 k (ULift.{u, 0} (Fin (P.dim + N + 1))),
      AlgebraicGeometry.IsClosedImmersion σ ∧
      σ ≫ w643991 k (ULift.{u, 0} (Fin (P.dim + N + 1))) = w398194 ∧
      w368123 (w643991 k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
        (P.w640955 + (N - r) + 1)
  w904452 : r ≤ threshold

theorem w630386 (hS : w467790.{u})
    (w387345 : w650846.{u}) (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) (w119351 : V ⟶ Spec (CommRingCat.of k))
    (G : w716446 k Y w864074) (P : w537749 G) (H : w716446 k V w119351)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ w864074 = w119351) (y : ↥V) :
    Nonempty (w288593 P H u r y) := by
  classical
  obtain ⟨V₀, w576740, w640752, A', w250143, w929470, w893985, w019672, w679446, gg, w141420, hgp, w403562, w520040,
      w500825, N₀, w200986, hpres⟩ :=
    hS k Y V G.w210473 w864074 w119351 G.w398194 G.emb G.comp_eq P.dim P.w640955 P.toAffine
      P.w672433 P.w258245 r u hu y
  have := w929470
  have := w893985
  have := w019672
  have := w679446
  have := w141420
  have := w520040
  obtain ⟨σ₀, w694532, w384039, w612743⟩ := hpres N₀ le_rfl
  have := w694532
  have w816249 : AlgebraicGeometry.IsClosedImmersion H.emb := H.w137800
  have hind := H.emb.isClosedEmbedding.toIsEmbedding.toIsInducing
  obtain ⟨Ω, w976298, w971049⟩ := hind.isOpen_iff.mp V₀.isOpen
  have w635256 : H.emb.base y ∈ Ω := by
    have h0 : y ∈ ⇑H.emb.base ⁻¹' Ω := by rw [w971049]; exact w576740
    exact h0
  obtain ⟨w475147, w612980, hyU, w112431⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen H.w210473)
      (U := (⟨Ω, w976298⟩ : H.w210473.Opens)) (x := H.emb.base y) w635256
  obtain ⟨func, rfl⟩ := w612980
  have w441031 : y ∈ (H.emb ⁻¹ᵁ H.w210473.basicOpen func) := hyU
  have hsub : (H.emb ⁻¹ᵁ H.w210473.basicOpen func) ≤ V₀ := by
    intro x hx
    have hx1 : H.emb.base x ∈ H.w210473.basicOpen func := hx
    have hx2 : x ∈ ⇑H.emb.base ⁻¹' Ω := w112431 hx1
    rw [w971049] at hx2
    exact hx2
  obtain ⟨L, hL⟩ : ∃ L : Γ(w776099 k (ULift.{u, 0} (Fin (P.dim + N₀))), ⊤),
      (ConcreteCategory.hom (Scheme.Hom.appTop (w403562 ≫ σ₀))) L
        = (ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func :=
    ⟨_, w473714 k (P.dim + N₀) (w403562 ≫ σ₀) _⟩
  obtain ⟨w610752, hopen⟩ : ∃ w610752 : Γ(A', ⊤),
      w403562 ⁻¹ᵁ (A'.basicOpen w610752) = V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.w210473.basicOpen func) := by
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L, ?_⟩
    have eA : A'.basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L)
        = σ₀ ⁻¹ᵁ ((w776099 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) :=
      (Scheme.preimage_basicOpen σ₀ L).symm
    have e1 : w403562 ⁻¹ᵁ
          (σ₀ ⁻¹ᵁ ((w776099 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L))
        = (w403562 ≫ σ₀) ⁻¹ᵁ
          ((w776099 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) := rfl
    have eB : (w403562 ≫ σ₀) ⁻¹ᵁ
          ((w776099 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (w403562 ≫ σ₀))) L) :=
      Scheme.preimage_basicOpen _ _
    have e2 : V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.w210473.basicOpen func)
        = (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.w210473.basicOpen func) := rfl
    have w164545 : (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.w210473.basicOpen func)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func) :=
      Scheme.preimage_basicOpen _ _
    rw [eA, e1, eB, hL, e2, w164545]
  obtain ⟨θ, hθ⟩ : ∃ θ : (H.emb ⁻¹ᵁ H.w210473.basicOpen func).toScheme ≅
      (w403562 ⁻¹ᵁ A'.basicOpen w610752).toScheme,
      θ.hom ≫ ((w403562 ⁻¹ᵁ A'.basicOpen w610752).ι ≫ V₀.ι)
        = (H.emb ⁻¹ᵁ H.w210473.basicOpen func).ι := by
    have hrange : Set.range ⇑(H.emb ⁻¹ᵁ H.w210473.basicOpen func).ι.base
        = Set.range ⇑((w403562 ⁻¹ᵁ A'.basicOpen w610752).ι ≫ V₀.ι).base := by
      have hcomp : Set.range ⇑((w403562 ⁻¹ᵁ A'.basicOpen w610752).ι ≫ V₀.ι).base
          = ⇑V₀.ι.base '' Set.range ⇑(w403562 ⁻¹ᵁ A'.basicOpen w610752).ι.base := by
        simp [Set.range_comp]
      rw [hcomp, hopen, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      have h4 : (↑(V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.w210473.basicOpen func)) : Set ↥V₀.toScheme)
          = ⇑V₀.ι.base ⁻¹' (↑(H.emb ⁻¹ᵁ H.w210473.basicOpen func) : Set ↥V) := rfl
      rw [h4, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
      exact (Set.inter_eq_self_of_subset_left (fun x hx => hsub hx)).symm
    exact ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq _ _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have w425588 : (θ.hom ≫ (w403562 ⁻¹ᵁ A'.basicOpen w610752).ι) ≫ V₀.ι
      = (H.emb ⁻¹ᵁ H.w210473.basicOpen func).ι := by
    rw [Category.assoc]; exact hθ
  have w111819 : CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict w403562 (A'.basicOpen w610752))
      ((w403562 ⁻¹ᵁ A'.basicOpen w610752).ι ≫ (V₀.ι ≫ u)) ((A'.basicOpen w610752).ι ≫ gg) G.emb :=
    (AlgebraicGeometry.isPullback_morphismRestrict w403562 (A'.basicOpen w610752)).paste_vert w500825
  have hcomm : CategoryTheory.CommSq θ.hom
      ((H.emb ⁻¹ᵁ H.w210473.basicOpen func).ι ≫ u)
      ((w403562 ⁻¹ᵁ A'.basicOpen w610752).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) := by
    constructor
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, w425588]
  have hiso : CategoryTheory.IsPullback θ.hom
      ((H.emb ⁻¹ᵁ H.w210473.basicOpen func).ι ≫ u)
      ((w403562 ⁻¹ᵁ A'.basicOpen w610752).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) :=
    CategoryTheory.IsPullback.of_horiz_isIso hcomm
  have w471838 : CategoryTheory.IsPullback
      (θ.hom ≫ AlgebraicGeometry.morphismRestrict w403562 (A'.basicOpen w610752))
      ((H.emb ⁻¹ᵁ H.w210473.basicOpen func).ι ≫ u)
      ((A'.basicOpen w610752).ι ≫ gg) G.emb := by
    have h5 := hiso.paste_horiz w111819
    rwa [Category.id_comp] at h5
  have w727962 : AlgebraicGeometry.IsAffine (A'.basicOpen w610752).toScheme :=
    (AlgebraicGeometry.isAffineOpen_top A').basicOpen w610752
  refine ⟨{
    func := func
    mem_domain := w441031
    w210473 := (A'.basicOpen w610752).toScheme
    w398194 := (A'.basicOpen w610752).ι ≫ w250143
    w517248 := w727962
    w351380 := by infer_instance
    w480141 := by infer_instance
    w874195 := by infer_instance
    w507278 := (A'.basicOpen w610752).ι ≫ gg
    w048020 := by infer_instance
    comp_eq := by rw [Category.assoc, hgp]
    w729444 := θ.hom ≫ AlgebraicGeometry.morphismRestrict w403562 (A'.basicOpen w610752)
    w824873 := by
      have : AlgebraicGeometry.IsClosedImmersion
          (AlgebraicGeometry.morphismRestrict w403562 (A'.basicOpen w610752)) := by infer_instance
      infer_instance
    isPullback := w471838
    threshold := N₀
    w904452 := w200986
    presentation := by
      intro N hN
      obtain ⟨σ, w970307, w547474, w151985⟩ := hpres N hN
      have := w970307
      refine ⟨w833334 k (P.dim + N) σ w610752 ≫
          (w128138 (w374198.{u} (P.dim + N) 1)
            (Spec (CommRingCat.of k))).hom, by infer_instance, ?_, ?_⟩
      · rw [Category.assoc, w813007]
        exact w376639 k (P.dim + N) σ w610752 w250143 w547474
      · exact w448896 w387345 k (P.dim + N)
          (P.w640955 + (N - r)) σ w610752 w151985 }⟩

end w947660

end
