import Mathlib
import R.M92452
import R.M09175
import R.M94334
import R.M27521
import R.M59081
import R.M25534
import R.M47406
import R.M43716
import R.M66304
import R.M17658
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w940185 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (w547425 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1))
    (hf : t * f ∈ (w138317 π Z D).ideal V) :
    f ∈ (w138317 π Z D).ideal V := by
  obtain ⟨n, hn⟩ := (w909319 π Z D V t ht (t * f)).mp hf
  refine (w909319 π Z D V t ht f).mpr ⟨n + 1, ?_⟩
  rw [pow_succ, mul_assoc]
  exact hn

private theorem w945312 {X : Scheme.{u}} (I : X.IdealSheafData)
    (U V : X.affineOpens) (e : (V : X.Opens) ≤ (U : X.Opens)) (t : Γ(X, (U : X.Opens)))
    (ht : I.ideal U = Ideal.span {t}) :
    ∃ t' : Γ(X, (V : X.Opens)), I.ideal V = Ideal.span {t'} := by
  have e' : (V : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) := e
  have h := Scheme.IdealSheafData.w513275 I (𝟙 X) U V e'
  rw [Scheme.IdealSheafData.comap_id] at h
  refine ⟨(Scheme.Hom.appLE (𝟙 X) (U : X.Opens) (V : X.Opens) e').hom t, ?_⟩
  rw [h, ht, Ideal.map_span, Set.image_singleton]

private theorem w630261 {W : Scheme.{u}} (P : W.affineOpens)
    (d : Γ(W, (P : W.Opens))) {u : Γ(W, (P : W.Opens))}
    (hu : u ∈ nonZeroDivisors Γ(W, (P : W.Opens))) :
    (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
      ∈ nonZeroDivisors Γ(W, W.basicOpen d) := by
  have := P.2.isLocalization_basicOpen d
  have halg : (algebraMap Γ(W, (P : W.Opens)) Γ(W, W.basicOpen d))
      = (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom := rfl
  have h : algebraMap Γ(W, (P : W.Opens)) Γ(W, W.basicOpen d) u
      ∈ nonZeroDivisors Γ(W, W.basicOpen d) :=
    IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers d)
      (S := Γ(W, W.basicOpen d)) hu
  rwa [halg] at h

private theorem w729332 {R : Type u} [CommRing R] {a b : R}
    (hb : b ∈ nonZeroDivisors R) (hab : a ∣ b) : a ∈ nonZeroDivisors R := by
  obtain ⟨c, hc⟩ := hab
  have key : ∀ z : R, a * z = 0 → z = 0 := by
    intro z hz
    refine (mem_nonZeroDivisors_iff.mp hb).1 z ?_
    rw [hc, mul_assoc, mul_comm c z, ← mul_assoc, hz, zero_mul]
  exact mem_nonZeroDivisors_iff.mpr ⟨key, fun z hz => key z (by rw [mul_comm]; exact hz)⟩

private theorem w573170 {W : Scheme.{u}} (U : W.Opens) (x : Γ(W, U))
    (h : ∀ w ∈ U, ∃ (P : W.Opens) (hP : P ≤ U), w ∈ P ∧
      (W.presheaf.map (homOfLE hP).op).hom x = 0) : x = 0 := by
  classical
  choose P hP hmem w579418 using h
  refine TopCat.Sheaf.eq_of_locally_eq' W.sheaf
    (fun w : { w : ↥W // w ∈ U } => P w.1 w.2) U
    (fun w => homOfLE (hP w.1 w.2)) ?_ x 0 ?_
  · exact fun w hw => Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hmem w hw⟩
  · intro w
    rw [map_zero]
    exact w579418 w.1 w.2

theorem w992143 {X X₁ S : Scheme.{u}}
    (j : S ⟶ X) (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    j.ker ≤ ((w138317 π Z j.ker).subschemeι ≫ π).ker := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.le_map_iff_comap_le]
  exact w828430 π Z j.ker

theorem w037096 {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ∃ q : (w138317 π Z j.ker).subscheme ⟶ S,
      q ≫ j = (w138317 π Z j.ker).subschemeι ≫ π :=
  ⟨AlgebraicGeometry.IsClosedImmersion.lift j ((w138317 π Z j.ker).subschemeι ≫ π)
      (w992143 j π Z),
    AlgebraicGeometry.IsClosedImmersion.lift_fac j _ _⟩

def w004064 {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    (w138317 π Z j.ker).subscheme ⟶ S :=
  (w037096 j π Z).choose

theorem w528710 {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    w004064 j π Z ≫ j = (w138317 π Z j.ker).subschemeι ≫ π :=
  (w037096 j π Z).choose_spec

theorem w990697 {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (h : w718279 π Z) :
    w718279 (w004064 j π Z) (Z.comap j) := by
  have : QuasiCompact (w547425 π Z j.ker) :=
    w947660.w440212 π Z j.ker
  have hcomap : (Z.comap j).comap (w004064 j π Z)
      = (Z.comap π).comap (w138317 π Z j.ker).subschemeι := by
    rw [← Scheme.IdealSheafData.comap_comp, w528710,
      Scheme.IdealSheafData.comap_comp]
  refine ⟨?_, ?_⟩
  · rw [hcomap]
    intro x
    obtain ⟨V, t, hxV, -, w937810⟩ := h.1 ((w138317 π Z j.ker).subschemeι.base x)
    refine ⟨⟨(w138317 π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
      V.2.preimage (w138317 π Z j.ker).subschemeι⟩,
      ((w138317 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t, hxV, ?_, ?_⟩
    · have key : ∀ z : Γ((w138317 π Z j.ker).subscheme,
          (w138317 π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens)),
          z * ((w138317 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t = 0 → z = 0 := by
        intro z hz
        have hinj : Function.Injective
            ⇑(((w138317 π Z j.ker).subschemeObjIso V).hom.hom) := by
          intro A B hAB
          have h1 : ((((w138317 π Z j.ker).subschemeObjIso V).hom ≫
              ((w138317 π Z j.ker).subschemeObjIso V).inv).hom) A
              = ((((w138317 π Z j.ker).subschemeObjIso V).hom ≫
              ((w138317 π Z j.ker).subschemeObjIso V).inv).hom) B := by
            simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hAB]
          simpa using h1
        have w701487 : ((w138317 π Z j.ker).subschemeι.app (V : X₁.Opens))
            ≫ ((w138317 π Z j.ker).subschemeObjIso V).hom
            = CommRingCat.ofHom (Ideal.Quotient.mk ((w138317 π Z j.ker).ideal V)) := by
          rw [Scheme.IdealSheafData.subschemeι_app, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]
        have hft : (((w138317 π Z j.ker).subschemeObjIso V).hom.hom)
            (((w138317 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t)
            = Ideal.Quotient.mk ((w138317 π Z j.ker).ideal V) t := by
          have h2 : ((((w138317 π Z j.ker).subschemeι.app (V : X₁.Opens))
              ≫ ((w138317 π Z j.ker).subschemeObjIso V).hom).hom) t
              = (((w138317 π Z j.ker).subschemeObjIso V).hom.hom)
                (((w138317 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) := by
            rw [CommRingCat.hom_comp]; rfl
          rw [← h2, w701487]
          rfl
        obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective
          ((((w138317 π Z j.ker).subschemeObjIso V).hom.hom) z)
        have h1 : (((w138317 π Z j.ker).subschemeObjIso V).hom.hom) z *
            (((w138317 π Z j.ker).subschemeObjIso V).hom.hom)
              (((w138317 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) = 0 := by
          rw [← map_mul, hz, map_zero]
        rw [hft, ← hz₀] at h1
        have h2 : Ideal.Quotient.mk ((w138317 π Z j.ker).ideal V) (z₀ * t) = 0 := by
          rw [map_mul]; exact h1
        have h3 : z₀ * t ∈ (w138317 π Z j.ker).ideal V :=
          (Ideal.Quotient.eq_zero_iff_mem).mp h2
        have h4 : z₀ ∈ (w138317 π Z j.ker).ideal V :=
          w940185 π Z j.ker V t w937810 z₀ (by rwa [mul_comm] at h3)
        have h5 : (((w138317 π Z j.ker).subschemeObjIso V).hom.hom) z = 0 := by
          rw [← hz₀]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr h4
        refine hinj ?_
        rw [h5, map_zero]
      rw [mem_nonZeroDivisors_iff]
      exact ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩
    · rw [Scheme.IdealSheafData.w513275 (Z.comap π)
          (w138317 π Z j.ker).subschemeι V
          ⟨(w138317 π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
            V.2.preimage (w138317 π Z j.ker).subschemeι⟩ le_rfl,
        w937810, Ideal.map_span, Scheme.Hom.appLE_eq_app, Set.image_singleton]
  · intro W g hg
    have w477597 : w700544 (Z.comap (g ≫ j)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨a, w722367⟩ : ∃ a : W ⟶ X₁, a ≫ π = g ≫ j :=
      ⟨h.lift (g ≫ j) w477597, h.v687630 (g ≫ j) w477597⟩
    have w663009 : (Z.comap j).comap g = (Z.comap π).comap a := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, w722367]
    have w989310 : (j.ker).comap π ≤ Scheme.Hom.ker a := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, w722367]
      apply Scheme.Hom.le_ker_comp
    have w774494 : w138317 π Z j.ker ≤ Scheme.Hom.ker a := by
      have w441061 : Scheme.Hom.ker a = Scheme.IdealSheafData.ofIdeals
          (fun U : X₁.affineOpens => RingHom.ker ((a.app (U : X₁.Opens)).hom)) := rfl
      rw [w441061, Scheme.IdealSheafData.le_ofIdeals_iff]
      intro V s hs
      rw [RingHom.mem_ker]
      refine w573170 (a ⁻¹ᵁ (V : X₁.Opens)) ((a.app (V : X₁.Opens)).hom s) ?_
      intro w hw
      obtain ⟨V₀, t₀, w576740, -, w923373⟩ := h.1 (a.base w)
      obtain ⟨c, hcle, w395796⟩ :=
        V.2.exists_basicOpen_le (⟨a.base w, w576740⟩ : ↥(V₀ : X₁.Opens)) hw
      obtain ⟨P₀, u, w769719, w955984, w151394⟩ := hg w
      have hwc : w ∈ a ⁻¹ᵁ (X₁.basicOpen c) := w395796
      obtain ⟨d, w484462, hdmem⟩ :=
        P₀.2.exists_basicOpen_le (⟨w, hwc⟩ : ↥(a ⁻¹ᵁ (X₁.basicOpen c))) w769719
      have w028581 : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
          ≤ ((V₀ : X₁.affineOpens) : X₁.Opens) := hcle
      have w452773 : ((W.affineBasicOpen d : W.affineOpens) : W.Opens)
          ≤ a ⁻¹ᵁ ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) := w484462
      have w597860 : ((W.affineBasicOpen d : W.affineOpens) : W.Opens) ≤ a ⁻¹ᵁ (V : X₁.Opens) :=
        fun z hz => X₁.basicOpen_le c (w484462 hz)
      have w634210 : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) ≤ (V : X₁.Opens) :=
        X₁.basicOpen_le c
      obtain ⟨t', ht'⟩ :=
        w945312 (Z.comap π) V₀ (X₁.affineBasicOpen c) w028581 t₀ w923373
      have hs₁ : (X₁.presheaf.map (homOfLE w634210).op).hom s
          ∈ (w138317 π Z j.ker).ideal (X₁.affineBasicOpen c) := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen]
        exact Ideal.mem_map_of_mem _ hs
      obtain ⟨n, hn⟩ := (w909319 π Z j.ker (X₁.affineBasicOpen c) t' ht'
        ((X₁.presheaf.map (homOfLE w634210).op).hom s)).mp hs₁
      have w452028 : (a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE w634210).op).hom s) = 0 := by
        have h1 := (Scheme.IdealSheafData.le_def.mp w989310) (X₁.affineBasicOpen c) hn
        exact RingHom.mem_ker.mp (Scheme.Hom.ideal_ker_le a _ h1)
      have hφ : Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) w452773
          = a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ≫ W.presheaf.map (homOfLE w452773).op := rfl
      have w921129 : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) w452773).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE w634210).op).hom s) = 0 := by
        rw [hφ, CommRingCat.hom_comp, RingHom.comp_apply, w452028, map_zero]
      have w494621 : ((Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) w452773).hom t') ^ n *
          (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) w452773).hom
            ((X₁.presheaf.map (homOfLE w634210).op).hom s) = 0 := by
        rw [← map_pow, ← map_mul]
        exact w921129
      have w389260 : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u} := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen, ← w663009, w151394, Ideal.map_span,
          Set.image_singleton]
      have w816040 : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) w452773).hom t'} := by
        rw [Scheme.IdealSheafData.w513275 (Z.comap π) a
            (X₁.affineBasicOpen c) (W.affineBasicOpen d) w452773, ht', Ideal.map_span,
          Set.image_singleton]
      have w613288 : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
          ∈ nonZeroDivisors _ := w630261 P₀ d w955984
      have hdvd : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) w452773).hom t' ∣
          (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u := by
        have hmem : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
            ∈ Ideal.span {(Scheme.Hom.appLE a
                ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) w452773).hom t'} := by
          rw [← w816040, w389260]
          exact Ideal.mem_span_singleton_self _
        exact Ideal.mem_span_singleton.mp hmem
      have w812209 := w729332 w613288 hdvd
      have w643682 := Submonoid.pow_mem (nonZeroDivisors _) w812209 n
      have w471838 : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) w452773).hom
          ((X₁.presheaf.map (homOfLE w634210).op).hom s) = 0 :=
        (mem_nonZeroDivisors_iff.mp w643682).1 _ w494621
      refine ⟨((W.affineBasicOpen d : W.affineOpens) : W.Opens), w597860, hdmem, ?_⟩
      have hsplit := Scheme.Hom.map_appLE a w452773 (homOfLE w634210).op
      have h0 : ((X₁.presheaf.map (homOfLE w634210).op
            ≫ Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) w452773).hom) s = 0 := by
        rw [CommRingCat.hom_comp, RingHom.comp_apply]
        exact w471838
      rw [hsplit] at h0
      have w214820 : (W.presheaf.map (homOfLE w597860).op).hom ((a.app (V : X₁.Opens)).hom s)
          = (Scheme.Hom.appLE a (V : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) w597860).hom s := rfl
      rw [w214820]
      exact h0
    have w704232 : Scheme.Hom.ker (w138317 π Z j.ker).subschemeι
        ≤ Scheme.Hom.ker a := by
      rwa [Scheme.IdealSheafData.ker_subschemeι]
    have w107966 : AlgebraicGeometry.IsClosedImmersion.lift
        (w138317 π Z j.ker).subschemeι a w704232
        ≫ (w138317 π Z j.ker).subschemeι = a :=
      AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift
      (w138317 π Z j.ker).subschemeι a w704232, ?_, ?_⟩
    · have hfac : (AlgebraicGeometry.IsClosedImmersion.lift
          (w138317 π Z j.ker).subschemeι a w704232
          ≫ w004064 j π Z) ≫ j = g ≫ j := by
        rw [Category.assoc, w528710, ← Category.assoc, w107966, w722367]
      exact (cancel_mono j).mp hfac
    · intro y hy
      have h1 : (y ≫ (w138317 π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [Category.assoc, ← w528710, ← Category.assoc, hy]
      have h2 : ((AlgebraicGeometry.IsClosedImmersion.lift
          (w138317 π Z j.ker).subschemeι a w704232)
          ≫ (w138317 π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [w107966, w722367]
      have h3 := h.v849161 w477597 h1 h2
      exact (cancel_mono (w138317 π Z j.ker).subschemeι).mp h3

theorem w405925 {X X₁ : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (h : w718279 π Z) : AlgebraicGeometry.IsLocallyNoetherian X₁ := by
  have : AlgebraicGeometry.IsProper π := w970243 X X₁ π Z h
  exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian π

theorem w957296 : w818840.{u} := by
  intro X X₁ S hX j hj π Z hπ _
  have := hX
  have := hj
  have := w405925 π Z hπ
  exact ⟨w004064 j π Z, w528710 j π Z,
    w990697 j π Z hπ⟩

theorem w259489 {X X₁ S T : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (hπ : w718279 π Z)
    (ι : T ⟶ X₁) [AlgebraicGeometry.IsClosedImmersion ι]
    (hι : ι.ker = w138317 π Z j.ker) (ψ : T ⟶ S)
    (hψ : ψ ≫ j = ι ≫ π) :
    w718279 ψ (Z.comap j) := by
  have w704232 : Scheme.Hom.ker (w138317 π Z j.ker).subschemeι = Scheme.Hom.ker ι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hι]
  have hu : AlgebraicGeometry.IsClosedImmersion.lift
      (w138317 π Z j.ker).subschemeι ι (le_of_eq w704232)
      ≫ (w138317 π Z j.ker).subschemeι = ι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have w573381 : AlgebraicGeometry.IsClosedImmersion.lift ι
      (w138317 π Z j.ker).subschemeι (le_of_eq w704232.symm) ≫ ι
      = (w138317 π Z j.ker).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift
      (w138317 π Z j.ker).subschemeι ι (le_of_eq w704232)) := by
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift ι
      (w138317 π Z j.ker).subschemeι (le_of_eq w704232.symm), ?_, ?_⟩
    · refine (cancel_mono ι).mp ?_
      rw [Category.assoc, w573381, hu, Category.id_comp]
    · refine (cancel_mono (w138317 π Z j.ker).subschemeι).mp ?_
      rw [Category.assoc, hu, w573381, Category.id_comp]
  refine w148156 ψ (w004064 j π Z)
    (AlgebraicGeometry.IsClosedImmersion.lift
      (w138317 π Z j.ker).subschemeι ι (le_of_eq w704232)) ?_ (Z.comap j)
    (w990697 j π Z hπ)
  refine (cancel_mono j).mp ?_
  rw [Category.assoc, w528710, ← Category.assoc, hu, hψ]

theorem w853345 {W : Scheme.{u}} (J : W.IdealSheafData) (w513829 : J = ⊤) :
    w718279 (𝟙 W) J := by
  subst w513829
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_id]
    exact w262084 W
  · intro V g hg
    refine ⟨g, Category.comp_id g, ?_⟩
    intro y hy
    rw [Category.comp_id] at hy
    exact hy

end w947660

end
