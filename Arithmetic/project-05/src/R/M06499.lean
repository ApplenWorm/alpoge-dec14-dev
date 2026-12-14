import Mathlib
import R.M92452
import R.M09175
import R.M94334
import R.M25534
import R.M61719
import R.M08729
import R.M59985
import R.M20984
import R.M97060
import R.M88821
import R.M25199
import R.M24582
import R.M22456
import R.M43004
import R.M36733
import R.M30912
import R.M17658
import R.M20838
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

noncomputable abbrev w110453 (k : Type u) [Field k] (M n : ℕ) : Scheme.{u} :=
  w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))

private theorem w164807 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ g))) s
      = (ConcreteCategory.hom (Scheme.Hom.appTop f))
        ((ConcreteCategory.hom (Scheme.Hom.appTop g)) s) := by
  have h : Scheme.Hom.appTop (f ≫ g) = Scheme.Hom.appTop g ≫ Scheme.Hom.appTop f := by
    simp [Scheme.Hom.appTop]
  rw [h]
  rfl

theorem w853728 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    w278268 k M n q F D ≫ w211490 k M q = D.ι ≫ w211490 k M n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, w999847, Category.assoc, w999847, w869217]
  · intro i
    obtain ⟨a⟩ := i
    show (ConcreteCategory.hom (Scheme.Hom.appTop (w278268 k M n q F D ≫ w211490 k M q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = (ConcreteCategory.hom (Scheme.Hom.appTop (D.ι ≫ w211490 k M n)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
    rw [w164807, w164807, w559452, w559452,
      w538367]

private theorem w916661 {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (i : Y ⟶ Z) [IsOpenImmersion i] (h : Smooth (f ≫ i)) : Smooth f := by
  have hsq : f ≫ i = 𝟙 X ≫ (f ≫ i) := by simp
  have hp : IsPullback f (𝟙 X) i (f ≫ i) := by
    refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk f (𝟙 X) hsq) ?_
    refine Limits.PullbackCone.IsLimit.mk _ (fun s => s.snd) (fun s => ?_) (fun s => ?_)
      (fun s m h₁ h₂ => ?_)
    · have hc : s.fst ≫ i = (s.snd ≫ f) ≫ i := by
        rw [Category.assoc]; exact s.condition
      exact ((cancel_mono i).mp hc).symm
    · simp
    · simpa using h₂
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hp.flip h

private theorem v371148 {Z : Scheme.{u}} (I : Z.IdealSheafData)
    (V : Z.affineOpens) :
    RingHom.ker (Scheme.Hom.app I.subschemeι (V : Z.Opens)).hom = I.ideal V := by
  have hinj : Function.Injective ⇑((I.subschemeObjIso V).inv.hom) := by
    intro a b hab
    have h1 : ((I.subschemeObjIso V).inv ≫ (I.subschemeObjIso V).hom).hom a
        = ((I.subschemeObjIso V).inv ≫ (I.subschemeObjIso V).hom).hom b := by
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hab]
    simpa using h1
  rw [Scheme.IdealSheafData.subschemeι_app]
  ext x
  simp only [CommRingCat.hom_comp, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom]
  rw [← map_zero ((I.subschemeObjIso V).inv.hom), hinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem w396587 {Z : Scheme.{u}} [IsAffine Z]
    (J : Ideal Γ(Z, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Z⟩ = J := by
  have h := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).apply_symm_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
    Scheme.IdealSheafData.equivOfIsAffine_apply] at h
  exact h

private theorem w726370 {Z : Scheme.{u}} [IsAffine Z] {I J : Z.IdealSheafData}
    (h : I.ideal ⟨⊤, isAffineOpen_top Z⟩ = J.ideal ⟨⊤, isAffineOpen_top Z⟩) : I = J := by
  have hI := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply I
  have w513829 := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at hI w513829
  rw [← hI, ← w513829, h]

private theorem w465878 {Z : Scheme.{u}} [IsAffine Z] (I J : Ideal Γ(Z, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  refine w726370 ?_
  simp only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, w396587]

private theorem w837553 {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (s : Set Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span s)).comap f =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop f)) '' s)) := by
  rw [Scheme.IdealSheafData.w062150, Ideal.map_span]

private theorem w540455 (k : Type u) [Field k] (m : ℕ) :
    w774289 k m Finset.univ =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.range (fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)))) := by
  rw [w583822, Finset.coe_univ, Set.image_univ]

private theorem w067305 {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [IsClosedImmersion f] :
    Scheme.Hom.ker f =
      Scheme.IdealSheafData.ofIdealTop
        (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop f))) := by
  have : IsIso (Scheme.Hom.toImage f) := inferInstance
  have hc : Scheme.Hom.toImage f ≫ (Scheme.Hom.ker f).subschemeι = f :=
    Scheme.Hom.toImage_imageι f
  have h2 : ∀ z, (CommRingCat.Hom.hom (Scheme.Hom.appTop (inv (Scheme.Hom.toImage f))))
      ((CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f))) z) = z := by
    intro z
    have hz := (w164807 (inv (Scheme.Hom.toImage f))
      (Scheme.Hom.toImage f) z).symm
    rw [IsIso.inv_hom_id] at hz
    simpa using hz
  have hinj : Function.Injective
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f))) := by
    intro a b hab
    have ha := h2 a
    rw [hab, h2 b] at ha
    exact ha.symm
  have happ : ∀ z, (CommRingCat.Hom.hom (Scheme.Hom.appTop f)) z
      = (CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f)))
        ((CommRingCat.Hom.hom (Scheme.Hom.appTop ((Scheme.Hom.ker f).subschemeι))) z) := by
    intro z
    conv_lhs => rw [← hc]
    rw [w164807]
  have w328209 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop f)) =
      RingHom.ker (CommRingCat.Hom.hom
        (Scheme.Hom.appTop ((Scheme.Hom.ker f).subschemeι))) := by
    ext z
    simp only [RingHom.mem_ker]
    rw [happ z]
    constructor
    · intro hz
      apply hinj
      rw [hz, map_zero]
    · intro hz
      rw [hz, map_zero]
  refine w726370 ?_
  rw [w396587,
    ← v371148 (Scheme.Hom.ker f) ⟨⊤, isAffineOpen_top Y⟩]
  exact w328209.symm

private theorem w268400 (k : Type u) [Field k] (c q : ℕ) :
    (w774289 k (c + q) Finset.univ).comap
        (w128138 (w374198.{u} c q) (Spec (CommRingCat.of k))).hom
      = (w774289 k c Finset.univ).comap (w211490 k c q)
        ⊔ (w774289 k q Finset.univ).comap (w458970 k c q) := by
  have h1 : ∀ i : ULift.{u, 0} (Fin (c + q)),
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (w128138 (w374198.{u} c q) (Spec (CommRingCat.of k))).hom))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = AffineSpace.coord (Spec (CommRingCat.of k)) ((w374198.{u} c q).symm i) := by
    intro i
    simp [w128138]
  have h2 : ∀ a : Fin c,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (w211490 k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inl a) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro a
    simp
  have h3 : ∀ b : Fin q,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (w458970 k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inr b) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro b
    simp
  have w181343 :
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
          (w128138 (w374198.{u} c q) (Spec (CommRingCat.of k))).hom)) ''
        Set.range (fun i : Fin (c + q) =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i))
      = (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (w211490 k c q))) ''
          Set.range (fun a : Fin c =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)))
        ∪ (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (w458970 k c q))) ''
          Set.range (fun b : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))) := by
    ext x
    simp only [Set.mem_image, Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [h1]
      rcases w869464 : ((w374198.{u} c q).symm (ULift.up.{u, 0} i)).down with a | b
      · refine Or.inl ⟨_, ⟨a, rfl⟩, ?_⟩
        rw [h2]
        have w214820 : ULift.up.{u, 0} (Sum.inl a : Fin c ⊕ Fin q)
            = (w374198.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← w869464]
        rw [w214820]
      · refine Or.inr ⟨_, ⟨b, rfl⟩, ?_⟩
        rw [h3]
        have w214820 : ULift.up.{u, 0} (Sum.inr b : Fin c ⊕ Fin q)
            = (w374198.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← w869464]
        rw [w214820]
    · rintro (⟨y, ⟨a, rfl⟩, rfl⟩ | ⟨y, ⟨b, rfl⟩, rfl⟩)
      · refine ⟨_, ⟨((w374198.{u} c q) (ULift.up.{u, 0} (Sum.inl a))).down, rfl⟩, ?_⟩
        rw [h1, h2]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
      · refine ⟨_, ⟨((w374198.{u} c q) (ULift.up.{u, 0} (Sum.inr b))).down, rfl⟩, ?_⟩
        rw [h1, h3]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
  rw [w540455, w540455,
    w540455, w837553, w837553,
    w837553, ← w465878, ← Ideal.span_union, w181343]

theorem w978831 (w387345 : w650846.{u}) (k : Type u) [Field k]
    {A A' : Scheme.{u}} [IsAffine A] [IsAffine A'] (M c n q : ℕ)
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (hρ : w368123 (w643991 k (ULift.{u, 0} (Fin M))) ρ c)
    (g : A' ⟶ A)
    (ρ' : A' ⟶ w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))) [IsClosedImmersion ρ']
    (hcomm : ρ' ≫ w211490 k M n = g ≫ ρ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (Δ : ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (w441061 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ')) =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (w211490 k M n)))
          (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
        Ideal.span (Set.range F))
    (hD : ρ' ⁻¹ᵁ ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤)
    (hsmooth : Smooth (w278268 k M n q F
      ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))) :
    w368123 (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin n))) ρ' (c + q) := by
  classical
  have w621030 : IsAffine
      (((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).toScheme) :=
    (isAffineOpen_top (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n)))).basicOpen Δ
  have w759481 : Scheme.Hom.ker ρ' =
      (Scheme.Hom.ker ρ).comap (w211490 k M n) ⊔
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F)) := by
    rw [w067305 ρ', w441061, w465878,
      w067305 ρ, Scheme.IdealSheafData.w062150]
  have w184031 : (w774289 k q Finset.univ).comap
        (w278268 k M n q F ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
          ≫ w458970 k M q)
      = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap
          ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι := by
    have w181343 :
        ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            (w278268 k M n q F
              ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ w458970 k M q))) ''
          Set.range (fun j : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
        = ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) ''
          Set.range F := by
      rw [← Set.range_comp, ← Set.range_comp]
      refine congrArg Set.range (funext fun j => ?_)
      show (ConcreteCategory.hom (Scheme.Hom.appTop
            (w278268 k M n q F
              ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ w458970 k M q)))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
          = (ConcreteCategory.hom (Scheme.Hom.appTop
              ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) (F j)
      rw [w164807, w881114, w638189]
    rw [w540455, w837553,
      w837553, w181343]
  intro x
  obtain ⟨U₀, hU₀, q₀, w200744, w209560, w156865⟩ := hρ (g.base x)
  have := w200744
  have w632446 : (w211490 k M n).base (ρ'.base x) ∈ U₀ := by
    have hb : (ρ' ≫ w211490 k M n).base x = (g ≫ ρ).base x := by rw [hcomm]
    simpa using (hb ▸ hU₀ : _)
  have w145499 : ρ'.base x ∈
      (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    have hx : x ∈ ρ' ⁻¹ᵁ ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) := by
      rw [hD]; trivial
    exact hx
  set U : (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens :=
    (w211490 k M n ⁻¹ᵁ U₀) ⊓
      ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) with w119769
  have w953646 : U ≤ (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    rw [w119769]; exact inf_le_right
  set G : U.toScheme ⟶ w776099 k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
    (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).homOfLE w953646 ≫
      w278268 k M n q F ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
    with w281082
  have w505871 : G ≫ w211490 k M q = U.ι ≫ w211490 k M n := by
    rw [w281082, Category.assoc, w853728, ← Category.assoc, Scheme.homOfLE_ι]
  have hsub : Set.range ⇑G.base ⊆ Set.range ⇑(w211490 k M q ⁻¹ᵁ U₀).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro y ⟨z, rfl⟩
    have hz : (G ≫ w211490 k M q).base z = (U.ι ≫ w211490 k M n).base z := by rw [w505871]
    have hz' : (w211490 k M q).base (G.base z) = (w211490 k M n).base (U.ι.base z) := by
      simpa using hz
    show (w211490 k M q).base (G.base z) ∈ U₀
    rw [hz']
    have w453528 : U.ι.base z ∈ U := z.2
    exact w453528.1
  set L : U.toScheme ⟶ (w211490 k M q ⁻¹ᵁ U₀).toScheme :=
    IsOpenImmersion.lift (w211490 k M q ⁻¹ᵁ U₀).ι G hsub with w842274
  have w979095 : L ≫ (w211490 k M q ⁻¹ᵁ U₀).ι = G :=
    IsOpenImmersion.lift_fac _ _ hsub
  have w434748 : Smooth G := by
    rw [w281082]
    have := hsmooth
    infer_instance
  have w079247 : Smooth L := by
    refine w916661 L (w211490 k M q ⁻¹ᵁ U₀).ι ?_
    rw [w979095]; exact w434748
  set P : (w211490 k M q ⁻¹ᵁ U₀).toScheme ⟶ w776099 k (ULift.{u, 0} (Fin c ⊕ Fin q)) :=
    w686238 k M q c U₀ q₀ with w799076
  have w305072 : Smooth P := w850167 w387345 k M q c U₀ q₀ w209560
  set w667821 : U.toScheme ⟶ w776099 k (ULift.{u, 0} (Fin (c + q))) :=
    L ≫ P ≫ (w128138 (w374198.{u} c q) (Spec (CommRingCat.of k))).hom
    with w156894
  refine ⟨U, ⟨w632446, w145499⟩, w667821, ?_, ?_, ?_⟩
  · have := w079247
    have := w305072
    rw [w156894]
    infer_instance
  · rw [w156894, Category.assoc, Category.assoc,
      w813007, w799076, w842113, ← Category.assoc,
      w979095, w281082, Category.assoc, w869217, ← Category.assoc, Scheme.homOfLE_ι]
  · have hA : (w774289 k c Finset.univ).comap (L ≫ P ≫ w211490 k c q)
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ w211490 k M n) := by
      rw [w799076, ← w972532 k M q c U₀ q₀ w209560,
        Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, ← w156865,
        w830706, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, Category.assoc, morphismRestrict_ι,
        ← Category.assoc, w979095, w505871]
    have hB : (w774289 k q Finset.univ).comap (L ≫ P ≫ w458970 k c q)
        = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [w799076, w507323, ← Category.assoc, w979095, w281082, Category.assoc,
        Scheme.IdealSheafData.comap_comp, w184031, ← Scheme.IdealSheafData.comap_comp,
        Scheme.homOfLE_ι]
    have key : (w774289 k (c + q) Finset.univ).comap w667821
        = (w774289 k c Finset.univ).comap (L ≫ P ≫ w211490 k c q)
          ⊔ (w774289 k q Finset.univ).comap (L ≫ P ≫ w458970 k c q) := by
      rw [w156894, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
        w268400, Scheme.IdealSheafData.comap_sup,
        Scheme.IdealSheafData.comap_sup]
      simp only [← Scheme.IdealSheafData.comap_comp]
    have w362322 : w360251 (Scheme.Hom.ker ρ') U
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ w211490 k M n)
          ⊔ (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [w830706, w759481, Scheme.IdealSheafData.comap_sup,
        ← Scheme.IdealSheafData.comap_comp]
    rw [w362322, key, hA, hB]

theorem w971928 (w387345 : w650846.{u})
    (hgr : w770631.{u}) : w467790.{u} := by
  intro k _ _ X Y A w043532 w864074 w191004 _ _ _ _ i _ hi M c ρ _ hρ w770969 r h _ hh y
  obtain ⟨V, hyV, w440107, A', w250143, w929470, w893985, w019672, w679446, g, w141420, w035697, j, w520040,
    w500825, n, q, w731914, σ, w970307, w398130, F, Δ, w500400, w012884, w345332⟩ :=
      hgr k X Y A w043532 w864074 w191004 i hi M ρ hρ r h hh y
  have := w929470
  have := w970307
  refine ⟨V, hyV, w440107, A', w250143, w929470, w893985, w019672, w679446, g, w141420, w035697, j, w520040, w500825,
    n, by omega, ?_⟩
  intro N hN
  obtain ⟨p, rfl⟩ : ∃ p, N = n + p := ⟨N - n, by omega⟩
  rw [show M + (n + p) = M + n + p from by omega,
    show c + (n + p - r) = c + q + p from by omega]
  have hcc : w368123 (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      σ (c + q) :=
    w978831 w387345 k M c n q ρ w770969 g σ w398130 F Δ w500400 w012884 w345332
  have w691935 : w368123 (w643991 k (ULift.{u, 0} (Fin (M + n))))
      (σ ≫ (w128138 (w374198.{u} M n) (Spec (CommRingCat.of k))).hom)
      (c + q) :=
    w368123.w676922 hcc
      (w128138 (w374198.{u} M n) (Spec (CommRingCat.of k)))
      (w643991 k (ULift.{u, 0} (Fin (M + n))))
      (w813007 k (w374198.{u} M n))
  have : IsClosedImmersion
      (σ ≫ (w128138 (w374198.{u} M n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  have w317558 := w368123.w995248 w387345 k
      (σ ≫ (w128138 (w374198.{u} M n) (Spec (CommRingCat.of k))).hom) p w691935
  refine ⟨(σ ≫ (w128138 (w374198.{u} M n) (Spec (CommRingCat.of k))).hom) ≫
      w918657 k (M + n) p ≫
        (w128138 (w374198.{u} (M + n) p) (Spec (CommRingCat.of k))).hom,
    inferInstance, ?_, w317558⟩
  have w173505 : w918657 k (M + n) p ≫
      (w128138 (w374198.{u} (M + n) p) (Spec (CommRingCat.of k))).hom ≫
        w643991 k (ULift.{u, 0} (Fin (M + n + p)))
      = w643991 k (ULift.{u, 0} (Fin (M + n))) := by
    rw [w813007, w167544]
  simp only [Category.assoc]
  rw [w173505, w813007, ← w999847, ← Category.assoc,
    w398130, Category.assoc, hρ, w035697]

end w947660

end
