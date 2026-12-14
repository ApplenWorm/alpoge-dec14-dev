module

public import P.M76138

@[expose] public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct CartesianMonoidalCategory
  MonObj GrpObj

open w864268 (w331436 w189154)

variable {Y : Scheme.{0}}

private def w288685 (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V) : Γ(Y, V) →+* ℂ :=
  (p.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

private lemma w674765 (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V)
    (s : Γ(Y, V)) : w331436 p V s = w288685 p V h s := by
  simp only [w864268.w331436, h, ↓reduceDIte, w288685, CommRingCat.hom_comp,
    RingHom.comp_apply]

private lemma w504374 (p : Spec (.of ℂ) ⟶ Y) {V V' : Y.Opens} (hle : V' ≤ V)
    (h : ⊤ ≤ p ⁻¹ᵁ V') (s : Γ(Y, V)) :
    w331436 p V' (Y.presheaf.map (homOfLE hle).op s) = w331436 p V s := by
  have h' : ⊤ ≤ p ⁻¹ᵁ V := h.trans (p.preimage_mono hle)
  rw [w674765 p V' h, w674765 p V h', w288685, w288685,
    ← Scheme.Hom.map_appLE p h (homOfLE hle).op]
  rfl

private lemma w649365 {Y' : Scheme.{0}} (p : Spec (.of ℂ) ⟶ Y') (f : Y' ⟶ Y)
    (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ (f ⁻¹ᵁ V)) (s : Γ(Y, V)) :
    w331436 p (f ⁻¹ᵁ V) (f.app V s) = w331436 (p ≫ f) V s := by
  rw [w674765 p (f ⁻¹ᵁ V) h, w674765 (p ≫ f) V h]
  exact (congrArg (fun g => (g ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom s)
    (Scheme.Hom.comp_appLE p f V ⊤ h)).symm

private lemma w598574 {R : CommRingCat.{0}} (φ : R ⟶ .of ℂ) (x : Γ(Spec R, ⊤)) :
    w331436 (Spec.map φ) ⊤ x = φ ((Scheme.ΓSpecIso R).hom x) := by
  have h : ⊤ ≤ Spec.map φ ⁻¹ᵁ (⊤ : (Spec R).Opens) := le_rfl
  rw [w674765 _ _ h, w288685]
  change ((Spec.map φ).appLE ⊤ (Spec.map φ ⁻¹ᵁ ⊤) le_rfl ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom x = _
  rw [Scheme.Hom.appLE_eq_app]
  exact congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_naturality φ)

private lemma w426595 (p : Spec (.of ℂ) ⟶ Y) {V : Y.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ V) (r : Γ(Y, V)) : ⊤ ≤ p ⁻¹ᵁ Y.basicOpen r ↔ w331436 p V r ≠ 0 := by
  have e : p ⁻¹ᵁ Y.basicOpen r = (Spec (.of ℂ)).basicOpen (p.appLE V ⊤ h r) := by
    rw [Scheme.basicOpen_appLE, top_inf_eq]
  rw [e, w674765 p V h, w288685, CommRingCat.hom_comp, RingHom.comp_apply]
  constructor
  · intro hx h0
    have hz : p.appLE V ⊤ h r = 0 := by
      apply (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      exact h0
    rw [hz, Scheme.basicOpen_zero] at hx
    exact (hx (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)).elim
  · intro h0
    have hu : IsUnit (p.appLE V ⊤ h r) := by
      have : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom
          (p.appLE V ⊤ h r))) := (isUnit_iff_ne_zero.mpr h0).map _
      simpa using this
    rw [Scheme.basicOpen_of_isUnit _ hu]

private lemma w452623 (p : Spec (.of ℂ) ⟶ Y) {W : Y.Opens} (hW : IsAffineOpen W)
    (h : ⊤ ≤ p ⁻¹ᵁ W) : Spec.map (CommRingCat.ofHom (w288685 p W h)) ≫ hW.fromSpec = p := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec p hW (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e
  rw [w288685, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, e, ← Category.assoc,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

variable {F : Type} [Field F]

private def w442026 (A : w864268 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    CommRingCat.of F ⟶ Γ(A.toOver.left, W) :=
  Spec.preimage (hW.fromSpec ≫ A.toOver.hom)

private def v768034 (A : w864268 F) {W : A.toOver.left.Opens} (_ : IsAffineOpen W) :
    Type :=
  Γ(A.toOver.left, W)

private instance w735483 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : CommRing (v768034 A hW) :=
  inferInstanceAs (CommRing Γ(A.toOver.left, W))

private instance w634160 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Algebra F (v768034 A hW) :=
  (w442026 A hW).hom.toAlgebra

private def w667821 (A : w864268 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    Spec (.of (v768034 A hW)) ⟶ A.toOver.left :=
  hW.fromSpec

private lemma w163019 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    w667821 A hW ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap F (v768034 A hW))) :=
  (Spec.map_preimage (hW.fromSpec ≫ A.toOver.hom)).symm

private def w583739 (A : w864268 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : w189154 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    v768034 A hW →+* ℂ :=
  w288685 p.left W h

private lemma w271582 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : w189154 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (w583739 A hW p h)) ≫ w667821 A hW = p.left :=
  w452623 p.left hW h

private lemma w058243 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : w189154 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    (w583739 A hW p h).comp (algebraMap F (v768034 A hW)) = emb := by
  have e : Spec.map (CommRingCat.ofHom ((w583739 A hW p h).comp (algebraMap F (v768034 A hW)))) =
      Spec.map (CommRingCat.ofHom emb) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← w163019, ← Category.assoc,
      w271582, Over.w p]
    rfl
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

private abbrev w482441 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (v768034 A hW ⊗[F] v768034 A hW))))

private lemma w523348 (A : w864268 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      v768034 A hW →+* v768034 A hW ⊗[F] v768034 A hW)) ≫ w667821 A hW) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (v768034 A hW ⊗[F] v768034 A hW))) := by
  rw [Category.assoc, w163019, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private lemma w481577 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      v768034 A hW →ₐ[F] v768034 A hW ⊗[F] v768034 A hW).toRingHom) ≫ w667821 A hW) ≫
      A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (v768034 A hW ⊗[F] v768034 A hW))) := by
  rw [Category.assoc, w163019, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private def w311215 (A : w864268 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    w482441 A hW ⟶ A.toOver :=
  Over.homMk _ (w523348 A hW)

private def w638938 (A : w864268 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    w482441 A hW ⟶ A.toOver :=
  Over.homMk _ (w481577 A hW)

private def w986943 (A : w864268 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    w482441 A hW ⟶ A.toOver :=
  lift (w638938 A hW) (w311215 A hW ≫ ι) ≫ μ

private def v789112 (A : w864268 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : w189154 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    letI := emb.toAlgebra
    v768034 A hW →ₐ[F] ℂ :=
  letI := emb.toAlgebra
  { w583739 A hW p h with
    commutes' := fun c => RingHom.congr_fun (w058243 A hW p h) c }

private def w694673 (A : w864268 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : w189154 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : w189154 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    v768034 A hW ⊗[F] v768034 A hW →+* ℂ :=
  letI := emb.toAlgebra
  (Algebra.TensorProduct.productMap (v789112 A hW p hp) (v789112 A hW q hq)).toRingHom

private lemma w597891 (A : w864268 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : w189154 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : w189154 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) (a c : v768034 A hW) :
    w694673 A hW p hp q hq (a ⊗ₜ c) = w583739 A hW p hp a * w583739 A hW q hq c :=
  rfl

private lemma w214190 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : w189154 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : w189154 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    (w694673 A hW p hp q hq).comp (algebraMap F (v768034 A hW ⊗[F] v768034 A hW)) = emb := by
  let := emb.toAlgebra
  exact RingHom.ext fun x =>
    (Algebra.TensorProduct.productMap (v789112 A hW p hp) (v789112 A hW q hq)).commutes x

private lemma w910712 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : w189154 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : w189154 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (w694673 A hW p hp q hq)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (v768034 A hW ⊗[F] v768034 A hW))) =
      Spec.map (CommRingCat.ofHom emb) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, w214190]

private def w880420 (A : w864268 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : w189154 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : w189154 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) : w189154 emb ⟶ w482441 A hW :=
  Over.homMk (Spec.map (CommRingCat.ofHom (w694673 A hW p hp q hq))) (w910712 A hW p hp q hq)

private lemma w871242 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : w189154 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : w189154 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    w880420 A hW p hp q hq ≫ w311215 A hW = p := by
  have e : (w694673 A hW p hp q hq).comp Algebra.TensorProduct.includeLeftRingHom =
      w583739 A hW p hp := by
    ext a
    simp [w694673, v789112]
  ext1
  change Spec.map (CommRingCat.ofHom (w694673 A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ w667821 A hW) = p.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, w271582]

private lemma w245478 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : w189154 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : w189154 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    w880420 A hW p hp q hq ≫ w638938 A hW = q := by
  have e : (w694673 A hW p hp q hq).comp (Algebra.TensorProduct.includeRight :
      v768034 A hW →ₐ[F] v768034 A hW ⊗[F] v768034 A hW).toRingHom = w583739 A hW q hq := by
    ext c
    simp [w694673, v789112]
  ext1
  change Spec.map (CommRingCat.ofHom (w694673 A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      v768034 A hW →ₐ[F] v768034 A hW ⊗[F] v768034 A hW).toRingHom) ≫ w667821 A hW) = q.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, w271582]

private lemma w251880 (A : w864268 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (P Q : A.v566686 emb)
    (hp : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W) (hq : ⊤ ≤ (Additive.toMul Q).left ⁻¹ᵁ W) :
    w880420 A hW _ hp _ hq ≫ w986943 A hW = Additive.toMul (Q - P) := by
  rw [w986943, ← Category.assoc, comp_lift, w245478, ← Category.assoc,
    w871242]
  rfl

private lemma w684697 (A : w864268 F) {emb : F →+* ℂ}
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) (P : A.v566686 emb) (w482450 : ℂ → A.v566686 emb)
    (hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W)
    (w459568 : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (w482450 x)).left ⁻¹ᵁ W)
    (w947021 : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => w331436 (Additive.toMul (w482450 x)).left W c) 0 0)
    {U : A.toOver.left.Opens} (s : Γ(A.toOver.left, U))
    (hU : ⊤ ≤ (Additive.toMul (w482450 0 - P)).left ⁻¹ᵁ U) :
    HasDerivAt (fun x => w331436 (Additive.toMul (w482450 x - P)).left U s) 0 0 := by
  classical
  let Φ : v768034 A hW ⊗[F] v768034 A hW → ℂ → ℂ := fun y x =>
    if hq : ⊤ ≤ (Additive.toMul (w482450 x)).left ⁻¹ᵁ W then
      w694673 A hW (Additive.toMul P) hP (Additive.toMul (w482450 x)) hq y else 0
  have hΦ : ∀ y, HasDerivAt (Φ y) 0 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a c =>
      have e : Φ (a ⊗ₜ c) =ᶠ[𝓝 0] fun x => w583739 A hW (Additive.toMul P) hP a *
          w331436 (Additive.toMul (w482450 x)).left W c := by
        filter_upwards [w459568] with x hx
        simp only [Φ, hx, ↓reduceDIte, w597891]
        congr 1
        exact (w674765 _ W hx c).symm
      simpa using
        ((w947021 c).const_mul (w583739 A hW (Additive.toMul P) hP a)).congr_of_eventuallyEq e
    | add y z hy hz =>
      have e : Φ (y + z) =ᶠ[𝓝 0] fun x => Φ y x + Φ z x := by
        filter_upwards [w459568] with x hx
        simp only [Φ, hx, ↓reduceDIte, map_add]
      simpa using (hy.add hz).congr_of_eventuallyEq e
  have w190203 : ⊤ ≤ (Additive.toMul (w482450 0)).left ⁻¹ᵁ W := w459568.self_of_nhds
  have w579870 := w251880 A hW P (w482450 0) hP w190203
  have w333658 : (w880420 A hW _ hP _ w190203).left.base (default : Spec (.of ℂ)) ∈
      (w986943 A hW).left ⁻¹ᵁ U := by
    have := hU (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
    rw [← w579870] at this
    exact this
  obtain ⟨r, w831384, hr0⟩ := (isAffineOpen_top (Spec (.of (v768034 A hW ⊗[F] v768034 A hW))))
    |>.exists_basicOpen_le (V := (w986943 A hW).left ⁻¹ᵁ U) ⟨_, w333658⟩ trivial
  have w107972 : ∀ x (hq : ⊤ ≤ (Additive.toMul (w482450 x)).left ⁻¹ᵁ W)
      (y : Γ(Spec (.of (v768034 A hW ⊗[F] v768034 A hW)), ⊤)),
      w331436 (w880420 A hW _ hP _ hq).left ⊤ y =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
    intro x hq y
    change w331436 (Spec.map (CommRingCat.ofHom _)) ⊤ y = _
    rw [w598574]
    simp only [Φ, hq, ↓reduceDIte]
    rfl
  have hmem : ∀ x (hq : ⊤ ≤ (Additive.toMul (w482450 x)).left ⁻¹ᵁ W),
      (⊤ ≤ (w880420 A hW _ hP _ hq).left ⁻¹ᵁ (Spec _).basicOpen r ↔
        Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0) := by
    intro x hq
    refine (w426595 (V := ⊤) (w880420 A hW _ hP _ hq).left
      (fun _ _ => trivial) r).trans ?_
    rw [w107972 x hq]
  have h0 : Φ ((Scheme.ΓSpecIso _).hom r) 0 ≠ 0 := (hmem 0 w190203).mp fun y _ => by
    rw [Subsingleton.elim (α := Spec (.of ℂ)) y default]
    exact hr0
  have w713276 : ∀ᶠ x in 𝓝 (0 : ℂ), Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0 :=
    (hΦ _).continuousAt.eventually_ne h0
  obtain ⟨⟨b, m⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers r)
    ((Spec _).presheaf.map (homOfLE w831384).op ((w986943 A hW).left.app U s))
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp m.2
  have key := IsLocalization.mk'_spec (Γ(Spec (.of (v768034 A hW ⊗[F] v768034 A hW)),
    (Spec _).basicOpen r)) b m
  dsimp only at hb
  rw [hb, ← hn, map_pow] at key
  have e : (fun x => w331436 (Additive.toMul (w482450 x - P)).left U s) =ᶠ[𝓝 0]
      fun x => Φ ((Scheme.ΓSpecIso _).hom b) x / Φ ((Scheme.ΓSpecIso _).hom r) x ^ n := by
    filter_upwards [w459568, w713276] with x hq hx
    have hm := (hmem x hq).mpr hx
    have hd := w251880 A hW P (w482450 x) hP hq
    have halg : ∀ y, w331436 (w880420 A hW _ hP _ hq).left ((Spec _).basicOpen r)
        (algebraMap Γ(Spec (.of (v768034 A hW ⊗[F] v768034 A hW)), ⊤)
          Γ(Spec (.of (v768034 A hW ⊗[F] v768034 A hW)),
            (Spec (.of (v768034 A hW ⊗[F] v768034 A hW))).basicOpen r) y) =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
      intro y
      rw [← w107972 x hq y]
      exact w504374 _ (Scheme.basicOpen_le _ r) hm y
    have hs : w331436 (w880420 A hW _ hP _ hq).left ((Spec _).basicOpen r)
        ((Spec _).presheaf.map (homOfLE w831384).op ((w986943 A hW).left.app U s)) =
        w331436 (Additive.toMul (w482450 x - P)).left U s := by
      rw [w504374 _ w831384 hm,
        w649365 _ _ _ (hm.trans (Scheme.Hom.preimage_mono _ w831384)), ← hd]
      rfl
    have v := congrArg (w288685 (w880420 A hW _ hP _ hq).left _ hm) key
    rw [map_mul, map_pow] at v
    simp only [← w674765 _ _ hm] at v
    rw [halg, halg, hs] at v
    rw [eq_div_iff (pow_ne_zero _ hx)]
    exact v
  have hq' : HasDerivAt (fun x => Φ ((Scheme.ΓSpecIso _).hom b) x /
      Φ ((Scheme.ΓSpecIso _).hom r) x ^ n) 0 0 := by
    convert (hΦ _).div ((hΦ _).pow n) (pow_ne_zero n h0) using 1
    simp
  exact hq'.congr_of_eventuallyEq e

theorem w663789 : w882711 := by
  intro F _ A emb U t u N M hM w354342 hN W _ hW z₀ hz₀ v w573381
  by_contra hcon
  push Not at hcon
  let v' : Fin A.dim → ℂ := N.mulVec ((M : ℂ)⁻¹ • v)
  let P : A.v566686 emb := A.w679184 u N M z₀
  let w482450 : ℂ → A.v566686 emb := fun x => A.w679184 u N M (z₀ + x • v)
  have w003889 : ∀ x, w482450 x - P = u (x • v') := by
    intro x
    change u _ - u _ = u _
    rw [smul_add, Matrix.mulVec_add, map_add, add_sub_cancel_left, smul_comm,
      Matrix.mulVec_smul]
  have hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W := hz₀.self_of_nhds
  have w459568 : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (w482450 x)).left ⁻¹ᵁ W := by
    have hl : Tendsto (fun x : ℂ => z₀ + x • v) (𝓝 0) (𝓝 z₀) := by
      have : Continuous (fun x : ℂ => z₀ + x • v) := by fun_prop
      simpa using this.tendsto 0
    exact hl.eventually hz₀
  let L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' N ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))
  have hL : ∀ z, L z = N.mulVec ((M : ℂ)⁻¹ • z) := fun z => by
    simp [L, Matrix.toLin'_apply, Matrix.mulVec_smul]
  have w947021 : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => w331436 (Additive.toMul (w482450 x)).left W c) 0 0 := by
    intro c
    obtain ⟨hopen, hdiff⟩ := w354342.w357069 W c
    have w903681 : L z₀ ∈ {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ W} := by
      change ⊤ ≤ (Additive.toMul (u (L z₀))).left ⁻¹ᵁ W
      rw [hL]
      exact hP
    have w525214 := (hdiff.differentiableAt (hopen.mem_nhds w903681)).comp z₀ L.differentiableAt
    have w990265 : (fun z => w331436 (Additive.toMul (A.w679184 u N M z)).left W c) =
        (fun z => w331436 (Additive.toMul (u z)).left W c) ∘ L := by
      funext z
      simp only [Function.comp, hL]
      rfl
    have hg : HasFDerivAt (fun z => w331436 (Additive.toMul (A.w679184 u N M z)).left W c)
        (fderiv ℂ (fun z => w331436 (Additive.toMul (A.w679184 u N M z)).left W c) z₀)
        z₀ := by
      rw [w990265]
      exact w525214.hasFDerivAt
    have w706694 : HasDerivAt (fun x : ℂ => z₀ + x • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z₀
    have := hg.comp_hasDerivAt_of_eq (0 : ℂ) w706694 (by simp)
    rw [hcon c] at this
    exact this
  have w416294 : ⊤ ≤ (Additive.toMul (w482450 0 - P)).left ⁻¹ᵁ U := by
    rw [w003889, zero_smul]
    exact w354342.zero_mem
  have hi : ∀ i,
      HasDerivAt (fun x : ℂ => w331436 (Additive.toMul (u (x • v'))).left U (t i)) 0 0 := by
    intro i
    have := w684697 A hW P w482450 hP w459568 w947021 (t i) w416294
    simpa only [w003889] using this
  have hs : HasDerivAt (fun x : ℂ => x • v') v' 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v'
  have hT := w354342.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hs (by simp)
  have w961853 : v' = 0 := by
    funext i
    simpa using (hasDerivAt_pi.mp hT i).unique (hi i)
  have w144612 : (M : ℂ)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')) w573381
  exact hN (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, w144612, w961853⟩)

end w439130.w611278
