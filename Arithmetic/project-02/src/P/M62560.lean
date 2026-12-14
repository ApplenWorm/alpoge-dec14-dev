import P.M58238

noncomputable section

namespace w439130.w285463.v861911



open CategoryTheory AlgebraicGeometry w919280
theorem w904509 {Φ : w919280} {E : Type} [Field E] (φ : Φ.w233111 E) (P : Φ.w558414)
    (hV : ⊤ ≤ φ.t ⁻¹ᵁ P.V) :
    IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    IsPushout (Φ.π.appLE P.V P.U P.le) (φ.t.appLE P.V ⊤ hV)
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl) (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top) := by
  have H := Scheme.Hom.isPullback_resLE φ.isPullback (US := P.V) (UT := ⊤) (UX := P.U) hV P.le
    (UY := φ.i ⁻¹ᵁ P.U) (by simp)
  have : IsAffine P.U := P.affine
  have : IsAffine P.V := P.w250295
  have : IsAffine (⊤ : (Spec (.of E)).Opens) := isAffineOpen_top _
  refine ⟨IsAffine.of_isPullback H, ?_⟩
  have : IsAffine (φ.i ⁻¹ᵁ P.U) := IsAffine.of_isPullback H
  refine (isPushout_appTop_of_isPullback H).of_iso P.V.topIso P.U.topIso
    (⊤ : (Spec (.of E)).Opens).topIso
    (φ.i ⁻¹ᵁ P.U).topIso ?_ ?_ ?_ ?_
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm

theorem w289883 (Y : Scheme.{0}) [IsIntegral Y] (W : Y.Opens)
    (h : genericPoint Y ∈ W)
    (s : Γ(Y, W)) : w868817 (w470903 Y) s (Y.presheaf.germ W (genericPoint Y) h s) := by
  have e : w470903 Y = Spec.map (𝟙 _) ≫ Y.fromSpecStalk (genericPoint Y) := by simp [w470903]
  unfold w868817
  rw [e]
  have h' : (Spec.map (𝟙 (Y.presheaf.stalk (genericPoint Y))) ≫ Y.fromSpecStalk (genericPoint Y))
      (IsLocalRing.closedPoint _) ∈ W := by simpa using h
  refine ⟨h', ?_⟩
  have := ConcreteCategory.congr_hom
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
      (𝟙 (Y.presheaf.stalk (genericPoint Y))) W h') s
  rw [CategoryTheory.comp_apply] at this
  exact this

theorem w848745 {T : Scheme.{0}} {L : Type} [Field L] (t : Spec (.of L) ⟶ T)
    (V : T.Opens) (hV : ⊤ ≤ t ⁻¹ᵁ V) (g : Γ(T, V)) :
    w868817 t g ((Scheme.ΓSpecIso (.of L)).hom (t.appLE V ⊤ hV g)) := by
  have h : v586620 t ∈ V := hV trivial
  refine ⟨h, ?_⟩
  have := ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo t V h) g
  rw [CategoryTheory.comp_apply] at this
  refine this.trans ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Scheme.Hom.appLE, CategoryTheory.comp_apply]
  rfl

theorem w968769 {F : Type} [Field F] (C : w285463 F) (W : C.X.Opens)
    (h : genericPoint C.X ∈ W) (s : Γ(Spec (.of F), ⊤)) :
    algebraMap F C.field ((Scheme.ΓSpecIso (.of F)).hom s) =
      C.X.presheaf.germ W _ h (C.hom.appLE ⊤ W le_top s) := by
  show w285463.v996365 C.hom _ = _
  simp [w285463.v996365, Scheme.Hom.appLE, Scheme.Hom.appTop]
  erw [TopCat.Presheaf.germ_res_apply]
  rfl

theorem w020575 (Y : Scheme.{0}) [IsIntegral Y] :
    v586620 (w470903 Y) = genericPoint Y :=
  Scheme.fromSpecStalk_closedPoint

theorem w939309 {Φ : w919280} {E : Type} [Field E] (φ : Φ.w233111 E) :
    v586620 φ.q = φ.i (genericPoint φ.C.X) := by
  show φ.i (v586620 (w470903 φ.C.X)) = _
  rw [w020575]

theorem w364925 {Φ : w919280} {E : Type} [Field E] (φ : Φ.w233111 E) (P : Φ.w558414)
    (h : v586620 φ.q ∈ P.U) : ⊤ ≤ φ.t ⁻¹ᵁ P.V := by
  intro x _
  have hx : x = φ.C.hom (genericPoint φ.C.X) := Subsingleton.elim _ _
  have hw : Φ.π (φ.i (genericPoint φ.C.X)) = φ.t (φ.C.hom (genericPoint φ.C.X)) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, φ.isPullback.w]
  show φ.t x ∈ P.V
  rw [hx, ← hw]
  exact P.le (w939309 φ ▸ h)

theorem w468177 (w225687 : w189488) (w379557 : w795906) {Φ : w919280}
    {E : Type} [Field E] (φ : Φ.w233111 E) (P : Φ.w558414) (h : v586620 φ.q ∈ P.U)
    (hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U) (b : P.B) :
    v230335 φ.q (P.ι b) (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) := by
  have hu : v586620 (w470903 φ.C.X) ∈ φ.i ⁻¹ᵁ P.U := by
    rw [w020575]; exact hg
  have hs := ((w379557 φ.C.X (φ.i ⁻¹ᵁ P.U) φ.C.field).1 (w470903 φ.C.X)).2.2 Φ.X φ.i P.U
    le_rfl b
    (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) hu
  exact ((w225687 Φ.X φ.C.field φ.q).2.1 P.U P.mem b _ h).2
    (hs.1 (w289883 _ _ hg _))

theorem w193847 : w860789 := by
  intro _ _ w225687 w379557 _ _ Φ E _ _ φ P
  refine ⟨fun h => ?_, fun t ρ hr => ?_⟩
  · have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
      show φ.i _ ∈ P.U
      rw [← w939309]
      exact h
    have htop := w364925 φ P h
    refine ⟨(φ.t.appLE P.V ⊤ htop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom,
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl ≫ φ.C.X.presheaf.germ _ _ hg).hom, h, fun g => ?_,
      fun b => ?_⟩
    · exact w848745 φ.t P.V htop g
    · exact w468177 w225687 w379557 φ P h hg b
  obtain ⟨h, ht, hρ⟩ := hr
  have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
    show φ.i _ ∈ P.U
    rw [← w939309]
    exact h
  have htop := w364925 φ P h
  obtain ⟨w718637, hpo⟩ := w904509 φ P htop
  let w141995 := φ.C.X.presheaf.germ (φ.i ⁻¹ᵁ P.U) _ hg
  have w774279 : ∀ b, ρ b = w141995 (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b) := by
    intro b
    obtain ⟨⟨ψ, hψ, -⟩, -⟩ := w225687 Φ.X φ.C.field φ.q
    obtain ⟨h1, e1⟩ := (hψ _ _).1 (hρ b)
    obtain ⟨h2, e2⟩ := (hψ _ _).1 (w468177 w225687 w379557 φ P h hg b)
    exact e1.symm.trans e2
  have w662666 : ∀ g, t g = (Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop g) := by
    intro g
    obtain ⟨h1, e1⟩ := ht g
    obtain ⟨h2, e2⟩ := w848745 φ.t P.V htop g
    exact e1.symm.trans e2
  have w932084 : ∀ c : E, algebraMap E φ.C.field c =
      w141995 (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top ((Scheme.ΓSpecIso (.of E)).inv c)) := by
    intro c
    rw [← w968769 φ.C _ hg]
    simp
  have hw : ∀ a, φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl (Φ.π.appLE P.V P.U P.le a) =
      φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top (φ.t.appLE P.V ⊤ htop a) := by
    intro a
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, hpo.w]
  have w093507 : ρ.comp (algebraMap P.A P.B) = (algebraMap E φ.C.field).comp t := by
    refine RingHom.ext fun a => ?_
    refine (w774279 (Φ.π.appLE P.V P.U P.le a)).trans ((congrArg w141995 (hw a)).trans ?_)
    show _ = algebraMap E φ.C.field (t a)
    rw [w662666 a, w932084]
    simp
  have hsub : ∀ x ∈ Algebra.adjoin E (Set.range ρ), x ∈ Set.range w141995 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact ⟨_, (w774279 b).symm⟩
    | algebraMap r => exact ⟨_, (w932084 r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
  let w989068 := Algebra.adjoin E (Set.range ρ)
  let w044747 : Γ(Φ.X, P.U) ⟶ CommRingCat.of w989068 :=
    CommRingCat.ofHom (ρ.codRestrict w989068 fun b => Algebra.subset_adjoin ⟨b, rfl⟩)
  let w012955 : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of w989068 :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E w989068)
  have kw : Φ.π.appLE P.V P.U P.le ≫ w044747 = φ.t.appLE P.V ⊤ htop ≫ w012955 := by
    ext a
    show ρ (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E φ.C.field ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun w093507 a).trans (congrArg (algebraMap E φ.C.field) (w662666 a))
  have w107972 : ∀ a, w141995 a = ((hpo.desc w044747 w012955 kw) a : w989068) := by
    have : hpo.desc w044747 w012955 kw ≫ CommRingCat.ofHom w989068.val.toRingHom = w141995 := by
      apply hpo.hom_ext
      · rw [hpo.inl_desc_assoc]
        ext b
        exact w774279 b
      · rw [hpo.inr_desc_assoc]
        ext s
        exact w968769 φ.C _ hg s
    intro a
    rw [← this]
    rfl
  have w114966 : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = v124024 (φ.i ⁻¹ᵁ P.U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := hsub x hx
      exact ⟨hg, a, rfl⟩
    · rintro ⟨h', a, rfl⟩
      show w141995 a ∈ _
      rw [w107972 a]
      exact ((hpo.desc w044747 w012955 kw) a).2
  have w406352 : IntermediateField.adjoin E (Set.range ρ) = ⊤ := by
    have : Nonempty (φ.i ⁻¹ᵁ P.U) := ⟨⟨_, hg⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen φ.C.X _ w718637
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Γ(φ.C.X, φ.i ⁻¹ᵁ P.U)) x
    have mem : ∀ c : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U),
        algebraMap _ φ.C.field c ∈ IntermediateField.adjoin E (Set.range ρ) := by
      intro c
      apply IntermediateField.algebra_adjoin_le_adjoin
      show w141995 c ∈ _
      rw [w107972 c]
      exact ((hpo.desc w044747 w012955 kw) c).2
    exact div_mem (mem a) (mem b)
  refine ⟨⟨w093507, w406352⟩, w718637, w114966, fun R _ _ ν hν => ?_⟩
  let w456599 : Γ(Φ.X, P.U) ⟶ CommRingCat.of R := CommRingCat.ofHom ν
  let w586288 : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of R :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E R)
  have w022667 : Φ.π.appLE P.V P.U P.le ≫ w456599 = φ.t.appLE P.V ⊤ htop ≫ w586288 := by
    ext a
    show ν (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E R ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun hν a).trans (congrArg (algebraMap E R) (w662666 a))
  let d := hpo.desc w456599 w586288 w022667
  have hinj : Function.Injective w141995 := germ_injective_of_isIntegral _ _ hg
  let e : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U) ≃+* w141995.hom.range := RingEquiv.ofBijective w141995.hom.rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), w141995.hom.rangeRestrict_surjective⟩
  let incl : w989068 →+* w141995.hom.range :=
    w989068.val.toRingHom.codRestrict _ fun w => RingHom.mem_range.2 (hsub w.1 w.2)
  let w310890 : w989068 →+* R := d.hom.comp (e.symm.toRingHom.comp incl)
  have he : ∀ a (w : w989068), w141995 a = w → e.symm (incl w) = a := by
    intro a w haw
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    exact haw.symm
  refine ⟨{ w310890 with commutes' := fun c => ?_ }, fun a => ?_⟩
  · show d (e.symm (incl (algebraMap E w989068 c))) = algebraMap E R c
    rw [he _ (algebraMap E w989068 c) (w932084 c).symm]
    have := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (.of E)).inv c)) (hpo.inr_desc w456599 w586288 w022667)
    exact this.trans (by simp [w586288])
  · show d (e.symm (incl ⟨ρ a, _⟩)) = ν a
    rw [he _ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ (w774279 a).symm]
    have := congrArg (fun m => m.hom a) (hpo.inl_desc w456599 w586288 w022667)
    exact this

end w439130.w285463.v861911
