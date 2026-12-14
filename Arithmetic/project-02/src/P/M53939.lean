import P.M58238

noncomputable section

namespace w439130.w285463.v861911



open CategoryTheory AlgebraicGeometry Limits TensorProduct

namespace w523830

theorem w000079 {R S : CommRingCat.{0}} (φ : R ⟶ S) (x : R) :
    (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (φ x) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

theorem w476087 {R S : CommRingCat.{0}} {T : Scheme.{0}} (f : Spec R ⟶ T)
    (g : Spec S ⟶ T) (i : T ⟶ Spec (.of ℤ)) [IsSeparated i] (d : Γ(pullback f g, ⊤)) :
    ∃ (n : ℕ) (a : Fin n → R) (b : Fin n → S), d = ∑ j,
      (pullback.fst f g).appTop ((Scheme.ΓSpecIso R).inv (a j)) *
        (pullback.snd f g).appTop ((Scheme.ΓSpecIso S).inv (b j)) := by
  have h1 : f ≫ i = Spec.map (CommRingCat.ofHom (algebraMap ℤ R)) := specZIsTerminal.hom_ext _ _
  have h2 : g ≫ i = Spec.map (CommRingCat.ofHom (algebraMap ℤ S)) := specZIsTerminal.hom_ext _ _
  obtain ⟨j, hj, hfst, hsnd⟩ : ∃ j : pullback f g ⟶ Spec (.of (R ⊗[ℤ] S)), IsClosedImmersion j ∧
      j ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
        pullback.fst f g ∧
      j ≫ Spec.map (CommRingCat.ofHom
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := S)))) =
        pullback.snd f g := by
    refine ⟨pullback.mapDesc f g i ≫ (pullback.congrHom h1 h2).hom ≫
      (pullbackSpecIso ℤ R S).hom, inferInstance, ?_, ?_⟩
    · simp only [Category.assoc, pullbackSpecIso_hom_fst, pullback.congrHom_hom, pullback.lift_fst,
        Category.comp_id, pullback.mapDesc]
    · simp only [Category.assoc, pullbackSpecIso_hom_snd, pullback.congrHom_hom, pullback.lift_snd,
        Category.comp_id, pullback.mapDesc]
  obtain ⟨-, hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine j
  obtain ⟨y, rfl⟩ := hs d
  obtain ⟨x, rfl⟩ : ∃ x, y = (Scheme.ΓSpecIso _).inv x := ⟨(Scheme.ΓSpecIso _).hom y, by simp⟩
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul a b =>
    refine ⟨1, fun _ => a, fun _ => b, ?_⟩
    rw [Fin.sum_univ_one, ← hfst, ← hsnd, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, CommRingCat.comp_apply]
    have ha : (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).appTop
        ((Scheme.ΓSpecIso R).inv a) = (Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).inv (a ⊗ₜ 1) :=
      w000079 _ a
    have hb : (Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := S))))).appTop
        ((Scheme.ΓSpecIso S).inv b) = (Scheme.ΓSpecIso (.of (R ⊗[ℤ] S))).inv (1 ⊗ₜ b) :=
      w000079 _ b
    simp only []
    rw [ha, hb]
    rw [← map_mul, ← map_mul]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy =>
    obtain ⟨n, a, b, hab⟩ := hx
    obtain ⟨m, a', b', hab'⟩ := hy
    refine ⟨n + m, Fin.append a a', Fin.append b b', ?_⟩
    rw [map_add, map_add, hab, hab', Fin.sum_univ_add]
    simp

theorem w468275 {X Y : Scheme.{0}} (e : Y ⟶ X) (O : X.Opens) (y : Y) (h : ⊤ ≤ e ⁻¹ᵁ O)
    (hy : y ∈ (⊤ : Y.Opens)) (x : Γ(X, O)) :
    Y.presheaf.germ ⊤ y hy (e.appLE O ⊤ h x) = e.stalkMap y (X.presheaf.germ O (e y) (h hy) x) := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  exact (Scheme.Hom.germ_stalkMap_apply e O y (h hy) x).symm

theorem w428827 {X Y : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (φ : Y ⟶ Spec Γ(X, U)) (h : ⊤ ≤ (φ ≫ hU.fromSpec) ⁻¹ᵁ U) (x : Γ(X, U)) :
    φ.appTop ((Scheme.ΓSpecIso _).inv x) = (φ ≫ hU.fromSpec).appLE U ⊤ h x := by
  have key : (φ ≫ hU.fromSpec).appLE U ⊤ h = (Scheme.ΓSpecIso _).inv ≫ φ.appTop := by
    simp only [Scheme.Hom.comp_appLE, hU.fromSpec_app_self, Category.assoc, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    congr 1
    exact Scheme.Hom.map_appLE (f := φ) (U := hU.fromSpec ⁻¹ᵁ U) (V := ⊤) h _
  rw [key, CommRingCat.comp_apply]

theorem w648951 {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (h : ⊤ ≤ (f ≫ g) ⁻¹ᵁ U) (h' : ⊤ ≤ f ⁻¹ᵁ (g ⁻¹ᵁ U)) (x : Γ(Z, U)) :
    (f ≫ g).appLE U ⊤ h x = f.appLE (g ⁻¹ᵁ U) ⊤ h' (g.app U x) := by
  rw [Scheme.Hom.comp_appLE]; rfl

theorem w050133 {X Y : Scheme.{0}} {φ ψ : Y ⟶ X} (e : φ = ψ) (O : X.Opens)
    (h₁ : ⊤ ≤ φ ⁻¹ᵁ O) (h₂ : ⊤ ≤ ψ ⁻¹ᵁ O) (x : Γ(X, O)) :
    φ.appLE O ⊤ h₁ x = ψ.appLE O ⊤ h₂ x := by
  subst e; rfl

end w523830

open CategoryTheory AlgebraicGeometry Limits w523830

theorem w523830 : w874261 := by
  intro G w416294 X T _ π b _ U V f hU hV hgen hf
  obtain ⟨h0, s, rfl⟩ := ((G.sections' ℚ X (π ≫ b) (U ⊓ π ⁻¹ᵁ V) hgen).2.1 f).2 hf
  set α := hU.fromSpec
  set β := hV.fromSpec
  set e := pullback.fst (α ≫ π) β ≫ α with he
  have hU' : ∀ p, e p ∈ U := fun p => by
    rw [he, Scheme.Hom.comp_apply]; exact hU.range_fromSpec.subset ⟨_, rfl⟩
  have hπ : ∀ p, π (e p) = β (pullback.snd (α ≫ π) β p) := fun p => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, he, Category.assoc, pullback.condition]
  have hV' : ∀ p, e p ∈ π ⁻¹ᵁ V := fun p => by
    show π (e p) ∈ V
    rw [hπ]; exact hV.range_fromSpec.subset ⟨_, rfl⟩
  have hW : ⊤ ≤ e ⁻¹ᵁ (U ⊓ π ⁻¹ᵁ V) := fun p _ => ⟨hU' p, hV' p⟩
  obtain ⟨q, hq⟩ : genericPoint X ∈ Set.range α := hU.range_fromSpec.symm.subset hgen.1
  obtain ⟨r, hr⟩ : π (genericPoint X) ∈ Set.range β := hV.range_fromSpec.symm.subset hgen.2
  obtain ⟨p, hp1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := α ≫ π) (g := β) q r
    (by rw [Scheme.Hom.comp_apply, hq, hr])
  have hep : e p = genericPoint X := by rw [he, Scheme.Hom.comp_apply, hp1, hq]
  obtain ⟨n, a, g, hd⟩ := w476087 (α ≫ π) β
    (b ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ))) (e.appLE (U ⊓ π ⁻¹ᵁ V) ⊤ hW s)
  have c1 : ∀ x, (pullback.fst (α ≫ π) β).appTop ((Scheme.ΓSpecIso _).inv x) =
      e.appLE U ⊤ (fun p _ => hU' p) x := fun x => w428827 hU _ _ x
  have hm : e ≫ π = pullback.snd (α ≫ π) β ≫ β := by
    rw [he, Category.assoc, pullback.condition]
  have w023400 : ⊤ ≤ (pullback.snd (α ≫ π) β ≫ β) ⁻¹ᵁ V := by
    rw [← hm]; exact fun p _ => hV' p
  have c2 : ∀ y, (pullback.snd (α ≫ π) β).appTop ((Scheme.ΓSpecIso _).inv y) =
      e.appLE (π ⁻¹ᵁ V) ⊤ (fun p _ => hV' p) (π.app V y) := fun y => by
    rw [w428827 hV _ w023400 y, w050133 hm.symm V w023400 (fun p _ => hV' p)]
    exact w648951 e π V _ _ y
  have hiso : IsIso (e.stalkMap p) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 p
  have inj : Function.Injective (e.stalkMap p) := (ConcreteCategory.bijective_of_isIso _).1
  have key : ∀ x (hx : e p = x) hx₁ hx₂ hx₃, X.presheaf.germ (U ⊓ π ⁻¹ᵁ V) x hx₁ s =
      ∑ j, X.presheaf.germ U x hx₂ (a j) * X.presheaf.germ (π ⁻¹ᵁ V) x hx₃ (π.app V (g j)) := by
    rintro x rfl hx₁ hx₂ hx₃
    apply inj
    rw [← w468275 e _ p hW trivial s, hd]
    simp only [map_sum, map_mul, c1, c2]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg₂ (· * ·) (w468275 e _ p _ trivial _)
        (w468275 e _ p _ trivial _)
  refine ⟨n, fun j => X.presheaf.germ U _ hgen.1 (a j),
    fun j => X.presheaf.germ (π ⁻¹ᵁ V) _ hgen.2 (π.app V (g j)), g,
    fun j => ⟨fun z hz => ((w416294 X).2.2 U hgen.1 (a j) z hz).1, hgen.2, rfl⟩, ?_⟩
  exact key _ hep _ _ _


end w439130.w285463.v861911
