import P.M28098
import P.M69560

section

open w403962.v724242
namespace w595962

open AlgebraicGeometry CategoryTheory NumberField

structure w874488 {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  w614925 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → w492717 P (domain j) (ratio j k) = w492717 P (domain j)
      (ratio j i) * w492717 P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : w911320 e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      w492717 P.left (domain j) s = p.eval₂ e fun i => w492717 P.left (domain j) (ratio j i)

def w874488.w375031 {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : w874488 X ι)
    {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * w492717 P (c.domain j) (c.ratio j i)

def w811898 (H : ℕ) {K : w158202} (p : K → Prop) (A : w440208 K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : w874488 A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.w375031 (0 : w620177 A).v036027 (fun i => o i) ∧ (∀ i, p (o i)) ∧
      (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → w687479, (∃ P : w620177 A, c.w375031 P.v036027 y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : w687479) * ∏ j, y (μ j) = 0

end w595962

end

section

open w403962.v724242 w403962.w730781
namespace w595962

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

private theorem w088765 {Y Z : Scheme.{0}} [IsIntegral Y] (y : Y ⟶ Spec (.of w687479))
    [UniversallyClosed y]
    {W : Z.Opens} (hW : IsAffineOpen W) {g : Y ⟶ Z} (hg : Set.range g ⊆ W)
      {s s' : Spec (.of w687479) ⟶ Y}
    (hs : s ≫ y = 𝟙 _) (hs' : s' ≫ y = 𝟙 _) : s ≫ g = s' ≫ g := by
  have : IsAffine W := hW
  have w069986 := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _
      (Scheme.ΓSpecIso (.of w687479)).symm.commRingCatIsoToRingEquiv.surjective)
    (isIntegral_appTop_of_universallyClosed y))).2
  have : Epi y.appTop := ConcreteCategory.epi_of_surjective _ (Function.Surjective.of_comp w069986)
  rw [← IsOpenImmersion.lift_fac W.ι g (by rwa [W.range_ι]), ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ W.ι) (ext_of_isAffine ?_)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    (cancel_epi y.appTop).1 (show _ ≫ s.appTop = _ ≫ s'.appTop by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hs, hs'])]

variable {K : w158202} {A B : w440208 K}

theorem w575660 {δ : A.X ⊗ A.X ⟶ B.X} (left : η ▷ A.X ≫ δ = 1)
    (right : lift (𝟙 _) 1 ≫ δ = 1) : δ = 1 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have : UniversallyClosed (fst A.X A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst A.X.hom A.X.hom))
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨_, ⟨W, hW, rfl⟩, mem, -⟩ := B.X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (η[B.X].left o)) isOpen_univ
  let V : A.X.left.Opens :=
    ⟨_, ((fst A.X A.X).left.isClosedMap _ (δ.left ⁻¹ᵁ W).isOpen.isClosed_compl).isOpen_compl⟩
  have origin : η[A.X].left o ∈ V := by
    rintro ⟨z, hz, e⟩
    obtain ⟨z, rfl⟩ : z ∈ Set.range (η[A.X] ▷ A.X).left := by
      rw [Over.whiskerRight_left, Scheme.Pullback.range_map]
      exact ⟨⟨o, e.symm⟩, _, rfl⟩
    refine hz (show (η ▷ A.X ≫ δ).left z ∈ W from ?_)
    rw [left]
    exact Set.mem_of_eq_of_mem (congrArg η[B.X].left
      (Subsingleton.elim (α := Spec (.of K)) ((toUnit (𝟙_ _ ⊗ A.X)).left z) o)) mem
  have : IsDominant ((fst A.X A.X).left ⁻¹ᵁ V).ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact (TopologicalSpace.Opens.isOpen _).dense ⟨(lift η[A.X] η[A.X]).left o,
      show (lift η[A.X] η[A.X] ≫ fst _ _).left o ∈ V by rwa [lift_fst]⟩⟩
  have base := (Over.w δ).trans (Over.w (1 : _ ⟶ B.X)).symm
  refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated B.X.hom base
    ((fst A.X A.X).left ⁻¹ᵁ V).ι
    (w137511 (w675366 (algebraMap K w687479)
      (A.X ⊗ A.X)) (Scheme.Opens.ι _) B.X.hom
      (by rw [Category.assoc, Category.assoc, base]) fun q ⟨Q, hQ⟩ => ?_))
  replace hQ : Q.left = q ≫ _ := hQ
  rw [← Category.assoc, ← Category.assoc, ← hQ]
  have : IsIntegral (w911320 (algebraMap K w687479) ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (pullback (X := Spec (.of w687479)) (w134788 (algebraMap K w687479))
      A.X.hom))
  have : UniversallyClosed (fst (w911320 (algebraMap K w687479)) A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst _ A.X.hom))
  have := w088765 (fst (w911320 (algebraMap K w687479)) A.X).left hW
    (g := ((Q ≫ fst _ _) ▷ A.X ≫ δ).left) (by
      rintro _ ⟨z, rfl⟩
      refine by_contra fun hz => (q ((fst _ A.X).left z)).2 ⟨((Q ≫ fst _ _) ▷ A.X).left z, hz, ?_⟩
      exact (congrArg (·.left z) (whiskerRight_fst (Q ≫ fst A.X A.X) A.X)).trans
        (congrArg (fun f : Spec (.of w687479) ⟶ _ =>
          (fst A.X A.X).left (f ((fst (w911320 (algebraMap K w687479)) A.X).left z))) hQ))
    (congrArg Over.Hom.left (lift_fst (𝟙 _) (Q ≫ snd A.X A.X))) (congrArg Over.Hom.left
      (lift_fst (𝟙 _) (1 : _ ⟶ A.X)))
  rw [← Over.comp_left, ← Over.comp_left, lift_whiskerRight_assoc, lift_whiskerRight_assoc,
    Category.id_comp,
    lift_comp_fst_snd, show lift (Q ≫ fst _ _) 1 = (Q ≫ fst _ _) ≫ lift (𝟙 A.X) 1 by
      simp, Category.assoc, right,
    comp_one] at this
  exact this.trans (congrArg Over.Hom.left (comp_one (M := B.X) Q).symm)

variable {I : Type}

theorem v134199 (c : w874488 A.X I) (c' : w874488 B.X I)
    (h : ∀ (y : I → w687479) (P : w620177 A), c.w375031 P.v036027 y →
      ∃ Q : w620177 B, c'.w375031 Q.v036027 y) :
    ∃ f : A.X ⟶ B.X, ∀ (y : I → w687479) (P : w620177 A) (Q : w620177 B),
      c.w375031 P.v036027 y → c'.w375031 Q.v036027 y →
      P.w361092 ≫ f = Q.w361092 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  let d : w150003 A.X I := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  let d' : w150003 B.X I := ⟨c'.1, c'.2, c'.3, c'.4, c'.5, c'.6, c'.7, c'.8⟩
  choose x hx using fun P : w620177 A => d.w887413 P.v036027
  choose φ hφ using fun P => h _ P (hx P)
  have key {P : w620177 A} {y} (k : d.w511621 P.v036027 y) :
    d'.w511621 (φ P).v036027 y :=
    (w150003.w511621.w690989 d' (hφ P)).2 ((w150003.w511621.w690989 d
      (hx P)).1 k)
  obtain ⟨f, hf⟩ :=
    w521701 (S := Set.univ) d' (Set.image_univ ▸ w675366
    (algebraMap K w687479) A.X)
    (fun P => (φ P.1).w361092) fun P => (hx P.1).elim fun j k => ⟨_, c.ratio j, k.1, fun Q m =>
      key (P := Q.1) (by
      have one : w492717 Q.1.left _ (c.ratio j j) = (1 : w687479) := by
        rw [c.w614925]
        exact (w116313 m _).trans (map_one _)
      exact ⟨j, m, .of_mul_eq_one 1 ((_root_.mul_one _).trans one), fun i =>
        ((congrArg (· * _) one).trans (_root_.one_mul _)).symm⟩)⟩
  exact ⟨f, fun y P Q k k' => (hf ⟨P.w361092, trivial⟩).trans (w150003.w511621.ext d'
    (key k) k')⟩

theorem w297701 (c : w874488 A.X I) (c' : w874488 B.X I)
    (h : ∀ y : I → w687479, (∃ P : w620177 A, c.w375031 P.v036027 y) ↔
      ∃ Q : w620177 B, c'.w375031 Q.v036027 y) {o : I → w687479}
    (zero : c.w375031 (0 : w620177 A).v036027 o) (zero' : c'.w375031
      (0 : w620177 B).v036027 o) : w926949 A B := by
  obtain ⟨f, hf⟩ := v134199 c c' fun y P k => (h y).1 ⟨P, k⟩
  obtain ⟨g, hg⟩ := v134199 c' c fun y P k => (h y).2 ⟨P, k⟩
  have ext {T : Over (Spec (.of K))} [IsReduced T.left] [LocallyOfFiniteType T.hom]
    {C : w440208 K} {u v : T ⟶ C.X}
      (k : ∀ P : w911320 (algebraMap K w687479) ⟶ T, P ≫ u = P ≫ v) : u = v :=
    w309248 (S := Set.univ) (Set.image_univ ▸ w675366
      (algebraMap K w687479) T) fun P _ => k P
  have point {C : w440208 K} (d : w874488 C.X I) (P : w620177 C) :
    ∃ y, d.w375031 P.v036027 y :=
    w150003.w887413 ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩ P.v036027
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  have one : (1 : A.X ⟶ A.X) ≫ f = 1 := ext fun P => by
    rw [← Category.assoc, comp_one, comp_one]
    exact hf o 0 0 zero zero'
  have unit : η[A.X] ≫ f = 1 := by
    rw [← comp_one η[A.X], ← one, ← Category.assoc, comp_one, one_eq_one]
  have mul := w575660 (δ := (μ ≫ f) / (fst _ _ ≫ f * snd _ _ ≫ f))
    (by simp [GrpObj.comp_div, comp_mul, unit, leftUnitor_hom])
    (by simp [GrpObj.comp_div, comp_mul, one, ← Hom.mul_def, ← Category.assoc])
  refine ⟨⟨f, g, ext fun P => ?_, ext fun Q => ?_⟩,
    .mk' (fun P => Additive.ofMul (P.w361092 ≫ f)) fun P Q => ?_,
    fun _ => rfl⟩
  · obtain ⟨y, k⟩ := point c P
    obtain ⟨Q, k'⟩ := (h y).1 ⟨P, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hf y P Q k k')).trans
      (hg y Q P k' k))
  · obtain ⟨y, k⟩ := point c' Q
    obtain ⟨P, k'⟩ := (h y).2 ⟨Q, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (hg y Q P k k')).trans
      (hf y P Q k' k))
  change (P.w361092 * Q.w361092) ≫ f = P.w361092 ≫ f * Q.w361092 ≫ f
  rw [Hom.mul_def, Category.assoc, div_eq_one.1 mul, comp_mul, lift_fst_assoc, lift_snd_assoc]

end w595962

end
