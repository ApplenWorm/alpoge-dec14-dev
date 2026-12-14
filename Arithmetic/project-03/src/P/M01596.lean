import P.M11002

namespace w595962

open w807688 CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : w870640} {A : w589644 K} {ι : Type} {c : w874488 A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

open MonObj in
theorem w543897 {C D : Type*} [Category* C] [Category* D] [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {H : C} {B : D} [GrpObj B] (e : B ≅ F.obj H)
    (P : C → Prop) (unit : P (𝟙_ C)) (self : P H) (tensor : ∀ X Y, P X → P Y → P (X ⊗ Y))
    (inj : ∀ T, P T → ∀ a b : T ⟶ H, F.map a = F.map b → a = b) {u : 𝟙_ C ⟶ H} (hu : F.map u ≫ e.inv = 1)
    {d : H ⊗ H ⟶ H} (hd : F.map d ≫ e.inv = (F.map (fst H H) ≫ e.inv) / (F.map (snd H H) ≫ e.inv)) :
    ∃ _ : GrpObj H, Nonempty (Grp.mk B ≅ F.mapGrp.obj (Grp.mk H)) := by
  let φ {T : C} (a : T ⟶ H) : F.obj T ⟶ B := F.map a ≫ e.inv
  have comp {S T : C} (s : S ⟶ T) (a : T ⟶ H) : φ (s ≫ a) = F.map s ≫ φ a := by simp [φ]
  have ext {T : C} (hT : P T) {a b : T ⟶ H} (h : φ a = φ b) : a = b := inj T hT a b ((cancel_mono e.inv).1 h)
  have one {T : C} (s : T ⟶ 𝟙_ C) : φ (s ≫ u) = 1 := by rw [comp, show φ u = 1 from hu, MonObj.comp_one]
  have div {T : C} (a b : T ⟶ H) : φ (lift a b ≫ d) = φ a / φ b := by
    rw [comp, show φ d = φ (fst H H) / φ (snd H H) from hd, GrpObj.comp_div, ← comp, ← comp, lift_fst, lift_snd]
  let i : H ⟶ H := lift (toUnit H ≫ u) (𝟙 H) ≫ d
  have inv {T : C} (a : T ⟶ H) : φ (a ≫ i) = (φ a)⁻¹ := by
    rw [← Category.assoc, comp_lift, div, ← Category.assoc, one, Category.comp_id, one_div]
  let m : H ⊗ H ⟶ H := lift (fst H H) (snd H H ≫ i) ≫ d
  have mul {T : C} (a b : T ⟶ H) : φ (lift a b ≫ m) = φ a * φ b := by
    rw [← Category.assoc, comp_lift, div, lift_fst, lift_snd_assoc, inv, div_inv_eq_mul]
  have mul' {T : C} (s : T ⟶ H ⊗ H) : φ (s ≫ m) = φ (s ≫ fst H H) * φ (s ≫ snd H H) := by
    rw [← mul, lift_comp_fst_snd]
  let grp : GrpObj H :=
    { one := u
      mul := m
      inv := i
      one_mul := ext (tensor _ _ unit self) (by
        rw [mul', whiskerRight_fst, one, _root_.one_mul, whiskerRight_snd, leftUnitor_hom])
      mul_one := ext (tensor _ _ self unit) (by
        rw [mul', whiskerLeft_snd, one, _root_.mul_one, whiskerLeft_fst, rightUnitor_hom])
      mul_assoc := ext (tensor _ _ (tensor _ _ self self) self) (by
        rw [mul', whiskerRight_fst, mul', whiskerRight_snd, ← Category.assoc, mul', Category.assoc, Category.assoc,
          whiskerLeft_fst, whiskerLeft_snd, ← Category.assoc _ (snd _ _), mul', _root_.mul_assoc]
        simp)
      left_inv := ext self (by rw [mul, one, ← Category.id_comp i, inv, inv_mul_cancel])
      right_inv := ext self (by rw [mul, one, ← Category.id_comp i, inv, mul_inv_cancel]) }
  refine ⟨grp, ⟨Grp.mkIso e ?_ ?_⟩⟩
  · change η[B] ≫ e.hom = Functor.LaxMonoidal.ε F ≫ F.map u
    rw [(Iso.comp_inv_eq e).1 hu, Hom.one_def, Category.assoc, ← Category.assoc (Functor.LaxMonoidal.ε F),
      toUnit_unique (_ ≫ toUnit _) (𝟙 _), Category.id_comp]
  · change μ[B] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ F H H ≫ F.map m
    have := mul' (𝟙 _)
    simp only [Category.id_comp] at this
    rw [(Iso.comp_inv_eq e).1 this, ← Category.assoc, ← Category.assoc, MonObj.comp_mul]
    simp [φ, MonObj.mul_eq_mul]

theorem w000937 {S W : Scheme} {X Y : Over S} [IsSeparated Y.hom] {f g : X ⟶ Y}
    (t : W ⟶ X.left) [IsSchemeTheoreticallyDominant t] (h : t ≫ f.left = t ≫ g.left) : f = g := by
  let t' : Over.mk (t ≫ X.hom) ⟶ X := Over.homMk t
  have e : (equalizer.lift t' (Over.OverMorphism.ext h)).left ≫ (equalizer.ι f g).left = t := by
    rw [← Over.comp_left, equalizer.lift_ι]
    rfl
  have le : (equalizer.ι f g).left.ker ≤ (𝟙 X.left : X.left ⟶ X.left).ker := by
    rw [Scheme.Hom.ker_eq_bot (𝟙 X.left), ← t.ker_eq_bot, ← e]
    exact Scheme.Hom.le_ker_comp _ _
  have s := IsClosedImmersion.lift_fac _ _ le
  ext1
  rw [← Category.id_comp f.left, ← Category.id_comp g.left, ← s, Category.assoc, Category.assoc, ← Over.comp_left,
    ← Over.comp_left, equalizer.condition]

theorem w483755 (O : ValuationSubring K) :
    IsSchemeTheoreticallyDominant (w756521 O.subtype) := by
  have : IsDominant (w756521 O.subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical O.subtype).2
      (((RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective).trans_le bot_le)⟩
  exact .of_isDominant _

open MonObj in
theorem w475692.v066753 (h : w475692 c G j) :
    ∃ u : 𝟙_ (Over (Spec (.of O))) ⟶ G, w756521 O.subtype ≫ u.left = η[A.X].left ≫ j := by
  have := h.proper
  have ex : ValuativeCriterion.Existence G.hom :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed G.hom) :
      (ValuativeCriterion.Existence ⊓ @QuasiCompact : MorphismProperty Scheme) G.hom).1
  have w : (η[A.X].left ≫ j) ≫ G.hom = w756521 O.subtype ≫ 𝟙 _ := by
    rw [Category.assoc, h.w630204.w, Over.w_assoc]
    simp
  obtain ⟨⟨l, l₁, l₂⟩⟩ := (ex { R := O, K := K, i₁ := η[A.X].left ≫ j, i₂ := 𝟙 _, commSq := ⟨w⟩ }).exists_lift
  exact ⟨Over.homMk l l₂, l₁⟩

open MonObj in
theorem w475692.w938156 [IsDiscreteValuationRing O] (h : w475692 c G j) {d : G ⊗ G ⟶ G}
    (hd : w238733 j d) : ∃ _ : GrpObj G,
      Nonempty (Grp.mk A.X ≅ (Over.pullback (w756521 O.subtype)).mapGrp.obj (Grp.mk G)) := by
  have := h.proper
  have := w483755 O
  let e : A.X ≅ (Over.pullback (w756521 O.subtype)).obj G :=
    Over.isoMk h.w630204.isoPullback h.w630204.isoPullback_hom_snd
  have fac {T : Over (Spec (.of O))} (a : T ⟶ G) : ((Over.pullback (w756521 O.subtype)).map a ≫ e.inv).left ≫ j =
      pullback.fst T.hom (w756521 O.subtype) ≫ a.left := by
    simp [e, pullback.lift_fst]
  have ext {T : Over (Spec (.of K))} {P Q : T ⟶ A.X} (k : P.left ≫ j = Q.left ≫ j) : P = Q :=
    Over.OverMorphism.ext (h.w630204.hom_ext k (P.w.trans Q.w.symm))
  obtain ⟨u, hu⟩ := h.v066753
  refine w543897 _ e (fun T => Flat T.hom) (inferInstanceAs (Flat (𝟙 _))) h.flat
    (fun X Y _ _ => inferInstanceAs (Flat (pullback.fst X.hom Y.hom ≫ X.hom))) (fun T _ a b k => ?_)
    (u := u) (ext ?_) (d := d) (ext ?_)
  · refine w000937 (pullback.fst T.hom (w756521 O.subtype)) ?_
    rw [← fac, ← fac, k]
  · rw [fac, Hom.one_def, Over.comp_left, Category.assoc, ← hu, Over.toUnit_left, ← Category.assoc]
    exact congrArg (· ≫ u.left) ((Category.comp_id _).symm.trans pullback.condition)
  · rw [fac]
    exact hd (T := (Over.pullback (w756521 O.subtype)).obj (G ⊗ G)) _ _
      (pullback.fst (G ⊗ G).hom (w756521 O.subtype)) (fac (fst G G)).symm (fac (snd G G)).symm

end w595962
