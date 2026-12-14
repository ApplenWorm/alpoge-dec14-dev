import P.M64048

noncomputable section
namespace w439130.v240138.w533925
open CategoryTheory AlgebraicGeometry w285463

section
variable {A B F Γ₀ : Type} [CommRing A] [CommRing B] [Field F] [LinearOrderedCommGroupWithZero Γ₀]

def v903378 {p : Prop} (φ : p → A →+* F) (v : Valuation F Γ₀) : Ideal A where
  carrier := {a | ∀ h, (∀ b, v (φ h b) ≤ 1) → v (φ h a) < 1}
  add_mem' ha hb h H := by rw [map_add]; exact v.map_add_lt (ha h H) (hb h H)
  zero_mem' h _ := by simp
  smul_mem' c a ha h H := by
    rw [smul_eq_mul, map_mul, map_mul]; exact (mul_le_of_le_one_left' (H c)).trans_lt (ha h H)

theorem w148108 {p : Prop} {φ : p → A →+* F} {v : Valuation F Γ₀} (h : p) {a : A} :
    a ∈ v903378 φ v ↔ (∀ b, v (φ h b) ≤ 1) → v (φ h a) < 1 := ⟨fun H => H h, fun H _ => H⟩

theorem w999316 [Algebra A B] (f : A) [IsLocalization.Away f B] {p q : Prop} (hp : p) (hq : q) (φ : p → A →+* F)
    (ψ : q → B →+* F) (e : ∀ a, ψ hq (algebraMap A B a) = φ hp a) (v : Valuation F Γ₀) :
    (v903378 φ v).map (algebraMap A B) = v903378 ψ v := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a ha => (w148108 hq).2 fun H => ?_) fun b hb => ?_
  · rw [e]; exact (w148108 hp).1 ha fun c => e c ▸ H _
  by_cases hf : f ∈ v903378 φ v
  · exact (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) (IsLocalization.Away.algebraMap_isUnit f)).ge
      trivial
  rw [w148108 hp, Classical.not_imp, not_lt] at hf
  have one : v (φ hp f) = 1 := le_antisymm (hf.1 f) hf.2
  have key : ∀ c : B, ∃ (n : ℕ) (a : A), c * algebraMap A B f ^ n = algebraMap A B a ∧ v (ψ hq c) = v (φ hp a) := by
    intro c
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj f c
    refine ⟨n, a, h, ?_⟩
    rw [← e, ← h, map_mul, map_pow, e, map_mul, map_pow, one, one_pow, mul_one]
  obtain ⟨n, a, h, h'⟩ := key b
  have : a ∈ v903378 φ v := (w148108 hp).2 fun _ => h' ▸ (w148108 hq).1 hb fun c => by
    obtain ⟨_, a', -, e'⟩ := key c
    exact e' ▸ hf.1 a'
  exact (Ideal.mul_unit_mem_iff_mem _ ((IsLocalization.Away.algebraMap_isUnit f).pow n)).1
    (h ▸ Ideal.mem_map_of_mem _ this)

end

variable {X : Scheme.{0}} [IsIntegral X]

def v979759 {F Γ₀ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (ι : X.functionField →+* F)
    (v : Valuation F Γ₀) : X.IdealSheafData where
  ideal U := v903378 (fun h : genericPoint X ∈ U.1 => ι.comp (X.presheaf.germ U.1 _ h).hom) v
  map_ideal_basicOpen U f := by
    by_cases h : genericPoint X ∈ X.basicOpen f
    · have := U.2.isLocalization_basicOpen f
      exact w999316 (B := Γ(X, X.basicOpen f)) f (X.basicOpen_le f h) h _ _
        (fun a => congrArg ι (X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le f)) _ h a)) v
    · have e : X.basicOpen f = ⊥ := eq_bot_iff.2 fun z hz => (h (v861911.w592527.w548287 hz)).elim
      have : Subsingleton Γ(X, X.basicOpen f) := by rw [e]; infer_instance
      exact Subsingleton.elim (α := Ideal Γ(X, X.basicOpen f)) _ _

theorem v863220 (I : X.IdealSheafData) {U U' : X.affineOpens} (h : genericPoint X ∈ U.1) (h' : genericPoint X ∈ U'.1)
    {a : Γ(X, U.1)} {a' : Γ(X, U'.1)} (e : I.ideal U = Ideal.span {a}) (e' : I.ideal U' = Ideal.span {a'}) {y : X}
    (hy : y ∈ U.1) (hy' : y ∈ U'.1) :
    (X.presheaf.germ U.1 _ h a : X.functionField) / X.presheaf.germ U'.1 _ h' a' ∈ w461946 y := by
  obtain ⟨_, ⟨W, hW, rfl⟩, m, le⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ ((U.1 ⊓ U'.1 :) : Set X)
    from ⟨hy, hy'⟩) (U.1 ⊓ U'.1).2
  have l : (⟨W, hW⟩ : X.affineOpens) ≤ U := fun z hz => (le hz).1
  have l' : (⟨W, hW⟩ : X.affineOpens) ≤ U' := fun z hz => (le hz).2
  have s := (I.map_ideal l).trans (I.map_ideal l').symm
  rw [e, e', Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at s
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (s.le (Ideal.mem_span_singleton_self _))
  have g : genericPoint X ∈ W := v861911.w592527.w548287 m
  have : X.presheaf.germ W _ g u * X.presheaf.germ U'.1 _ h' a' = X.presheaf.germ U.1 _ h a := by
    rw [← X.presheaf.germ_res_apply (homOfLE (l : W ≤ U.1)) _ g,
      ← X.presheaf.germ_res_apply (homOfLE (l' : W ≤ U'.1)) _ g, ← map_mul]
    exact congrArg _ hu
  rw [← this]
  by_cases z : (X.presheaf.germ U'.1 _ h' a' : X.functionField) = 0
  · rw [z, div_zero]; exact zero_mem _
  · rw [mul_div_cancel_right₀ _ z]
    exact ⟨_, v861911.w592527.w663342 m g u⟩

theorem w261997 (I : X.IdealSheafData) {U U' : X.affineOpens} (h : genericPoint X ∈ U.1) (h' : genericPoint X ∈ U'.1)
    {a : Γ(X, U.1)} {a' : Γ(X, U'.1)} (e : I.ideal U = Ideal.span {a}) (e' : I.ideal U' = Ideal.span {a'}) {y : X}
    (hy : y ∈ U.1) (hy' : y ∈ U'.1) (n : a ≠ 0) (n' : a' ≠ 0) :
    w784698 y ((X.presheaf.germ U.1 _ h a : X.functionField) / X.presheaf.germ U'.1 _ h' a') :=
  ⟨div_ne_zero ((map_ne_zero_iff _ (germ_injective_of_isIntegral X _ h)).2 n)
    ((map_ne_zero_iff _ (germ_injective_of_isIntegral X _ h')).2 n'), v863220 I h h' e e' hy hy',
    by rw [inv_div]; exact v863220 I h' h e' e hy' hy⟩

theorem v688444 (I : X.IdealSheafData) {U : X.affineOpens} (h : genericPoint X ∈ U.1) {a : Γ(X, U.1)}
    (e : I.ideal U = Ideal.span {a}) {y : X} (hy : y ∈ U.1) :
    y ∈ Set.range I.subschemeι ↔ ¬ w784698 y (X.presheaf.germ U.1 _ h a) := by
  rw [(((v296206.w519636 v861911.w652370 w049560).w546907 X).2.2 U h a y hy).2, I.range_subschemeι, SetLike.mem_coe,
    Scheme.IdealSheafData.mem_support_iff_of_mem hy, e, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
  rfl

omit [IsIntegral X] in
theorem v508129 {T : Scheme.{0}} (π : X ⟶ T) (I : X.IdealSheafData) (H : ∀ y : X, ∃ (U : X.affineOpens)
    (V : T.affineOpens) (e : U.1 ≤ π ⁻¹ᵁ V.1), y ∈ U.1 ∧
      ((Ideal.Quotient.mk (I.ideal U)).comp (π.appLE V.1 U.1 e).hom).Etale) : Etale (I.subschemeι ≫ π) := by
  choose U V e m H using H
  have : IsZariskiLocalAtSource @Etale.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (P := @Etale.{0}) (Scheme.Cover.mkOfCovers X
    (fun y => Spec (I.subschemeCover.X (U y))) (fun y => I.subschemeCover.f (U y)) (fun z => ?_)
      (fun y => I.subschemeCover.map_prop (U y))) fun y => ?_
  · exact ⟨I.subschemeι z, (I.opensRange_subschemeCover_map (U _)).ge (m _)⟩
  · change Etale (I.subschemeCover.f (U y) ≫ I.subschemeι ≫ π)
    have : Etale (Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (I.ideal (U y))).comp
      (π.appLE (V y).1 (U y).1 (e y)).hom))) := (HasRingHomProperty.Spec_iff (P := @Etale)).2 (H y)
    have e' : I.subschemeCover.f (U y) ≫ I.subschemeι ≫ π = Spec.map (CommRingCat.ofHom
      ((Ideal.Quotient.mk (I.ideal (U y))).comp (π.appLE (V y).1 (U y).1 (e y)).hom)) ≫ (V y).2.fromSpec := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
        (V y).2.SpecMap_appLE_fromSpec π (U y).2, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ π) ((I.subschemeCover_map_subschemeι _).trans (I.glueDataObjι_ι _))
    rw [e']
    exact @Etale.etale_comp _ _ _ _ _ this (have := (V y).2.isOpenImmersion_fromSpec; inferInstance)

end w439130.v240138.w533925
