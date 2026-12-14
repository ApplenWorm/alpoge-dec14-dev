import P.M67869

section
open w403962.w864268
namespace w403962.w730781

open CategoryTheory AlgebraicGeometry Limits MvPolynomial MonoidalCategory CartesianMonoidalCategory

theorem w235255 {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C] {X S : C}
    {G : Type}
    [AddCommGroup G] (θ : (S ⟶ X) ≃ G) (s : X ⊗ X ⟶ X) (z : 𝟙_ C ⟶ X)
    (hs : ∀ P Q, θ (lift P Q ≫ s) = θ P - θ Q) (hz : θ (toUnit S ≫ z) = 0)
    (e₁ : ∀ f g : X ⟶ X, (∀ P : S ⟶ X, P ≫ f = P ≫ g) → f = g)
    (e₃ : ∀ f g : (X ⊗ X) ⊗ X ⟶ X, (∀ P : S ⟶ (X ⊗ X) ⊗ X, P ≫ f = P ≫ g) → f = g) :
    ∃ g : GrpObj X, ∀ P Q, θ (lift P Q ≫ g.mul) = θ P + θ Q := by
  obtain ⟨n, hn⟩ : ∃ n : X ⟶ X, ∀ P, θ (P ≫ n) = -θ P := ⟨lift (toUnit X ≫ z) (𝟙 X) ≫ s, fun P => by
    rw [comp_lift_assoc, hs, Category.comp_id, comp_toUnit_assoc, hz, zero_sub]⟩
  obtain ⟨m, hm⟩ : ∃ m : X ⊗ X ⟶ X, ∀ P Q, θ (lift P Q ≫ m) = θ P + θ Q :=
    ⟨lift (fst X X) (snd X X ≫ n) ≫ s, fun P Q => by
      rw [comp_lift_assoc, hs, lift_fst, lift_snd_assoc, hn, sub_neg_eq_add]⟩
  have hm' : ∀ P : S ⟶ X ⊗ X, θ (P ≫ m) = θ (P ≫ fst X X) + θ (P ≫ snd X X) := fun P => by
    rw [← hm, lift_comp_fst_snd]
  refine ⟨{ one := z, mul := m, inv := n, one_mul := ?_, mul_one := ?_, mul_assoc := ?_,
            left_inv := ?_, right_inv := ?_ }, hm⟩
  · rw [← Iso.inv_comp_eq_id]
    refine e₁ _ _ fun P => θ.injective ?_
    simp only [← Category.assoc, hm']
    simp [hz]
  · rw [← Iso.inv_comp_eq_id]
    refine e₁ _ _ fun P => θ.injective ?_
    simp only [← Category.assoc, hm']
    simp [hz]
  · refine e₃ _ _ fun P => θ.injective ?_
    simp only [← Category.assoc, hm']
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst, whiskerLeft_snd]
    simp only [← Category.assoc, hm']
    simp [add_assoc]
  · refine e₁ _ _ fun P => θ.injective ?_
    rw [comp_lift_assoc, hm, hn, Category.comp_id, comp_toUnit_assoc, hz, neg_add_cancel]
  · refine e₁ _ _ fun P => θ.injective ?_
    rw [comp_lift_assoc, hm, hn, Category.comp_id, comp_toUnit_assoc, hz, add_neg_cancel]

variable {K : Type} [Field K]

theorem w702852 (T X : Over (Spec (.of K))) [IsIntegral T.left]
    [LocallyOfFiniteType T.hom]
    [IsProper X.hom] [GeometricallyIntegral X.hom] :
    IsIntegral (T ⊗ X).left ∧ LocallyOfFiniteType (T ⊗ X).hom := by
  have := LocallyOfFiniteType.isLocallyNoetherian T.hom
  exact ⟨inferInstanceAs (IsIntegral (pullback T.hom X.hom)),
    inferInstanceAs (LocallyOfFiniteType (pullback.fst T.hom X.hom ≫ T.hom))⟩

section
variable {R : Type} [CommRing R] {Y Y' : Scheme.{0}} {V : Y.Opens} {P : Spec (.of R) ⟶ Y}

theorem w761440 (h : ⊤ ≤ P ⁻¹ᵁ V) :
    ∃ f : Γ(Y, V) →+* R, ∀ s, w331436 P V s = f s :=
  ⟨(P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom, fun _ => dite_eq_left h⟩

theorem w105960 (h : ⊤ ≤ P ⁻¹ᵁ V) (f : Y ⟶ Y') {U : Y'.Opens}
    (k : V ≤ f ⁻¹ᵁ U) (s : Γ(Y', U)) :
    ⊤ ≤ (P ≫ f) ⁻¹ᵁ U ∧ w331436 P V (f.appLE U V k s) = w331436 (P ≫ f) U s := by
  have h' : ⊤ ≤ (P ≫ f) ⁻¹ᵁ U := fun x _ => k (h (Set.mem_univ x))
  refine ⟨h', ?_⟩
  rw [w331436, w331436, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem w143711 {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    w331436 (w894328 e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [w331436, dite_eq_left (show ⊤ ≤ w894328 e ⁻¹ᵁ ⊤ from le_rfl)]
  refine (congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))).trans ?_
  simp

theorem w849256 (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(Y, V)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (w331436 P V s) := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', w331436, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k => by_contra fun u => ?_, fun u q _ m =>
    q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ m u)⟩
  obtain ⟨m, hm, ha⟩ := exists_max_ideal_of_mem_nonunits u
  exact k (x := ⟨m, hm.isPrime⟩) trivial ha

end

theorem w619214 {A Ω J : Type} [CommRing A] [CommRing Ω] {ι : J →
    Type} (e : A →+* Ω)
    {p : MvPolynomial (Σ j, ι j) A} {d : J →₀ ℕ}
    (h : IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) p d) (c : J → Ω)
    (x : (Σ j, ι j) → Ω) :
    eval₂ e (fun s => c s.1 * x s) p = (d.prod fun j n => c j ^ n) * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← h (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum,
    ← Finsupp.prod_finsetSum_index (by simp) (by simp [pow_add])]
  simp only [mul_pow, Finset.prod_mul_distrib, Finsupp.smul_single, smul_eq_mul, mul_one, pow_zero,
    Finsupp.prod_single_index]
  ring

end w403962.w730781

end

section
open w403962.w864268
namespace w403962.w730781

open CategoryTheory AlgebraicGeometry Limits MvPolynomial MonoidalCategory CartesianMonoidalCategory
section
variable {k Ω G ι : Type} [Field k] [Field Ω] {e : k →+* Ω} [AddCommGroup G] {x : G → ι → Ω}
  {X : Over (Spec (.of k))} {c : w150003 X ι} {θ : (w475538 e ⟶ X) ≃ G} (h₁ : ∀ P,
    c.w511621 P.left (x (θ P)))
include h₁

omit [AddCommGroup G] in
theorem w060765 {T : Over (Spec (.of k))} (π : Fin 2 →
    (T ⟶ X)) {l : Fin 2 → ι} {V : T.left.Opens}
    (hV : ∀ j, V ≤ (π j).left ⁻¹ᵁ c.U (l j)) {p : ι → MvPolynomial (Σ _ : Fin 2, ι) k}
      {d : Fin 2 →₀ ℕ}
    (p1 : ∀ i, IsWeightedHomogeneous (fun s : Σ _ : Fin 2, ι => Finsupp.single s.1 1) (p i) d) :
    ∃ t : ι → Γ(T.left, V), ∀ Q : w475538 e ⟶ T, ⊤ ≤ Q.left ⁻¹ᵁ V → ∃ u : Ω, u ≠ 0 ∧ ∀ i,
      eval₂ e (fun s : Σ _ : Fin 2, ι => x (θ (Q ≫ π s.1)) s.2) (p i) = u * w331436 Q.left V
        (t i) := by
  let κ : k →+* Γ(T.left, V) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appLE ⊤ V le_top).hom
  let r : ∀ j, Γ(X.left, c.U (l j)) → Γ(T.left, V) := fun j y =>
    (π j).left.appLE (c.U (l j)) V (hV j) y
  let t : ι → Γ(T.left, V) := fun i =>
    eval₂ κ (fun s : Σ _ : Fin 2, ι => r s.1 (c.t (l s.1) s.2)) (p i)
  refine ⟨t, fun Q hQ => ?_⟩
  obtain ⟨f, hf⟩ := w761440 hQ
  have a := fun j => w105960 hQ (π j).left (hV j)
  have b := fun j => (h₁ (Q ≫ π j)).w667821 c (l j)
  have u := fun j => (b j).1.1 (a j 1).1
  refine ⟨d.prod fun j n => x (θ (Q ≫ π j)) (l j) ^ n,
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (u j).ne_zero, fun i => ?_⟩
  rw [hf, eval₂_comp_left, show f.comp κ = e from RingHom.ext fun y => by
    refine (hf _).symm.trans ((w105960 hQ T.hom le_top _).2.trans ?_)
    rw [Over.w Q]
    exact w143711 _ y, ← w619214 _ (p1 i)]
  congr 1
  funext s
  rw [(b s.1).2 (u s.1) s.2, Function.comp_apply, ← hf, (a s.1 _).2]
  rfl

theorem w879737 {T : Over (Spec (.of k))} (π : Fin 2 → (T ⟶ X))
    (w997294 : w793792 e (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) (P : w475538 e ⟶ T) :
    ∃ (V : T.left.Opens) (s : ι → Γ(T.left, V)), ⊤ ≤ P.left ⁻¹ᵁ V ∧
      ∀ Q : w475538 e ⟶ T, ⊤ ≤ Q.left ⁻¹ᵁ V →
        c.w511621 (θ.symm (θ (Q ≫ π 0) - θ (Q ≫ π 1))).left fun i =>
          w331436 Q.left V (s i) := by
  have w379932 : ∀ (Q : w475538 e ⟶ T) (j : Fin 2),
      ![θ (Q ≫ π 0), θ (Q ≫ π 1)] j = θ (Q ≫ π j) := fun Q j => by fin_cases j <;> rfl
  obtain ⟨p, d, p1, p2, w042049⟩ := w997294 (θ (P ≫ π 0), θ (P ≫ π 1))
  choose l l1 _ using fun j => h₁ (P ≫ π j)
  obtain ⟨V, hV, hP⟩ : ∃ V : T.left.Opens, (∀ j, V ≤ (π j).left ⁻¹ᵁ c.U (l j)) ∧ ⊤ ≤ P.left ⁻¹ᵁ V :=
    ⟨(π 0).left ⁻¹ᵁ c.U (l 0) ⊓ (π 1).left ⁻¹ᵁ c.U (l 1), fun j => by
      fin_cases j
      exacts [inf_le_left, inf_le_right],
      fun y _ => ⟨l1 0 (Set.mem_univ y), l1 1 (Set.mem_univ y)⟩⟩
  obtain ⟨t, ht⟩ := w060765 h₁ π hV p1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 p2
  have hle := T.left.basicOpen_le (t i₀)
  refine ⟨T.left.basicOpen (t i₀), fun i => Scheme.Hom.appLE (𝟙 T.left) V _ hle (t i),
    (w849256 hP _).2 (Ne.isUnit fun z => hi₀ ?_), fun Q hQ => ?_⟩
  · obtain ⟨u, -, hu⟩ := ht P hP
    simp only [w379932, hu, z, mul_zero, Pi.zero_apply]
  · have hQ' : ⊤ ≤ Q.left ⁻¹ᵁ V := fun y hy => hle (hQ hy)
    obtain ⟨u, u0, hu⟩ := ht Q hQ'
    obtain ⟨w, hw⟩ := w042049 (θ (Q ≫ π 0), θ (Q ≫ π 1))
    simp only [w379932, hu] at hw
    have w579066 : w ≠ 0 :=
      fun z => mul_ne_zero u0 ((w849256 hQ' _).1 hQ).ne_zero (by
      simpa [z] using congrFun hw i₀)
    have a := h₁ (θ.symm (θ (Q ≫ π 0) - θ (Q ≫ π 1)))
    rw [Equiv.apply_symm_apply] at a
    refine a.w690989.2 ⟨Units.mk0 (w / u) (div_ne_zero w579066 u0), funext fun i => ?_⟩
    rw [(w105960 hQ (𝟙 _) hle _).2, Category.comp_id]
    have := congrFun hw i
    simp only [Pi.smul_apply, smul_eq_mul, Units.smul_mk0] at this ⊢
    rw [div_mul_eq_mul_div, ← this, mul_div_cancel_left₀ _ u0]

end

end w403962.w730781

end

section
open w403962.w864268
namespace w403962.w730781

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {K Ω : Type} [Field K] [Field Ω] {X T : Over (Spec (.of K))} {e : K →+* Ω}
    {S : Set (w475538 e ⟶ T)}
section
section
variable {R R' : Type} [CommRing R] [CommRing R'] {Y : Scheme.{0}} {U V : Y.Opens}
    {P : Spec (.of R) ⟶ Y}

noncomputable def w571379 (P : Spec (.of R) ⟶ Y) (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) ⟶ .of R :=
  P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom

theorem w116313 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    w331436 P U s = w571379 P h s := dite_eq_left h

theorem w843961 (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    Spec.map (w571379 P h) ≫ hU.fromSpec = P := by
  rw [w571379, Spec.map_comp, Category.assoc,
    hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

theorem w819767 (i : V ≤ U) (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(Y, U)) :
    w331436 P V (Y.presheaf.map (homOfLE i).op s) = w331436 P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := fun x hx => i (h hx)
  rw [w116313 h, w116313 h', w571379, w571379,
    ← P.map_appLE h (homOfLE i).op]
  rfl

theorem w523256 {A : CommRingCat.{0}} {hU : IsAffineOpen U} {y : Y ⟶ Spec A}
    {k : A ⟶ Γ(Y, U)}
    (hk : Spec.map k = hU.fromSpec ≫ y) (h : ⊤ ≤ P ⁻¹ᵁ U) {e : A ⟶ .of R}
    (he : P ≫ y = Spec.map e) : k ≫ w571379 P h = e :=
  Spec.map_injective (by rw [Spec.map_comp, hk, ← Category.assoc, w843961, he])

end

section
variable {Y : Scheme.{0}} {U : Y.Opens} {P : Spec (.of Ω) ⟶ Y} {M : Set (Spec (.of Ω) ⟶ Y)}

theorem w059479 : ⊤ ≤ P ⁻¹ᵁ U ↔ P default ∈ U :=
  ⟨fun h => h (Set.mem_univ _), fun h x _ => by rwa [Subsingleton.elim x default]⟩

theorem w474840 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ w331436 P U s ≠ 0 := by
  have e := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq] at e
  rw [← e, w331436, dite_eq_left h]
  refine ⟨fun a z => ?_, fun a => ?_⟩
  · rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1] at z
    rw [z, Scheme.basicOpen_zero] at a
    exact a (Set.mem_univ default)
  · exact (Scheme.basicOpen_of_isUnit _ ((isUnit_map_iff
      (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv _).1 (IsUnit.mk0 _ a))).ge

theorem w384300 [IsReduced Y] (hM : w070743 M) {s : Γ(Y, U)}
    (h : ∀ Q ∈ M, ⊤ ≤ Q ⁻¹ᵁ U → w331436 Q U s = 0) : s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨Q, a, b⟩ := hM Set.univ (Y.basicOpen s) isClosed_univ (Y.basicOpen s).2
    (by simpa using (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have c : ⊤ ≤ Q ⁻¹ᵁ Y.basicOpen s := w059479.2 (b ⟨_, rfl⟩).2
  have d : ⊤ ≤ Q ⁻¹ᵁ U := fun x hx => Y.basicOpen_le s (c hx)
  exact (w474840 d s).1 c (h Q a d)

theorem w137511 [IsReduced Y] (hM : w070743 M) {W Z B : Scheme.{0}}
    (i : W ⟶ Y) [IsOpenImmersion i]
    (z : Z ⟶ B) [IsSeparated z] {f g : W ⟶ Z} (e : f ≫ z = g ≫ z)
    (h : ∀ q : Spec (.of Ω) ⟶ W, q ≫ i ∈ M → q ≫ f = q ≫ g) : f = g := by
  have := isReduced_of_isOpenImmersion i
  suffices IsDominant (equalizer.ι f g) from
    ext_of_isDominant_of_isSeparated z e (equalizer.ι f g) (equalizer.condition _ _)
  refine ⟨dense_iff_inter_open.2 fun O hO ⟨x, hx⟩ => ?_⟩
  obtain ⟨Q, a, b⟩ := hM Set.univ (i '' O) isClosed_univ (i.isOpenEmbedding.isOpenMap O hO)
    ⟨_, trivial, x, hx, rfl⟩
  have r : Set.range Q ⊆ Set.range i := fun y hy => Set.image_subset_range _ _ (b hy).2
  have l := IsOpenImmersion.lift_fac i Q r
  obtain ⟨y, hy, e'⟩ := (b ⟨default, rfl⟩).2
  refine ⟨y, hy, equalizer.lift _ (h _ (l.symm ▸ a)) default, i.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, equalizer.lift_ι_assoc, l, e']

theorem w266234 [IsReduced Y] (hM : w070743 M) {I : Type} {A : I →
    Scheme.{0}} (i : ∀ a, A a ⟶ Y)
    [∀ a, IsOpenImmersion (i a)] (hi : ∀ Q ∈ M, ∃ a, Q default ∈ Set.range (i a))
    {Z B : Scheme.{0}} (z : Z ⟶ B) [IsSeparated z] {y : Y ⟶ B} (g : ∀ a, A a ⟶ Z)
    (e : ∀ a, g a ≫ z = i a ≫ y)
    (h : ∀ Q ∈ M, ∀ a b q q', q ≫ i a = Q → q' ≫ i b = Q → q ≫ g a = q' ≫ g b) :
    ∃ f : Y ⟶ Z, f ≫ z = y ∧ ∀ a, i a ≫ f = g a := by
  let 𝒰 : Y.OpenCover :=
    { I₀ := I, X := A, f := i
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => by_contra fun n => ?_, inferInstance⟩
        obtain ⟨Q, a, b⟩ := hM (⋃ a, Set.range (i a))ᶜ Set.univ
          (isOpen_iUnion fun a => (i a).isOpenEmbedding.isOpen_range).isClosed_compl isOpen_univ
          ⟨x, fun m => n (Set.mem_iUnion.1 m), trivial⟩
        exact (b ⟨default, rfl⟩).1 (Set.mem_iUnion.2 (hi Q a)) }
  have co : ∀ a b, pullback.fst (i a) (i b) ≫ g a = pullback.snd _ _ ≫ g b := fun a b => by
    refine w137511 hM (pullback.fst (i a) (i b) ≫ i a) z ?_ fun q hq => ?_
    · rw [Category.assoc, Category.assoc, e, e, pullback.condition_assoc]
    · rw [← Category.assoc, ← Category.assoc]
      exact h _ hq a b _ _ (Category.assoc ..) (by rw [Category.assoc, pullback.condition])
  have k : ∀ a, i a ≫ 𝒰.glueMorphisms g co = g a := 𝒰.ι_glueMorphisms g co
  exact ⟨_, 𝒰.hom_ext _ _ fun a =>
    (Category.assoc ..).symm.trans ((congrArg (· ≫ z) (k a)).trans (e a)), k⟩

end

theorem w613250 [IsReduced T.left] {ι : Type} (c : w150003 X ι)
    (hS : w070743 ((·.left) '' S)) (φ : S → (w475538 e ⟶ X)) (P : S) {V : T.left.Opens}
    {s : ι → Γ(T.left, V)} (h₁ : ⊤ ≤ P.1.left ⁻¹ᵁ V)
    (h₂ : ∀ Q : S, ⊤ ≤ Q.1.left ⁻¹ᵁ V → c.w511621 (φ Q).left fun i =>
      w331436 Q.1.left V (s i)) :
    ∃ (W : T.left.Opens) (hW : IsAffineOpen W) (g : Spec Γ(T.left, W) ⟶ X.left),
      ⊤ ≤ P.1.left ⁻¹ᵁ W ∧ g ≫ X.hom = hW.fromSpec ≫ T.hom ∧
      ∀ (Q : S) q, q ≫ hW.fromSpec = Q.1.left → q ≫ g = (φ Q).left := by
  obtain ⟨j, -, hj, -⟩ := h₂ P h₁
  obtain ⟨W, hW, w247127, w187560⟩ := exists_isAffineOpen_mem_and_subset
    (w059479.1 ((w474840 h₁ (s j)).2 hj.ne_zero))
  have w693508 : W ≤ T.left.basicOpen (s j) := w187560
  have w850106 : W ≤ V := w693508.trans (T.left.basicOpen_le _)
  let s' : ι → Γ(T.left, W) := fun i => T.left.presheaf.map (homOfLE w850106).op (s i)
  obtain ⟨u, hu⟩ : IsUnit (s' j) := by
    have := (T.left.toRingedSpace.isUnit_res_basicOpen (s j)).map
      (T.left.presheaf.map (homOfLE w693508).op).hom
    exact (congrArg (fun f => IsUnit (f.hom (s j))) (T.left.presheaf.map_comp
      (homOfLE (T.left.basicOpen_le (s j))).op (homOfLE w693508).op)).mpr this
  let w500368 := Spec.preimage (hW.fromSpec ≫ T.hom)
  let w044747 := Spec.preimage ((c.w255389 j).fromSpec ≫ X.hom)
  have inj : ∀ {a a' : Γ(T.left, W)}, (∀ (Q : S) (h : ⊤ ≤ Q.1.left ⁻¹ᵁ W),
      w571379 Q.1.left h a = w571379 Q.1.left h a') → a = a' := fun H =>
    sub_eq_zero.1 (w384300 hS (by
      rintro _ ⟨Q, a, rfl⟩ h
      rw [w116313 h, map_sub, H ⟨Q, a⟩ h, sub_self]))
  have ch : ∀ (Q : S) (h : ⊤ ≤ Q.1.left ⁻¹ᵁ W), ⊤ ≤ (φ Q).left ⁻¹ᵁ c.U j ∧
      ∀ i, w571379 Q.1.left h (s' i * u⁻¹.1) = w331436 (φ Q).left (c.U j)
        (c.t j i) := fun Q h => by
    have a := (h₂ Q fun x hx => w850106 (h hx)).w667821 c j
    simp only [← w819767 w850106 h, w116313 h] at a
    have b : IsUnit (w571379 Q.1.left h (s' j)) := hu ▸ u.isUnit.map _
    refine ⟨a.1.2 b, fun i => ?_⟩
    rw [map_mul, a.2 b i, mul_right_comm, ← map_mul, show T.left.presheaf.map _ (s j) = u.1 from
      hu.symm, u.mul_inv, map_one, one_mul]
  choose p hp using c.gen j
  have key : ∀ (Q : S) (h : ⊤ ≤ Q.1.left ⁻¹ᵁ W) b,
      w571379 Q.1.left h (eval₂ w500368.hom (fun i =>
        s' i * u⁻¹.1) (p b)) = w571379 _ (ch Q h).1 b :=
    fun Q h b => by
      rw [← w116313 (ch Q h).1, hp b Ω e (φ Q) (ch Q h).1, eval₂_comp_left,
        ← CommRingCat.hom_comp,
        w523256 (Spec.map_preimage _) h (Over.w Q.1)]
      exact congrArg (fun x => eval₂ e x (p b)) (funext (ch Q h).2)
  let ψ : Γ(X.left, c.U j) ⟶ Γ(T.left, W) := CommRingCat.ofHom
    { toFun := fun b => eval₂ w500368.hom (fun i => s' i * u⁻¹.1) (p b)
      map_one' := inj fun Q h => by rw [key, map_one, map_one]
      map_zero' := inj fun Q h => by rw [key, map_zero, map_zero]
      map_mul' := fun a b => inj fun Q h => by rw [map_mul, key, key, key, map_mul]
      map_add' := fun a b => inj fun Q h => by rw [map_add, key, key, key, map_add] }
  have w415429 : ∀ (Q : S) h, ψ ≫ w571379 Q.1.left h = w571379 _ (ch Q h).1 :=
    fun Q h =>
    CommRingCat.hom_ext (RingHom.ext (key Q h))
  refine ⟨W, hW, Spec.map ψ ≫ (c.w255389 j).fromSpec, w059479.2 w247127, ?_, fun Q q e' =>
    ?_⟩
  · have : w044747 ≫ ψ = w500368 := CommRingCat.hom_ext (RingHom.ext fun a => inj fun Q h => by
      have : (w044747 ≫ ψ) ≫ w571379 Q.1.left h = w500368 ≫ w571379 Q.1.left h := by
        rw [Category.assoc, w415429, w523256 (Spec.map_preimage _) h (Over.w Q.1),
          w523256 (Spec.map_preimage _) _ (Over.w (φ Q))]
      exact congrArg (fun f => f.hom a) this)
    rw [Category.assoc, ← Spec.map_preimage ((c.w255389 j).fromSpec ≫ X.hom), ← Spec.map_comp, this,
      Spec.map_preimage]
  · have h : ⊤ ≤ Q.1.left ⁻¹ᵁ W := fun x _ => by
      rw [← e']
      exact hW.range_fromSpec.le ⟨_, rfl⟩
    rw [(cancel_mono hW.fromSpec).1 (e'.trans (w843961 hW h).symm),
      ← Spec.map_comp_assoc, w415429, w843961]

end

theorem w309248 [IsReduced T.left] [IsSeparated X.hom] (hS : w070743 ((·.left) '' S))
    {f g : T ⟶ X}
    (h : ∀ P ∈ S, P ≫ f = P ≫ g) : f = g := by
  refine Over.OverMorphism.ext (w137511 hS (𝟙 _) X.hom
    ((Over.w f).trans (Over.w g).symm) ?_)
  rintro q ⟨P, a, e⟩
  rw [Category.comp_id] at e
  rw [← e]
  exact congrArg (·.left) (h P a)

theorem w521701 [IsReduced T.left] [IsSeparated X.hom] {ι : Type}
    (c : w150003 X ι)
    (hS : w070743 ((·.left) '' S)) (φ : S → (w475538 e ⟶ X))
    (h : ∀ P : S, ∃ (V : T.left.Opens) (s : ι → Γ(T.left, V)), ⊤ ≤ P.1.left ⁻¹ᵁ V ∧
      ∀ Q : S, ⊤ ≤ Q.1.left ⁻¹ᵁ V → c.w511621 (φ Q).left fun i => w331436 Q.1.left V (s i)) :
    ∃ f : T ⟶ X, ∀ P : S, P.1 ≫ f = φ P := by
  choose V s h₁ h₂ using h
  choose W hW g g₁ g₂ g₃ using fun P => w613250 c hS φ P (h₁ P) (h₂ P)
  have c₁ : ∀ Q : Spec (.of Ω) ⟶ T.left, Q ∈ (·.left) '' S → ∃ a,
    Q default ∈ Set.range (hW a).fromSpec := by
    rintro _ ⟨Q, a, rfl⟩
    exact ⟨⟨Q, a⟩, (hW ⟨Q, a⟩).range_fromSpec.ge (g₁ ⟨Q, a⟩ (Set.mem_univ _))⟩
  have c₂ : ∀ Q : Spec (.of Ω) ⟶ T.left, Q ∈ (·.left) '' S → ∀ a b q q', q ≫ (hW a).fromSpec = Q →
    q' ≫ (hW b).fromSpec = Q →
      q ≫ g a = q' ≫ g b := by
    rintro _ ⟨Q, a, rfl⟩ x y q q' b b'
    exact (g₃ x ⟨Q, a⟩ q b).trans (g₃ y ⟨Q, a⟩ q' b').symm
  obtain ⟨f, f₁, f₂⟩ :=
    w266234 hS (A := fun P => Spec Γ(T.left, W P)) (fun P => (hW P).fromSpec) c₁
    X.hom g g₂ c₂
  refine ⟨Over.homMk f f₁, fun P => Over.OverMorphism.ext ?_⟩
  have e₁ := w843961 (hW P) (g₁ P)
  have e₂ := g₃ P P _ e₁
  rw [← f₂ P, ← Category.assoc, e₁] at e₂
  rw [Over.comp_left]
  exact e₂

end w403962.w730781

end
