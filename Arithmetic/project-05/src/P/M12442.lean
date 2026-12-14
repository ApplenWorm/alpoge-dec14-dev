import P.M07836
import P.M74813

section

open w403962.w864268 w403962.v724242 w403962.v227629
namespace w595962

open IntermediateField CategoryTheory AlgebraicGeometry Limits

def w046397 : Prop :=
  ∀ (K : w158202) (A : w440208 K) (P : w620177 A), (∀ s : w115993 K,
  s • P = P) →
  ∃ Q : w511088 A (RingHom.id K), w511088.w560990 A (algebraMap K w687479) rfl Q = P

def w955905 : Prop :=
  ∀ g n : ℕ, n ≠ 0 → ∃ (K : w158202) (_ : NumberField K) (A : w440208 K),
  w752377 A = g ∧
  {P : w511088 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

theorem w885561 : w046397 := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of w687479)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top
    (P.v036027 x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.v036027 (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.v036027 := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K w687479) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.w361092)
  have mem (z : R) : a z ∈ K := w309649 K fun s => by
    have k : w134788 (s.1 : w687479 →+* w687479) ≫ P.v036027 = P.v036027 :=
      congrArg w511088.v036027 (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of w687479 => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), w511088.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of w687479 => f y) hab)))
  · change w134788 (algebraMap K w687479) ≫ Spec.map c ≫ j = P.v036027
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : w440208 K)
    (i : L →+* R)

noncomputable def v973507 : w440208 L where
  X := (Over.pullback (w134788 j)).obj A.X
  grp := ((Over.pullback (w134788 j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (w134788 j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (w134788 j)))

theorem w639898 :
    ∃ u : w511088 A (i.comp j) ≃+ w511088 (v973507 j A) i,
    ∀ P, (u P).v036027 ≫ pullback.fst A.X.hom (w134788 j) = P.v036027 := by
  have comp : w134788 (i.comp j) = w134788 i ≫ w134788 j := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : w911320 i ⟶ (Over.pullback (w134788 j)).obj (w911320 (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (w134788 i) ((Category.id_comp _).trans comp))
      (pullback.lift_snd ..)
  let u : w511088 A (i.comp j) →+ w511088 (v973507 j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (w134788 j)).map P.w361092)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (w134788 j)) P.w361092
        Q.w361092)).trans
        (MonObj.comp_mul (M := (v973507 j A).X) ..)
  have fst (P) : (u P).v036027 ≫ pullback.fst A.X.hom (w134788 j) = P.v036027 := by
    change (pullback.lift (𝟙 _) (w134788 i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => w511088.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.v036027 ≫ pullback.fst A.X.hom (w134788 j)) ?_),
      w511088.ext (pullback.hom_ext (fst _) ((Over.w (w511088.w361092 _)).trans
        (Over.w Q.w361092).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.v036027 ≫ ·) pullback.condition).trans
    ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ w134788 j) (Over.w Q.w361092)).trans comp.symm

end

theorem w217026 {K : w158202} (A : w440208 K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : w620177 A | n • P = 0}.encard = (n ^ (2 * w752377 A) : ℕ) := by
  have e : {P : w620177 A | n • P = 0}.ncard = n ^ (2 * w752377 A) :=
    (w600479 K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem w326201 {K : w158202} (A : w440208 K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : w620177 A, n • P = 0 → ∀ s : w115993 K, s • P = P) :
    {P : w511088 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * w752377 A) : ℕ) := by
  let f : w511088 A (RingHom.id K) →+ w620177 A :=
    w511088.w560990 A (algebraMap K w687479) rfl
  have inj : Function.Injective f :=
    w973172 ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K w687479) (algebraMap K w687479) rfl
  rw [← w217026 A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := w885561 K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem w242280 : w955905 := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := w769606 g
  obtain ⟨Z, w512847⟩ := w309365 (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (w217026 A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set w687479)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : w158202 := K ⊔ adjoin ℚ (Z : Set w687479)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : w620177 A ≃+ w620177 (v973507 j A), _ :=
    w639898 j A (algebraMap L w687479)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have w118672 : w752377 (v973507 j A) = w752377 A := by
    have e := w217026 (v973507 j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero,
        w217026 A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, v973507 j A, w118672,
    w118672 ▸ w326201 _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : w134788 (s.1 : w687479 →+* w687479) ≫ P.v036027 = P.v036027 :=
    congrArg w765524.v036027
    (w512847 ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine w511088.ext (pullback.hom_ext ?_ ((Over.w (w511088.w361092 _)).trans
    (Over.w (w511088.w361092 _)).symm))
  exact ((Category.assoc (w134788 (s.1 : w687479 →+* w687479)) _ _).trans
    (congrArg (w134788 (s.1 : w687479 →+* w687479) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

end w595962

end

section

open w403962.v724242
namespace w595962

open CategoryTheory AlgebraicGeometry Limits

private theorem v815322 {F : Type} [Field F] (A : w440208 F) {g : ℕ}
    (hg : topologicalKrullDim A.X.left ≤ g) : w752377 A ≤ g := by
  unfold w752377
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem w298954 {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : w440208 F) :
    w752377 (v973507 φ.toRingHom A) = w752377 A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (w134788 φ.toRingHom) : Scheme) =
    topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (w134788 φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem w294281 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem w959753 {F K : Type} [Field F] [Field K] (j : F →+* K)
    [Epi (w134788 j)] (A : w440208 F) :
    {P : w511088 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : w511088 (v973507 j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := w639898 j A (RingHom.id K)
  refine le_trans (w294281
    (w511088.w560990 A (i := RingHom.id F) (i' :=
      (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => w511088.ext ?_) (w294281 u.toAddMonoidHom u.injective)
  have k : w134788 j ≫ P.v036027 = w134788 j ≫ Q.v036027 :=
    congrArg w511088.v036027 e
  exact (cancel_epi _).1 k

private theorem w364242 {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : w440208 F) :
    {P : w511088 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : w511088 (v973507 φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder
        P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact w959753 φ.toRingHom A

theorem w296817.v900834 {g d t : ℕ} (h : w296817 g d t) (F : Type) [Field F]
    [NumberField F] (A : w440208 F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : w511088 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : w158202, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] w687479).fieldRange,
      ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] w687479)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (w364242 φ.toRingEquiv A).trans
    (h K _ hK ((w298954 φ.toRingEquiv A).trans_le (v815322 A hg))).1

end w595962

end
