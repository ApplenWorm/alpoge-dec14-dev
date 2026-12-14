import P.M83720
import P.M62269
import P.M94952
import P.M96191

namespace w595962

open w807688 IntermediateField CategoryTheory AlgebraicGeometry Limits

def w046397 : Prop := ∀ (K : w870640) (A : w589644 K) (P : w207321 A), (∀ s : v419327 K, s • P = P) →
  ∃ Q : w300491 A (RingHom.id K), w300491.map A (algebraMap K w340002) rfl Q = P

def w955905 : Prop := ∀ g n : ℕ, n ≠ 0 → ∃ (K : w870640) (_ : NumberField K) (A : w589644 K), dim A = g ∧
  {P : w300491 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

def w215820 : Prop := ∀ g ≠ 0, ∀ t, ∃ d, ¬ w296817 g d t

theorem w885561 : w046397 := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of w340002)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top (P.v207258 x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.v207258 (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.v207258 := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K w340002) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.hom)
  have mem (z : R) : a z ∈ K := w217432.w759631.w985020 K fun s => by
    have k : w756521 (s.1 : w340002 →+* w340002) ≫ P.v207258 = P.v207258 := congrArg w300491.v207258 (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of w340002 => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), w300491.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of w340002 => f y) hab)))
  · change w756521 (algebraMap K w340002) ≫ Spec.map c ≫ j = P.v207258
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : w589644 K) (i : L →+* R)

noncomputable def v973507 : w589644 L where
  X := (Over.pullback (w756521 j)).obj A.X
  grp := ((Over.pullback (w756521 j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (w756521 j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (w756521 j)))

theorem w639898 : ∃ u : w300491 A (i.comp j) ≃+ w300491 (v973507 j A) i,
    ∀ P, (u P).v207258 ≫ pullback.fst A.X.hom (w756521 j) = P.v207258 := by
  have comp : w756521 (i.comp j) = w756521 i ≫ w756521 j := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : spec i ⟶ (Over.pullback (w756521 j)).obj (spec (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (w756521 i) ((Category.id_comp _).trans comp)) (pullback.lift_snd ..)
  let u : w300491 A (i.comp j) →+ w300491 (v973507 j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (w756521 j)).map P.hom)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (w756521 j)) P.hom Q.hom)).trans
        (MonObj.comp_mul (M := (v973507 j A).X) ..)
  have fst (P) : (u P).v207258 ≫ pullback.fst A.X.hom (w756521 j) = P.v207258 := by
    change (pullback.lift (𝟙 _) (w756521 i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => w300491.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.v207258 ≫ pullback.fst A.X.hom (w756521 j)) ?_),
      w300491.ext (pullback.hom_ext (fst _) ((Over.w (w300491.hom _)).trans (Over.w Q.hom).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.v207258 ≫ ·) pullback.condition).trans ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ w756521 j) (Over.w Q.hom)).trans comp.symm

end

theorem w217026 {K : w870640} (A : w589644 K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : w207321 A | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  have e : {P : w207321 A | n • P = 0}.ncard = n ^ (2 * dim A) :=
    (w123946.v490912 K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem w326201 {K : w870640} (A : w589644 K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : w207321 A, n • P = 0 → ∀ s : v419327 K, s • P = P) :
    {P : w300491 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  let f : w300491 A (RingHom.id K) →+ w207321 A := w300491.map A (algebraMap K w340002) rfl
  have inj : Function.Injective f := v790910.w350878 ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K w340002) (algebraMap K w340002) rfl
  rw [← w217026 A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := w885561 K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem w242280 : w955905 := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := w769606 g
  obtain ⟨Z, w512847⟩ := v790910.w209888.w962414 (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (w217026 A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set w340002)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : w870640 := K ⊔ adjoin ℚ (Z : Set w340002)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : w207321 A ≃+ w207321 (v973507 j A), _ := w639898 j A (algebraMap L w340002)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have w118672 : dim (v973507 j A) = dim A := by
    have e := w217026 (v973507 j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero, w217026 A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, v973507 j A, w118672, w118672 ▸ w326201 _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : w756521 (s.1 : w340002 →+* w340002) ≫ P.v207258 = P.v207258 := congrArg v790910.w300491.v207258
    (w512847 ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine w300491.ext (pullback.hom_ext ?_ ((Over.w (w300491.hom _)).trans (Over.w (w300491.hom _)).symm))
  exact ((Category.assoc (w756521 (s.1 : w340002 →+* w340002)) _ _).trans
    (congrArg (w756521 (s.1 : w340002 →+* w340002) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

theorem w958068 : w215820 := by
  intro g g₀ t
  obtain ⟨K, _, A, hA, e⟩ := w242280 g (t + 1) t.succ_ne_zero
  refine ⟨Module.finrank ℚ K, fun h =>
    (Nat.le_self_pow (mul_ne_zero two_ne_zero g₀) (t + 1)).not_gt (Nat.lt_succ_of_le ?_)⟩
  exact Nat.cast_le.1 (e.symm.trans_le ((Set.encard_le_encard fun P hP =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, t.succ_pos, hP⟩).trans (h K A le_rfl hA.le).1))

end w595962
