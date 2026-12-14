import P.M98757

noncomputable section
namespace w439130.w893729.w052580.w746832
open CategoryTheory w285463 AlgebraicGeometry Limits
variable {R F K : Type} [CommRing R] [IsDomain R] [Field F] [Field K] [Algebra R F] [IsFractionRing R F] [Algebra F K]
  [Algebra R K] [IsScalarTower R F K]

def v699124 (S : Subalgebra R K) (S' : Subalgebra F K) : Prop :=
  S ≤ S'.restrictScalars R ∧ ∀ z ∈ S', ∃ r : R, r ≠ 0 ∧ algebraMap R K r * z ∈ S

def v699124.v133105 {S : Subalgebra R K} {S' : Subalgebra F K} (h : v699124 S S') : S →+* S' :=
  S.val.toRingHom.codRestrict S' fun z => h.1 z.2

theorem v699124.v807956 {S : Subalgebra R K} {S' : Subalgebra F K} (h : v699124 S S') : letI := h.v133105.toAlgebra
    IsLocalization ((nonZeroDivisors R).map (algebraMap R S)) S' := by
  let := h.v133105.toAlgebra
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩
  · rintro ⟨_, r, hr, rfl⟩
    have : algebraMap S S' (algebraMap R S r) = algebraMap F S' (algebraMap R F r) :=
      Subtype.ext (IsScalarTower.algebraMap_apply R F K r)
    rw [this]
    exact (IsLocalization.map_units F ⟨r, hr⟩).map _
  · obtain ⟨r, w575353, hr⟩ := h.2 z z.2
    exact ⟨(⟨_, hr⟩, ⟨_, r, mem_nonZeroDivisors_of_ne_zero w575353, rfl⟩), Subtype.ext (mul_comm _ _)⟩
  · have e' : (a : K) = b := congrArg (fun z : S' => (z : K)) e
    rw [Subtype.ext e']

theorem v699124.v024928 {S : Subalgebra R K} {S' : Subalgebra F K} (h : v699124 S S') :
    IsPullback (spec h.v133105) (spec (algebraMap F S')) (spec (algebraMap R S)) (spec (algebraMap R F)) := by
  let := h.v133105.toAlgebra
  have := h.v807956
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization (algebraMap R S)
    (algebraMap F S') (RingHom.ext fun r => Subtype.ext (IsScalarTower.algebraMap_apply R F K r).symm)
    (nonZeroDivisors R))

theorem w573001 (φ : K) : v699124 (Algebra.adjoin R {φ}) (Algebra.adjoin F {φ}) := by
  refine ⟨Algebra.adjoin_le (Algebra.subset_adjoin (R := F)), fun z hz => ?_⟩
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact ⟨1, one_ne_zero, by simpa using Algebra.subset_adjoin hy⟩
  | algebraMap a =>
    obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) a
    refine ⟨q, nonZeroDivisors.ne_zero q.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply R F K, ← map_mul, mul_comm, h, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add y w _ _ hy hw =>
    obtain ⟨r, w575353, hr⟩ := hy
    obtain ⟨s, s0, hs⟩ := hw
    refine ⟨r * s, mul_ne_zero w575353 s0, ?_⟩
    convert add_mem (mul_mem (Subalgebra.algebraMap_mem _ s) hr) (mul_mem (Subalgebra.algebraMap_mem _ r) hs) using 1
    rw [map_mul]; ring
  | mul y w _ _ hy hw =>
    obtain ⟨r, w575353, hr⟩ := hy
    obtain ⟨s, s0, hs⟩ := hw
    refine ⟨r * s, mul_ne_zero w575353 s0, ?_⟩
    convert mul_mem hr hs using 1
    rw [map_mul]; ring

theorem v699124.int {S : Subalgebra R K} {S' : Subalgebra F K} (h : v699124 S S') (z : K) :
    (_root_.IsIntegral S z → _root_.IsIntegral S' z) ∧
      (_root_.IsIntegral S' z → ∃ r : R, r ≠ 0 ∧ _root_.IsIntegral S (algebraMap R K r * z)) := by
  let := h.v133105.toAlgebra
  have := h.v807956
  have : IsScalarTower S S' K := .of_algebraMap_eq fun _ => rfl
  refine ⟨fun hz => hz.tower_top, fun hz => ?_⟩
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    ((nonZeroDivisors R).map (algebraMap R S)) (Rₘ := S') z hz
  obtain ⟨r, hr, e⟩ := m.2
  refine ⟨r, nonZeroDivisors.ne_zero hr, ?_⟩
  rwa [Submonoid.smul_def, ← e, algebraMap_smul, Algebra.smul_def] at hm

omit [IsDomain R] in
theorem v144617 (φ z : K) : z ∈ v911682 R φ ↔ _root_.IsIntegral (Algebra.adjoin R {φ}) z := Iff.rfl

theorem w297524 (φ : K) : v699124 (v911682 R φ) (v911682 F φ) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [Subalgebra.mem_restrictScalars, v144617]
    exact ((w573001 φ).int z).1 ((v144617 φ z).1 hz)
  · simp only [v144617] at hz ⊢
    exact ((w573001 φ).int z).2 hz

theorem w791464 (hA : v036195) {φ : K} (h0 : φ ≠ 0) :
    v699124 (v911682 R φ ⊔ v911682 R φ⁻¹) (v911682 F φ ⊔ v911682 F φ⁻¹) := by
  refine ⟨sup_le (fun z hz => le_sup_left (a := v911682 F φ) ((w297524 (R := R) φ).1 hz))
    fun z hz => le_sup_right (b := v911682 F φ⁻¹) ((w297524 (R := R) φ⁻¹).1 hz), fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := ((hA F K φ h0).1 z).1 hz
  obtain ⟨r, w575353, hr⟩ := (w297524 (R := R) φ).2 _ hn
  exact ⟨r, w575353, ((hA R K φ h0).1 _).2 ⟨n, by rwa [mul_left_comm]⟩⟩

theorem w667821 {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) {φ : K} (a : Spec (.of (v911682 R φ)) ⟶ X)
    (ha : a ≫ t = spec (algebraMap R _)) : ∃ a' : Spec (.of (v911682 F φ)) ⟶ pullback t (spec (algebraMap R F)),
      IsPullback a' (spec (w297524 φ).v133105) (pullback.fst _ _) a ∧ a' ≫ pullback.snd _ _ = spec (algebraMap F _) := by
  have h := (w297524 (R := R) (F := F) φ).v024928
  refine ⟨pullback.lift (spec (w297524 φ).v133105 ≫ a) (spec (algebraMap F _)) (by rw [Category.assoc, ha, h.w]),
    IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback t _).flip, pullback.lift_snd _ _ _⟩
  rw [pullback.lift_snd, ha]
  exact h.flip

omit [IsDomain R] [IsFractionRing R F] in
theorem v699124.v473848 {S T : Subalgebra R K} {S' T' : Subalgebra F K} (h : v699124 S S') (h' : v699124 T T') (l : S ≤ T)
    (l' : S' ≤ T') : spec (Subalgebra.inclusion l').toRingHom ≫ spec h.v133105 =
      spec h'.v133105 ≫ spec (Subalgebra.inclusion l).toRingHom := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))

omit [IsDomain R] in
theorem v929462 {S T : Subalgebra R K} (l : S ≤ T) :
    spec (Subalgebra.inclusion l).toRingHom ≫ spec (algebraMap R S) = spec (algebraMap R T) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))

theorem v288850 (hA : v036195) {φ : K} (G : w993481 R φ) (h0 : φ ≠ 0) :
    ∃ (G' : w993481 F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec (algebraMap R F)) := by
  obtain ⟨a, ha, ha'⟩ := w667821 (F := F) G.t G.a G.w375495
  obtain ⟨b, hb, hb'⟩ := w667821 (F := F) G.t G.b G.w771102
  have hs := w791464 (R := R) (F := F) hA h0
  have e1 := (w297524 φ).v473848 hs le_sup_left le_sup_left
  have e2 := (w297524 φ⁻¹).v473848 hs le_sup_right le_sup_right
  have p1 := IsPullback.of_right (by
    rw [v929462, v929462]; exact hs.v024928.flip) e1 (w297524 (R := R) (F := F) φ).v024928.flip
  have p2 := p1.paste_vert G.meet.flip.flip
  refine ⟨⟨_, pullback.snd G.t (spec (algebraMap R F)), a, b,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) ha.flip G.w745998,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hb.flip G.w666647, ?_, ha', hb', ?_⟩, _,
    IsPullback.of_hasPullback _ _⟩
  · refine Set.eq_univ_of_forall fun z => ?_
    rcases G.cover.ge (Set.mem_univ (pullback.fst G.t (spec (algebraMap R F)) z)) with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback ha z y hy.symm
      exact .inl ⟨w, hw⟩
    · obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hb z y hy.symm
      exact .inr ⟨w, hw⟩
  · rw [← e2, ← ha.w] at p2
    refine IsPullback.of_bot p2 (pullback.hom_ext ?_ ?_) hb
    · rw [Category.assoc, p2.w, Category.assoc, Category.assoc, hb.w]
    · rw [Category.assoc, Category.assoc, ha', hb', v929462, v929462]

end w439130.w893729.w052580.w746832
