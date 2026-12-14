import Mathlib
import R.M25636

open CategoryTheory AlgebraicGeometry

namespace w947660

universe u

variable {R : Type u} [CommRing R]

private theorem w904448 (I : Ideal R) (a : ↥I) :
    ((w288251 I a : ↥(reesAlgebra I)) : Polynomial R) =
      Polynomial.C (a : R) * Polynomial.X := by
  rw [w113668, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]

private theorem w390859 {A : Type u} [CommRing A] {M : Submonoid A} (x : A)
    (s : ↥M) : Localization.mk x s = (0 : Localization M) ↔ ∃ c : ↥M, (c : A) * x = 0 := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_eq_zero_iff x s

noncomputable def w446770 (I : Ideal R) : Scheme.{u} :=
  AlgebraicGeometry.Proj (w329218 I)

theorem w259318 (I : Ideal R) :
    w446770 I = AlgebraicGeometry.Proj (w329218 I) := rfl

namespace w269420

noncomputable def w198080 (I : Ideal R) :
    w446770 I ⟶ AlgebraicGeometry.Spec (CommRingCat.of R) :=
  AlgebraicGeometry.Proj.toSpecZero (w329218 I) ≫
    AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom
        ((w538680 I : R ≃+* ↥(w329218 I 0)) : R →+* ↥(w329218 I 0)))

theorem w356529 (I : Ideal R) :
    w198080 I =
      AlgebraicGeometry.Proj.toSpecZero (w329218 I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((w538680 I : R ≃+* ↥(w329218 I 0)) : R →+* ↥(w329218 I 0))) := rfl

end w269420

noncomputable def w091311 (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.Spec
        (CommRingCat.of (HomogeneousLocalization.Away (w329218 I) (w288251 I a))) ⟶
      w446770 I :=
  AlgebraicGeometry.Proj.awayι (w329218 I) (w288251 I a) (w096646 I a)
    Nat.one_pos

theorem w585150 (I : Ideal R) (a : ↥I) :
    w091311 I a =
      AlgebraicGeometry.Proj.awayι (w329218 I) (w288251 I a) (w096646 I a)
        Nat.one_pos := rfl

instance w193477 (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.IsOpenImmersion (w091311 I a) :=
  inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
    (AlgebraicGeometry.Proj.awayι (w329218 I) (w288251 I a) (w096646 I a)
      Nat.one_pos))

theorem w686611 (I : Ideal R) (a : ↥I) :
    (w091311 I a).opensRange =
      AlgebraicGeometry.Proj.basicOpen (w329218 I) (w288251 I a) :=
  AlgebraicGeometry.Proj.opensRange_awayι ..

theorem w231310 (I : Ideal R) :
    (⨆ a : ↥I, AlgebraicGeometry.Proj.basicOpen (w329218 I) (w288251 I a)) = ⊤ := by
  apply AlgebraicGeometry.Proj.iSup_basicOpen_eq_top
  exact w767624 I

private theorem w329427 (I : Ideal R) (x : ↥(w446770 I)) :
    ∃ a : ↥I, x ∈ Set.range (w091311 I a).base := by
  have h2 : (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (w329218 I) (w288251 I a) :
          (AlgebraicGeometry.Proj (w329218 I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (w329218 I)))) = Set.univ := by
    rw [← TopologicalSpace.Opens.coe_iSup, w231310]
    simp
  have hx : x ∈ (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (w329218 I) (w288251 I a) :
          (AlgebraicGeometry.Proj (w329218 I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (w329218 I)))) := by
    rw [h2]
    exact Set.mem_univ _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  refine ⟨a, ?_⟩
  have hs : Set.range (w091311 I a).base =
      ((AlgebraicGeometry.Proj.basicOpen (w329218 I) (w288251 I a) :
          (AlgebraicGeometry.Proj (w329218 I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (w329218 I))) :=
    congrArg (fun U : (w446770 I).Opens => (U : Set ↥(w446770 I)))
      (w686611 I a)
  rw [hs]
  exact ha

noncomputable def w199124 (I : Ideal R) : (w446770 I).AffineOpenCover where
  I₀ := ↥I
  X a := CommRingCat.of (HomogeneousLocalization.Away (w329218 I) (w288251 I a))
  f a := w091311 I a
  idx x := (w329427 I x).choose
  covers x := (w329427 I x).choose_spec
  map_prop a := w193477 I a

noncomputable def w501774 (I : Ideal R) (a : ↥I) :
    R →+* HomogeneousLocalization.Away (w329218 I) (w288251 I a) :=
  (HomogeneousLocalization.fromZeroRingHom (w329218 I)
      (Submonoid.powers (w288251 I a))).comp
    ((w538680 I : R ≃+* ↥(w329218 I 0)) : R →+* ↥(w329218 I 0))

theorem w746513 (I : Ideal R) (a : ↥I) (r : R) :
    w501774 I a r =
      HomogeneousLocalization.fromZeroRingHom (w329218 I) (Submonoid.powers (w288251 I a))
        (w538680 I r) := rfl

private theorem w910793 (I : Ideal R) (a : ↥I) (r : R) :
    HomogeneousLocalization.val (w501774 I a r) =
      Localization.mk ((w538680 I r : ↥(reesAlgebra I)))
        (1 : ↥(Submonoid.powers (w288251 I a))) := rfl

noncomputable instance w269420.w996478 (I : Ideal R) (a : ↥I) :
    Algebra R (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) :=
  RingHom.toAlgebra (w501774 I a)

theorem w554982 (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) _ _
        (w269420.w996478 I a) =
      w501774 I a := rfl

theorem w613985 (I : Ideal R) (a : ↥I) (r : R) :
    @algebraMap R (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) _ _
        (w269420.w996478 I a) r =
      w501774 I a r := rfl

theorem w172049 (I : Ideal R) (a : ↥I) :
    w091311 I a ≫ w269420.w198080 I =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) _ _
            (w269420.w996478 I a))) := by
  show AlgebraicGeometry.Proj.awayι (w329218 I) (w288251 I a) (w096646 I a)
        Nat.one_pos ≫
      (AlgebraicGeometry.Proj.toSpecZero (w329218 I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((w538680 I : R ≃+* ↥(w329218 I 0)) : R →+* ↥(w329218 I 0)))) =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) _ _
            (w269420.w996478 I a)))
  rw [← Category.assoc, AlgebraicGeometry.Proj.awayι_toSpecZero,
    ← AlgebraicGeometry.Spec.map_comp]
  rfl

private theorem w149426 (I : Ideal R) (a : ↥I) :
    w288251 I a ^ 1 ∈ w329218 I 1 := by
  rw [pow_one]
  exact w096646 I a

private theorem w712434 (I : Ideal R) (a : ↥I) :
    w288251 I a ^ 1 ∈ Submonoid.powers (w288251 I a) :=
  Submonoid.pow_mem _ (Submonoid.mem_powers _) 1

noncomputable def w224021 (I : Ideal R) (a b : ↥I) :
    HomogeneousLocalization.Away (w329218 I) (w288251 I a) :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨w288251 I b, w096646 I b⟩
      den := ⟨w288251 I a ^ 1, w149426 I a⟩
      den_mem := w712434 I a }

theorem w304241 (I : Ideal R) (a b : ↥I) :
    w224021 I a b =
      HomogeneousLocalization.mk
        { deg := 1
          num := ⟨w288251 I b, w096646 I b⟩
          den := ⟨w288251 I a ^ 1, w149426 I a⟩
          den_mem := w712434 I a } := rfl

theorem w542226 (I : Ideal R) (a b : ↥I) :
    w501774 I a (b : R) = w224021 I a b * w501774 I a (a : R) := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    w910793, w910793, w304241, HomogeneousLocalization.val_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  apply Subtype.ext
  push_cast [w904448, w346961]
  ring

theorem w563751 (I : Ideal R) (a b : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) _ _
        (w269420.w996478 I a) (b : R) =
      w224021 I a b *
        @algebraMap R (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) _ _
          (w269420.w996478 I a) (a : R) :=
  w542226 I a b

theorem w225519 (I : Ideal R) (a : ↥I) :
    Ideal.map (w501774 I a) I = Ideal.span {w501774 I a (a : R)} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨w224021 I a ⟨x, hx⟩, (w542226 I a ⟨x, hx⟩).symm⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ a.2

theorem w564799 (I : Ideal R) (a : ↥I) :
    Ideal.map
        (@algebraMap R (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) _ _
          (w269420.w996478 I a)) I =
      Ideal.span
        {@algebraMap R (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) _ _
          (w269420.w996478 I a) (a : R)} :=
  w225519 I a

theorem w556572 (I : Ideal R) (a : ↥I) :
    w501774 I a (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) := by
  have key : ∀ z : HomogeneousLocalization.Away (w329218 I) (w288251 I a),
      w501774 I a (a : R) * z = 0 → z = 0 := by
    intro z hz
    have hz' : HomogeneousLocalization.val (w501774 I a (a : R) * z) = 0 := by
      rw [hz, HomogeneousLocalization.val_zero]
    rw [HomogeneousLocalization.val_mul, w910793,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul,
      w390859] at hz'
    obtain ⟨c, hc⟩ := hz'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, w288251 I a ^ m = (c : ↥(reesAlgebra I)) := c.2
    rw [← hm] at hc
    have hP : w288251 I a ^ (m + 1) * HomogeneousLocalization.num z = 0 := by
      apply Subtype.ext
      have h1 := congrArg (fun p : ↥(reesAlgebra I) => (p : Polynomial R)) hc
      push_cast [w904448, w346961] at h1
      push_cast [w904448]
      linear_combination (Polynomial.X : Polynomial R) * h1
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
      HomogeneousLocalization.eq_num_div_den z, w390859]
    exact ⟨⟨w288251 I a ^ (m + 1), Submonoid.pow_mem _ (Submonoid.mem_powers _) (m + 1)⟩, hP⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z ((mul_comm (w501774 I a (a : R)) z).trans hz)⟩

theorem w518052 (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) _ _
        (w269420.w996478 I a) (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) :=
  w556572 I a

end w947660
