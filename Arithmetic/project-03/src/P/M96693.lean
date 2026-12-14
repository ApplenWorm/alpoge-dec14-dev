module
public import P.M46701
import P.M67321
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

public section

namespace w439130.w611278.w141474

open w439130.v587466 MvPolynomial

private theorem w978052 : v108557 (RatFunc ℚ) (1 : ℤ) = ⊥ := by
  simp [v108557]

private noncomputable def w012976 : ℤ ≃ₐ[ℤ] v108557 (RatFunc ℚ) (1 : ℤ) :=
  (Algebra.botEquivOfInjective (algebraMap ℤ (RatFunc ℚ)).injective_int).symm.trans
    (Subalgebra.equivOfEq _ _ w978052.symm)

private theorem w655109 :
    Function.Surjective (algebraMap ℤ (v108557 (RatFunc ℚ) (1 : ℤ))) := fun b ↦
  ⟨w012976.symm b, by
    rw [← w012976.commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private instance w894052 : IsNoetherianRing (v108557 (RatFunc ℚ) (1 : ℤ)) :=
  isNoetherianRing_of_surjective ℤ _ (algebraMap ℤ _) w655109

private theorem w362759 (c : Unit) :
    w667821 (v108557 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c = ⊥ := by
  simp [w667821, div_self (RatFunc.X_ne_zero (K := ℚ)), Set.range_const, Algebra.adjoin_singleton_one]

private noncomputable def w528147 (c : Unit) :
    v108557 (RatFunc ℚ) (1 : ℤ) ≃ₐ[v108557 (RatFunc ℚ) (1 : ℤ)]
      w667821 (v108557 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c :=
  ((Subalgebra.equivOfEq _ _ (w362759 c)).trans
    (Algebra.botEquivOfInjective Subtype.val_injective)).symm

private theorem w674903 (c : Unit) :
    Function.Surjective (algebraMap (v108557 (RatFunc ℚ) (1 : ℤ))
      (w667821 (v108557 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c)) := fun x ↦
  ⟨(w528147 c).symm x, by
    rw [← (w528147 c).commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private theorem w571194 :
    Transcendental (v108557 (RatFunc ℚ) (1 : ℤ)) (RatFunc.X : RatFunc ℚ) := by
  intro h
  have hq : IsAlgebraic ℚ (RatFunc.X : RatFunc ℚ) :=
    (IsAlgebraic.of_ringHom_of_comp_eq (a := (RatFunc.X : RatFunc ℚ)) (algebraMap ℤ _)
      (RingHom.id _) h w655109 Function.injective_id
      (RingHom.ext_int _ _)).ringHom_of_comp_eq (algebraMap ℤ ℚ) (RingHom.id _)
      (algebraMap ℤ ℚ).injective_int (RingHom.ext_int _ _)
  exact RatFunc.transcendental_X (K := ℚ) (by convert hq; exact Subsingleton.elim _ _)

private theorem w041530 :
    w371276 (v108557 (RatFunc ℚ) (1 : ℤ)) fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) := by
  intro G hG m
  rw [(algebraicIndependent_unique_type_iff.2 w571194).eq_zero_of_aeval_eq_zero
    G hG]
  simp

private theorem w252210 (m : ℕ) :
    w189907 (v108557 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m =
      Submodule.span _ {RatFunc.X ^ m} := by
  rw [w189907, Set.range_const, Submodule.span_pow, Set.singleton_pow]

private noncomputable def w343614 (m : ℕ) :
    w189907 (v108557 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m
      ≃ₗ[v108557 (RatFunc ℚ) (1 : ℤ)] v108557 (RatFunc ℚ) (1 : ℤ) :=
  (LinearEquiv.ofEq _ _ (w252210 m)).trans
    (LinearEquiv.toSpanNonzeroSingleton _ _ _ (pow_ne_zero m RatFunc.X_ne_zero)).symm

private theorem w503414 {m : ℕ}
    (s : w189907 (v108557 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m)
    (hs : (s : RatFunc ℚ) = RatFunc.X ^ m) : w343614 m s = 1 := by
  rw [w343614, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  ext
  simp [hs]

private noncomputable def w173451 :
    w126505 (v108557 (RatFunc ℚ) (1 : ℤ)) Unit 0 fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) where
  deriv j := j.elim0
  w526046 _ j := j.elim0
  volume := 1
  minor _ := 1
  w171474 _ := by simp
  w161953 := by simp
  wronskian _ _ := by
    convert Submodule.zero_mem _ using 1
  gradient _ _ := by
    convert Submodule.zero_mem _ using 1

private theorem w703144 (c : Unit) : w173451.v577474 c := by
  intro m u v _
  have := KaehlerDifferential.subsingleton_of_surjective _ _ (w674903 c)
  exact Subsingleton.elim _ _

private theorem w728849 (c : Unit) :
    Algebra.Smooth (v108557 (RatFunc ℚ) (1 : ℤ))
      (w667821 (v108557 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c) :=
  Algebra.Smooth.of_equiv (w528147 c)

private theorem w509381 : Algebra.FormallySmooth ℤ (v108557 (RatFunc ℚ) (1 : ℤ)) :=
  Algebra.FormallySmooth.of_equiv w012976

private noncomputable def w799356 (h : v100749.w943614) :
    w558219 ℤ (RatFunc ℚ) 0 where
  w069212 := Unit
  w400530 := Unit
  Open := Unit
  w042895 := Unit
  Frame := Empty
  Member := Empty
  injective := (algebraMap ℤ (RatFunc ℚ)).injective_int
  scale := RingHom.id _
  exists_sum r := ⟨1, fun d ↦ if d = 0 then r else 0, fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd <;> simp [*], by simp⟩
  coord _ := RatFunc.X
  w867504 _ := RatFunc.X_ne_zero
  w262637 _ := rfl
  origin := ()
  den _ := 1
  den_ne_zero _ := one_ne_zero
  w034165 _ := ⟨0, by simp⟩
  deriv j := j.elim0
  w526046 _ j := j.elim0
  volume := 1
  minor _ := 1
  w719261 := 0
  w463037 := 0
  w804455 j := j.elim0
  w186220 _ j := j.elim0
  w179812 := by simp
  w382116 _ := w173451
  w880853 _ j := j.elim0
  w692627 _ := rfl
  w488174 _ := rfl
  w532347 _ _ := (map_one _).symm
  smooth _ := w728849
  faithful _ := w703144
  w582376 _ := w041530
  order := (w777202 h (fun _ ↦ RatFunc.X_ne_zero) w041530
    w728849).choose
  w018069 _ := (w777202 h (fun _ ↦ RatFunc.X_ne_zero) w041530
    w728849).choose_spec
  rank := 0
  projective _ := .of_equiv' (w343614 _).symm
  finrank_eq _ := by rw [(w343614 _).finrank_eq, Module.finrank_self]
  w011551 _ _ := 1
  w341637 := 0
  w120579 _ _ := by simp
  form _ _ := (w343614 _).toLinearMap
  w581860 _ _ _ := by
    rw [map_one]
    exact w503414 _ (by simp [w383236])
  w232816 _ := ⟨fun _ ↦ (w343614 _).symm 1, fun t ↦ by
    simp only [Finset.univ_unique, Finset.sum_singleton, LinearEquiv.coe_coe, ← map_smul,
      smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]⟩
  w757149 := 1
  independent _ _ _ _ _ := ⟨fun b ↦ b.elim0, linearIndependent_empty_type⟩
  exists_point _ _ _ x := ⟨x.comp ((w528147 ()).symm : _ →+* _), fun b ↦ by simp⟩
  frame f := f.elim
  jacobian f := f.elim
  w552726 := 0
  w674581 f := f.elim
  w599597 f := f.elim
  w778950 _ := by
    convert w509381
    exact Subsingleton.elim _ _
  w802952 _ f := f.elim

private noncomputable def w971740 (h : v100749.w943614) (k : Type) [Field k] :
    (w799356 h).v760493 k where
  Red := MvPolynomial Empty k
  red := Int.castRingHom _
  grade := homogeneousSubmodule Empty k
  w582376 := MvPolynomial.gradedAlgebra
  w195292 := eq_top_iff.2 fun p _ ↦ by
    obtain ⟨a, rfl⟩ := C_surjective Empty p
    exact (Algebra.adjoin k _).algebraMap_mem a
  w851562 d r hr := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hx : algebraMap ℤ (RatFunc ℚ) r ≠ 0 := by simpa using hr0
    have h2 : (2 : RatFunc ℚ) ^ d = 1 := mul_right_cancel₀ hx (hr.symm.trans (one_mul _).symm)
    have hd : 2 ^ d = 1 := by exact_mod_cast h2
    obtain rfl : d = 0 := by simpa using hd
    change (r : MvPolynomial Empty k) ∈ homogeneousSubmodule Empty k 0
    rw [mem_homogeneousSubmodule, ← map_intCast (C : k →+* MvPolynomial Empty k)]
    exact isHomogeneous_C Empty (r : k)
  w396136 := by simp [w799356]
  w738438 _ := by simp [w799356]
  w384605 f := f.elim
  w044104 u v _ hu := by simpa [w799356] using (hu ()).choose_spec
  regular := by
    intro i L _ _ _ _ _ a c
    have h1 : (⟨_, w834210 (w799356 h).coord a c⟩ :
        w667821 (v108557 (RatFunc ℚ) ((w799356 h).den i)) (w799356 h).coord c) = 1 :=
      Subtype.ext (div_self RatFunc.X_ne_zero)
    rw [h1, ← Algebra.TensorProduct.one_def]
    exact one_mem _

theorem w325276 : w276500 := fun h ↦
  ⟨w799356 h, (), finZeroElim, mul_one 1, fun k _ ↦ ⟨w971740 h k⟩⟩

end w439130.w611278.w141474
