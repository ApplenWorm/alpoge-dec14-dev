import Mathlib

universe u

namespace w947660

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

def w979005 (_f : τ → MvPolynomial σ R) : Type u := MvPolynomial σ R

instance w714734 (f : τ → MvPolynomial σ R) : CommRing (w979005 f) :=
  inferInstanceAs (CommRing (MvPolynomial σ R))

instance w410661 (f : τ → MvPolynomial σ R) : Algebra R (w979005 f) :=
  inferInstanceAs (Algebra R (MvPolynomial σ R))

def w388396 (f : τ → MvPolynomial σ R) : MvPolynomial σ R ≃ₐ[R] w979005 f :=
  AlgEquiv.refl

def w880854 (f : τ → MvPolynomial σ R) : MvPolynomial τ R →ₐ[R] w979005 f :=
  (w388396 f).toAlgHom.comp (MvPolynomial.aeval f)

instance w023900 (f : τ → MvPolynomial σ R) :
    Algebra (MvPolynomial τ R) (w979005 f) :=
  (w880854 f).toRingHom.toAlgebra

theorem w711258 (f : τ → MvPolynomial σ R) (p : MvPolynomial τ R) :
    algebraMap (MvPolynomial τ R) (w979005 f) p = w388396 f (MvPolynomial.aeval f p) :=
  rfl

private theorem w131389 (f : τ → MvPolynomial σ R) (r : R) :
    algebraMap R (w979005 f) r
      = algebraMap (MvPolynomial τ R) (w979005 f) (algebraMap R (MvPolynomial τ R) r) := by
  rw [w711258, AlgHom.commutes, AlgEquiv.commutes]

instance w837265 (f : τ → MvPolynomial σ R) :
    IsScalarTower R (MvPolynomial τ R) (w979005 f) :=
  IsScalarTower.of_algebraMap_eq (w131389 f)

def w287738 (f : τ → MvPolynomial σ R) (i : τ) : MvPolynomial σ (MvPolynomial τ R) :=
  MvPolynomial.C (MvPolynomial.X i)
    - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f i)

abbrev w045757 (f : τ → MvPolynomial σ R) : Ideal (MvPolynomial σ (MvPolynomial τ R)) :=
  Ideal.span (Set.range (w287738 f))

def w500140 (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →ₐ[MvPolynomial τ R] w979005 f :=
  MvPolynomial.aeval (fun i : σ => w388396 f (MvPolynomial.X i))

theorem w196534 (f : τ → MvPolynomial σ R) (i : σ) :
    w500140 f (MvPolynomial.X i) = w388396 f (MvPolynomial.X i) :=
  MvPolynomial.aeval_X _ i

private theorem w813421 (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    w500140 f (MvPolynomial.C a) = w388396 f (MvPolynomial.aeval f a) := by
  have h : w500140 f (MvPolynomial.C a)
      = algebraMap (MvPolynomial τ R) (w979005 f) a := by
    simp [w500140]
  rw [h, w711258]

private theorem w812921 (f : τ → MvPolynomial σ R) (p : MvPolynomial σ R) :
    w500140 f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)
      = w388396 f p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [MvPolynomial.map_C, w813421, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, hp, w196534]

theorem w019965 (f : τ → MvPolynomial σ R) (i : τ) :
    w500140 f (w287738 f i) = 0 := by
  simp only [w287738, map_sub, w813421, w812921, MvPolynomial.aeval_X, sub_self]

theorem w412585 (f : τ → MvPolynomial σ R) :
    Function.Surjective (w500140 f) := by
  intro x
  refine ⟨MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((w388396 f).symm x), ?_⟩
  rw [w812921, AlgEquiv.apply_symm_apply]

private theorem w047584 (f : τ → MvPolynomial σ R) (x : w979005 f) :
    w500140 f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      ((w388396 f).symm x)) = x := by
  rw [w812921, AlgEquiv.apply_symm_apply]

private def w123800 (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →+* MvPolynomial σ R :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.aeval f : MvPolynomial τ R →ₐ[R] MvPolynomial σ R).toRingHom)
    MvPolynomial.X

private theorem w437011 (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    w123800 f (MvPolynomial.C a) = MvPolynomial.aeval f a := by
  simp [w123800]

private theorem w151937 (f : τ → MvPolynomial σ R) (i : σ) :
    w123800 f (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [w123800]

private theorem w096954 (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    w500140 f p = w388396 f (w123800 f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [w813421, w437011]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q i hq => simp only [map_mul, hq, w196534, w151937]

private theorem w925475 (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    MvPolynomial.C a - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      (MvPolynomial.aeval f a) ∈ w045757 f := by
  induction a using MvPolynomial.induction_on with
  | C r =>
      have key : (MvPolynomial.C (MvPolynomial.C r : MvPolynomial τ R) :
            MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (MvPolynomial.C r : MvPolynomial τ R)) = 0 := by
        simp [MvPolynomial.algebraMap_eq]
      rw [key]
      exact Ideal.zero_mem _
  | add p q hp hq =>
      have key : (MvPolynomial.C (p + q) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p + q))
          = (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f p))
            + (MvPolynomial.C q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
      have hrel : w287738 f j ∈ w045757 f := Ideal.subset_span ⟨j, rfl⟩
      have key : (MvPolynomial.C (p * MvPolynomial.X j) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p * MvPolynomial.X j))
          = MvPolynomial.C p * w287738 f j
            + (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (MvPolynomial.aeval f p))
              * MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f j) := by
        simp only [w287738, map_mul, MvPolynomial.aeval_X]
        ring
      rw [key]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hrel) (Ideal.mul_mem_right _ _ hp)

private theorem w829436 (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (w123800 f p)
      ∈ w045757 f := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [w437011]
      exact w925475 f a
  | add p q hp hq =>
      have key : p + q
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (w123800 f (p + q))
          = (p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (w123800 f p))
            + (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (w123800 f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X q i hq =>
      have key : q * MvPolynomial.X i
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (w123800 f (q * MvPolynomial.X i))
          = (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (w123800 f q))
            * MvPolynomial.X i := by
        simp only [map_mul, w151937, MvPolynomial.map_X]
        ring
      rw [key]
      exact Ideal.mul_mem_right _ _ hq

def w957449 (f : τ → MvPolynomial σ R) :
    Algebra.Generators (MvPolynomial τ R) (w979005 f) σ where
  val := fun i => w388396 f (MvPolynomial.X i)
  σ' := fun x =>
    MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((w388396 f).symm x)
  aeval_val_σ' := w047584 f

private theorem w651870 (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p ∈ (w957449 f).ker ↔ w500140 f p = 0 := Iff.rfl

private theorem w768593 (f : τ → MvPolynomial σ R) :
    Ideal.span (Set.range (w287738 f)) = (w957449 f).ker := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe]
    exact (w651870 f _).2 (w019965 f i)
  · intro p hp
    have hp' : w500140 f p = 0 := (w651870 f p).1 hp
    have h0 : w123800 f p = 0 := by
      have h1 := w096954 f p
      rw [hp'] at h1
      have h2 : w388396 f (w123800 f p) = w388396 f 0 := by
        rw [← h1, map_zero]
      exact (w388396 f).injective h2
    have hmem := w829436 f p
    rwa [h0, map_zero, sub_zero] at hmem

def w905414 (f : τ → MvPolynomial σ R) :
    Algebra.Presentation (MvPolynomial τ R) (w979005 f) σ τ where
  toGenerators := w957449 f
  relation := w287738 f
  span_range_relation_eq_ker := w768593 f

def w516052 (f : τ → MvPolynomial σ R) (v : τ → σ)
    (w573381 : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (w979005 f) σ τ where
  toPresentation := w905414 f
  map := v
  map_inj := w573381

@[simp] theorem w149833 (f : τ → MvPolynomial σ R) (v : τ → σ)
    (w573381 : Function.Injective v) :
    (w516052 f v w573381).relation = w287738 f :=
  rfl

@[simp] theorem w865973 (f : τ → MvPolynomial σ R) (v : τ → σ)
    (w573381 : Function.Injective v) :
    (w516052 f v w573381).map = v :=
  rfl

def w265411 (f : τ → MvPolynomial σ R) (v : τ → σ) : Matrix τ τ (MvPolynomial σ R) :=
  Matrix.of fun i j => MvPolynomial.pderiv (v i) (f j)

theorem w405834 (f : τ → MvPolynomial σ R) (v : τ → σ) (i j : τ) :
    w265411 f v i j = MvPolynomial.pderiv (v i) (f j) :=
  rfl

theorem w368778 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) :
    (w516052 f v w573381).jacobiMatrix
      = -((w265411 f v).map
          (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)) := by
  ext i j
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp only [w149833, w865973,
    w287738, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_map, zero_sub,
    Matrix.neg_apply, Matrix.map_apply, w405834]

theorem w361735 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) :
    (w516052 f v w573381).jacobian
      = (-1 : w979005 f) ^ Fintype.card τ * w388396 f (w265411 f v).det := by
  have w428092 : ((w265411 f v).map
      (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)).det
      = MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (w265411 f v).det :=
    (RingHom.map_det (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R))
      (w265411 f v)).symm
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    w368778, Matrix.det_neg, w428092, map_mul, map_pow,
    map_neg, map_one]
  congr 1
  exact w812921 f _

theorem w754442 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) :
    IsUnit (w516052 f v w573381).jacobian ↔ IsUnit (w265411 f v).det := by
  rw [w361735]
  constructor
  · intro h
    have h2 := (isUnit_of_mul_isUnit_right h).map (w388396 f).symm
    simpa using h2
  · intro h
    exact (isUnit_one.neg.pow (Fintype.card τ)).mul (h.map (w388396 f))

end

end w947660
