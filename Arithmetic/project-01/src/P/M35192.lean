module
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace w439130.w056416

variable {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

open TrivSqZeroExt

def Derivation.w360032 (D : Derivation R A A) : A →+* TrivSqZeroExt K K where
  toFun a := inl (algebraMap A K a) + inr (algebraMap A K (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [D.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

omit [Algebra R K] [IsScalarTower R A K] in
theorem Derivation.w635852 (D : Derivation R A A) (y : nonZeroDivisors A) :
    IsUnit (Derivation.w360032 (K := K) D y) := by
  rw [isUnit_iff_isUnit_fst]
  simp [Derivation.w360032, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) y.2]

def Derivation.w971068 (D : Derivation R A A) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors A) (Derivation.w635852 (K := K) D)

omit [Algebra R K] [IsScalarTower R A K] in
private theorem w138757 (D : Derivation R A A) (a : A) :
    Derivation.w971068 (K := K) D (algebraMap A K a) =
      inl (algebraMap A K a) + inr (algebraMap A K (D a)) :=
  IsLocalization.lift_eq _ _

omit [Algebra R K] [IsScalarTower R A K] in
private theorem w973579 (D : Derivation R A A) (x : K) :
    (Derivation.w971068 (K := K) D x).fst = x := by
  have h : (fstHom K K K).toRingHom.comp (Derivation.w971068 (K := K) D) = RingHom.id K :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => by
      simp [w138757])
  exact RingHom.congr_fun h x

def Derivation.w675239 (D : Derivation R A A) : Derivation R K K where
  toFun x := (Derivation.w971068 (K := K) D x).snd
  map_add' x y := by simp
  map_smul' r x := by
    rw [Algebra.smul_def, map_mul, snd_mul, w973579, IsScalarTower.algebraMap_apply R A K,
      w138757]
    simp [D.map_algebraMap, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp [snd_mul, w973579]
    ring

theorem Derivation.w369206 (D : Derivation R A A) (a : A) :
    Derivation.w675239 (K := K) D (algebraMap A K a) = algebraMap A K (D a) := by
  change (Derivation.w971068 (K := K) D (algebraMap A K a)).snd = _
  simp [w138757]

end w439130.w056416
