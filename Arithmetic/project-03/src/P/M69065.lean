module
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

namespace w439130.w056416



theorem w618649 {k A L : Type*} [CommRing k] [CommRing A] [CommRing L] [Algebra k A]
    [Algebra A L] [Algebra k L] [IsScalarTower k A L] (S : Submonoid A) [IsLocalization S L]
    (D : Derivation k A A) : ∃ E : Derivation k L L, ∀ a, E (algebraMap A L a) = algebraMap A L (D a) := by
  classical
  let f : A →+* TrivSqZeroExt L L :=
    { toFun := fun a =>
        TrivSqZeroExt.inl (algebraMap A L a) + TrivSqZeroExt.inr (algebraMap A L (D a))
      map_one' := by ext <;> simp
      map_mul' := fun a b => by
        ext
        · simp
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, Derivation.leibniz, map_add, map_mul, smul_eq_mul,
            op_smul_eq_mul, add_zero, zero_add]
          ring
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp }
  have hf : ∀ a,
      f a = TrivSqZeroExt.inl (algebraMap A L a) + TrivSqZeroExt.inr (algebraMap A L (D a)) :=
    fun _ => rfl
  have hS : ∀ s : S, IsUnit (f s) := fun s => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hf]
    simpa using IsLocalization.map_units L s
  let g : L →+* TrivSqZeroExt L L := IsLocalization.lift hS
  have hg : ∀ a, g (algebraMap A L a) = f a := fun a => IsLocalization.lift_eq hS a
  have hfst : ∀ x, (g x).fst = x := by
    have : (TrivSqZeroExt.fstHom L L L).toRingHom.comp g = RingHom.id L :=
      IsLocalization.ringHom_ext S (RingHom.ext fun a => by simp [hg, hf])
    exact fun x => congrArg (fun φ : L →+* L => φ x) this
  let E₀ : L →ₗ[k] L :=
    { toFun := fun x => (g x).snd
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        rw [Algebra.smul_def c x, IsScalarTower.algebraMap_apply k A L, map_mul, hg, hf,
          TrivSqZeroExt.snd_mul, RingHom.id_apply, Algebra.smul_def c,
          IsScalarTower.algebraMap_apply k A L]
        simp }
  refine ⟨Derivation.mk' E₀ fun x y => ?_, fun a => ?_⟩
  · show (g (x * y)).snd = x • (g y).snd + y • (g x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp only [smul_eq_mul, op_smul_eq_mul]
    ring
  · show (g (algebraMap A L a)).snd = _
    rw [hg, hf]
    simp

noncomputable def w556944 {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) : Derivation k (FractionRing A) (FractionRing A) :=
  (w618649 (nonZeroDivisors A) D).choose

@[simp]
theorem w871614 {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (a : A) :
    w556944 D (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (D a) :=
  (w618649 (nonZeroDivisors A) D).choose_spec a

end w439130.w056416
