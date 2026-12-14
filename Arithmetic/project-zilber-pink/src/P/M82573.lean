import Mathlib
import P.M36557

set_option autoImplicit false
noncomputable section
namespace w581521.w632733

open TrivSqZeroExt

theorem w219279 (K : Type) [Field K] [Algebra K ℂ] : Algebra.FormallySmooth K ℂ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → ℂ))) ℂ :=
    hs.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin K (Set.range ((↑) : s → ℂ))) :=
    (algebraMap (IntermediateField.adjoin K (Set.range ((↑) : s → ℂ))) ℂ).charZero
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

theorem w611237 : w192061 := by
  intro R _ ι d hι hd
  have w110546 : d 1 = 0 := by
    have := hd 1 1
    simp only [mul_one, map_one, one_mul] at this
    linear_combination -this
  have : IsDomain R := hι.isDomain ι
  let K := FractionRing R
  let j : K →+* ℂ := IsFractionRing.lift hι
  let _ : Algebra K ℂ := j.toAlgebra
  let _ : Algebra R ℂ := ι.toAlgebra
  have : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq fun a => by
    change ι a = j (algebraMap R K a)
    exact (IsFractionRing.lift_algebraMap hι a).symm
  have : Algebra.FormallySmooth K ℂ := w219279 K
  have : Algebra.FormallySmooth R K := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallySmooth R ℂ := Algebra.FormallySmooth.comp R K ℂ
  let φ : R →+* TrivSqZeroExt ℂ ℂ :=
    { toFun := fun a => inl (ι a) + inr (d a)
      map_one' := by simp [w110546]
      map_mul' := fun a b => by
        ext
        · simp
        · simp [hd a b]; ring
      map_zero' := by simp
      map_add' := fun a b => by
        ext <;> simp }
  let _ : Algebra R (TrivSqZeroExt ℂ ℂ) := φ.toAlgebra
  let g : TrivSqZeroExt ℂ ℂ →ₐ[R] ℂ :=
    { fstHom ℂ ℂ ℂ with
      commutes' := fun a => by
        change fst (inl (ι a) + inr (d a)) = ι a
        simp }
  have hg : Function.Surjective g := fun x => ⟨inl x, by simp [g]⟩
  have hg' : IsNilpotent (RingHom.ker (g : TrivSqZeroExt ℂ ℂ →+* ℂ)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have ha' : fst a = 0 := ha
      have hb' : fst b = 0 := hb
      rw [Ideal.mem_bot]
      ext <;> simp [ha', hb']
    · intro a b ha hb
      rw [Ideal.mem_bot] at *
      rw [ha, hb, add_zero]
  let L := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R ℂ) g hg hg'
  have hL : ∀ x, fst (L x) = x := fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R ℂ) g hg hg' x
  let D : ℂ →+ ℂ :=
    { toFun := fun x => snd (L x)
      map_zero' := by simp
      map_add' := fun x y => by simp }
  refine ⟨Derivation.mk' D.toRatLinearMap fun x y => ?_, fun a => ?_⟩
  · change snd (L (x * y)) = x • snd (L y) + y • snd (L x)
    rw [map_mul, snd_mul, hL, hL]
    simp [smul_eq_mul]
    ring
  · change snd (L (algebraMap R ℂ a)) = d a
    rw [AlgHom.commutes]
    change snd (inl (ι a) + inr (d a)) = d a
    simp

end w581521.w632733
