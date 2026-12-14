module
public import P.M05035
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

namespace w439130.w966260.w930355
open TrivSqZeroExt

theorem w426912 {s : ℕ} {K : Type} [Field K] [Algebra (w932981 s) K] [FiniteDimensional (w932981 s) K]
    (i : Fin s) : ∃ D : Derivation ℤ K K, ∀ j,
      D (algebraMap (w932981 s) K (algebraMap (w222586 s) (w932981 s) (MvPolynomial.X j))) = if i = j then 1 else 0 := by
  classical
  let ι : w222586 s →+* K := (algebraMap (w932981 s) K).comp (algebraMap (w222586 s) (w932981 s))
  let w118748 : w222586 s →ₐ[ℤ] TrivSqZeroExt K K :=
    MvPolynomial.aeval fun j => inl (algebraMap (w932981 s) K (algebraMap (w222586 s) (w932981 s) (MvPolynomial.X j))) + inr (if i = j then (1 : K) else 0)
  have h0 : ∀ p, (w118748 p).fst = ι p := by
    have key : (fstHom ℤ K K).toRingHom.comp w118748.toRingHom = ι := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun (RingHom.ext_int
          (((fstHom ℤ K K).toRingHom.comp w118748.toRingHom).comp MvPolynomial.C) (ι.comp MvPolynomial.C)) r
      · simp [w118748, ι]
        split_ifs <;> simp
    intro p
    exact RingHom.congr_fun key p
  have hinj : Function.Injective ι :=
    (algebraMap (w932981 s) K).injective.comp (IsFractionRing.injective (w222586 s) (w932981 s))
  have hunit : ∀ y : nonZeroDivisors (w222586 s), IsUnit (w118748 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h0, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hinj (by rw [h, map_zero]))
  let σ1 : w932981 s →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (w222586 s)) (g := w118748.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (w222586 s) (w932981 s) p) = w118748 p := fun p => IsLocalization.lift_eq _ _
  have hfst : ∀ f : w932981 s, (σ1 f).fst = algebraMap (w932981 s) K f := by
    have key : (fstHom ℤ K K).toRingHom.comp σ1 = algebraMap (w932981 s) K := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (w222586 s)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = algebraMap (w932981 s) K (algebraMap (w222586 s) (w932981 s) p)
      rw [hσ1, h0]
      rfl
    intro f
    exact RingHom.congr_fun key f
  haveI : CharZero (w932981 s) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (w222586 s) (w932981 s))
  haveI : Algebra.IsAlgebraic (w932981 s) K := Algebra.IsAlgebraic.of_finite (w932981 s) K
  haveI : Algebra.IsSeparable (w932981 s) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (w932981 s) K := Algebra.FormallyEtale.of_isSeparable (w932981 s) K
  letI : Algebra (w932981 s) (TrivSqZeroExt K K) := σ1.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[w932981 s] K :=
    { (fstHom ℤ K K).toRingHom with commutes' := fun f => hfst f }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have w441061 : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[w932981 s] TrivSqZeroExt K K :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (w932981 s) K) π hπ w441061
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ w441061 y
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toIntLinearMap fun a b => ?_, fun j => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · show (σ (algebraMap (w932981 s) K (algebraMap (w222586 s) (w932981 s) (MvPolynomial.X j)))).snd = _
    have h : σ (algebraMap (w932981 s) K (algebraMap (w222586 s) (w932981 s) (MvPolynomial.X j))) =
        σ1 (algebraMap (w222586 s) (w932981 s) (MvPolynomial.X j)) :=
      σ.commutes (algebraMap (w222586 s) (w932981 s) (MvPolynomial.X j))
    rw [h, hσ1]
    simp [w118748]
    split_ifs <;> simp

theorem w440956 : w352716 := by
  intro s K _
  choose D hD using fun i => w426912 (s := s) (K := K) i
  exact ⟨⟨D, hD⟩⟩

end w439130.w966260.w930355
