module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w056416

private theorem w918010 {R S k : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [Field k] [IsAlgClosed k] (ev : R →+* k)
    (w000881 : Function.Surjective ev) (w441061 : RingHom.ker (algebraMap R S) ≤ RingHom.ker ev) :
    ∃ ψ : S →+* k, ψ.comp (algebraMap R S) = ev := by
  have : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev w000881
  obtain ⟨Q, hQ, w686241⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker ev) w441061
  have := hQ
  let : Field (S ⧸ Q) := Ideal.Quotient.field Q
  let e₁ : R ⧸ Q.comap (algebraMap R S) ≃+* k :=
    (Ideal.quotEquivOfEq w686241).trans (RingHom.quotientKerEquivOfSurjective w000881)
  have he₁ : ∀ r : R, e₁.symm (ev r) = Ideal.Quotient.mk _ r := fun r => by
    rw [RingEquiv.symm_apply_eq]
    rfl
  let g : k →+* S ⧸ Q := (Ideal.quotientMap Q (algebraMap R S) le_rfl).comp e₁.symm.toRingHom
  have hg : g.IsIntegral :=
    RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ e₁.symm.surjective)
      (RingHom.IsIntegral.quotient _ fun x => Algebra.IsIntegral.isIntegral x)
  let e := RingEquiv.ofBijective g (IsAlgClosed.ringHom_bijective_of_isIntegral g hg)
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun r => ?_⟩
  change e.symm (Ideal.Quotient.mk Q (algebraMap R S r)) = ev r
  rw [RingEquiv.symm_apply_eq]
  change _ = Ideal.quotientMap Q (algebraMap R S) le_rfl (e₁.symm (ev r))
  rw [he₁, Ideal.quotientMap_mk]

theorem w513959 {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    {s : ℕ} (z : Fin s → A) (hz : AlgebraicIndependent ℂ z)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) A) (P : A)
    (μ : Polynomial (MvPolynomial (Fin s) ℂ)) (hμ : Polynomial.eval₂ (MvPolynomial.aeval z).toRingHom P μ = 0)
    (hirr : Irreducible (μ.map (algebraMap (MvPolynomial (Fin s) ℂ) (FractionRing (MvPolynomial (Fin s) ℂ))))) :
    ∃ h : MvPolynomial (Fin s) ℂ, h ≠ 0 ∧ ∀ z₀ : Fin s → ℂ, MvPolynomial.eval z₀ h ≠ 0 → ∀ p₀ : ℂ,
      (μ.map (MvPolynomial.eval z₀)).eval p₀ = 0 → ∃ φ : A →ₐ[ℂ] ℂ, (∀ i, φ (z i) = z₀ i) ∧ φ P = p₀ := by
  classical
  set ι : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A := MvPolynomial.aeval z with w517149
  have hι : Function.Injective ι := hz
  let _ : Algebra (MvPolynomial (Fin s) ℂ) A := ι.toRingHom.toAlgebra
  have w814170 : ∀ a : A, IsAlgebraic (MvPolynomial (Fin s) ℂ) a := fun a =>
    IsAlgebraic.of_ringHom_of_comp_eq
      (hz.aevalEquiv.toRingEquiv.toRingHom : MvPolynomial (Fin s) ℂ →+* Algebra.adjoin ℂ (Set.range z))
      (RingHom.id A) (halg.isAlgebraic a) hz.aevalEquiv.surjective Function.injective_id
      (RingHom.ext fun p => hz.algebraMap_aevalEquiv p)
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  choose y hy0 w110784 using fun a : A => (w814170 a).exists_integral_multiple
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  refine ⟨μ.leadingCoeff * ∏ t ∈ T, y t, mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hμ0)
    (Finset.prod_ne_zero_iff.2 fun t _ => hy0 t), ?_⟩
  set h := μ.leadingCoeff * ∏ t ∈ T, y t
  have w767044 : h ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hμ0)
    (Finset.prod_ne_zero_iff.2 fun t _ => hy0 t)
  intro z₀ hz₀ p₀ hp₀
  obtain ⟨j, hj⟩ : ∃ j : Localization.Away h →+* Localization.Away (ι h),
      ∀ b, j (algebraMap _ _ b) = algebraMap A _ (ι b) :=
    ⟨IsLocalization.Away.lift h (g := (algebraMap A (Localization.Away (ι h))).comp ι.toRingHom)
      (IsLocalization.Away.algebraMap_isUnit (ι h)), fun b => IsLocalization.Away.lift_eq _ _ _⟩
  obtain ⟨w882657, w842898⟩ : ∃ w882657 : Localization.Away h →+* ℂ,
      ∀ b, w882657 (algebraMap _ _ b) = MvPolynomial.eval z₀ b :=
    ⟨IsLocalization.Away.lift h (g := MvPolynomial.eval z₀) hz₀.isUnit,
      fun b => IsLocalization.Away.lift_eq _ _ _⟩
  let w563048 := algebraMap A (Localization.Away (ι h)) P
  let _ : Algebra (Polynomial (Localization.Away h)) (Localization.Away (ι h)) :=
    (Polynomial.eval₂RingHom j w563048).toAlgebra
  have w042637 : ∀ r, algebraMap (Polynomial (Localization.Away h)) (Localization.Away (ι h)) r =
      r.eval₂ j w563048 := fun _ => rfl
  have hC : ∀ b, algebraMap (Polynomial (Localization.Away h)) (Localization.Away (ι h))
      (Polynomial.C (algebraMap _ _ b)) = algebraMap A _ (ι b) := by
    intro b
    rw [w042637, Polynomial.eval₂_C, hj]
  have hunit : ∀ b, IsUnit (algebraMap (MvPolynomial (Fin s) ℂ) (Localization.Away h) b) →
      ∃ r, algebraMap (Polynomial (Localization.Away h)) (Localization.Away (ι h)) r *
        algebraMap A _ (ι b) = 1 := by
    intro b hb
    refine ⟨Polynomial.C ↑hb.unit⁻¹, ?_⟩
    rw [w042637, Polynomial.eval₂_C, ← hj, ← map_mul, hb.val_inv_mul, map_one]
  have hintA : ∀ a : A, IsIntegral (Polynomial (Localization.Away h))
      (algebraMap A (Localization.Away (ι h)) a) := by
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (T : Set A) := hT ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem t ht =>
      have w500833 : IsIntegral (Polynomial (Localization.Away h))
          (algebraMap A (Localization.Away (ι h)) (y t • t)) :=
        (w110784 t).map_of_comp_eq (Polynomial.C.comp (algebraMap (MvPolynomial (Fin s) ℂ) (Localization.Away h))) _
          (RingHom.ext fun b => hC b)
      obtain ⟨r, hr⟩ := hunit (y t) (IsLocalization.Away.isUnit_of_dvd h
        (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem y ht) _))
      refine IsIntegral.of_mul_unit hr ?_
      rw [← map_mul, mul_comm]
      exact w500833
    | algebraMap c =>
      have : algebraMap A (Localization.Away (ι h)) (algebraMap ℂ A c) =
          algebraMap (Polynomial (Localization.Away h)) _
            (Polynomial.C (algebraMap _ _ (MvPolynomial.C c : MvPolynomial (Fin s) ℂ))) := by
        rw [hC, w517149, MvPolynomial.aeval_C]
      rw [this]
      exact isIntegral_algebraMap
    | add a b _ _ ha hb =>
      rw [map_add _ a b]
      exact ha.add hb
    | mul a b _ _ ha hb =>
      rw [map_mul _ a b]
      exact ha.mul hb
  have hint : Algebra.IsIntegral (Polynomial (Localization.Away h)) (Localization.Away (ι h)) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (ι h)) x
    dsimp only
    obtain ⟨r, hr⟩ := hunit (h ^ n) (by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit h).pow n)
    rw [map_pow ι] at hr
    refine IsIntegral.of_mul_unit hr ?_
    convert hintA a using 1
    exact IsLocalization.mk'_spec _ _ _
  let ev : Polynomial (Localization.Away h) →+* ℂ := Polynomial.eval₂RingHom w882657 p₀
  have w887566 : ∀ b, ev (Polynomial.C (algebraMap _ _ b)) = MvPolynomial.eval z₀ b := by
    intro b
    simp [ev, w842898]
  have hsurj : Function.Surjective ev := fun c =>
    ⟨_, (w887566 (MvPolynomial.C c)).trans (MvPolynomial.eval_C c)⟩
  have w877092 : Function.Injective (algebraMap (MvPolynomial (Fin s) ℂ) (Localization.Away h)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors w767044)
  have : IsDomain (Localization.Away h) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors w767044)
  have hℓ : IsUnit (algebraMap (MvPolynomial (Fin s) ℂ) (Localization.Away h) μ.leadingCoeff) :=
    IsLocalization.Away.isUnit_of_dvd h (dvd_mul_right _ _)
  set μ' := Polynomial.C (↑hℓ.unit⁻¹ : Localization.Away h) *
    μ.map (algebraMap _ (Localization.Away h)) with hμ'
  have w295639 : μ'.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by
    rw [Polynomial.leadingCoeff_map_of_injective w877092, hℓ.val_inv_mul])
  have w137128 : μ'.degree = μ.degree := by
    rw [hμ', Polynomial.degree_C_mul (Units.ne_zero _),
      Polynomial.degree_map_eq_of_injective w877092]
  have w449611 : ev μ' = 0 := by
    change Polynomial.eval₂ w882657 p₀ μ' = 0
    rw [hμ', Polynomial.eval₂_mul, Polynomial.eval₂_map,
      show w882657.comp (algebraMap _ _) = MvPolynomial.eval z₀ from RingHom.ext w842898,
      ← Polynomial.eval_map (MvPolynomial.eval z₀), hp₀, mul_zero]
  have w393835 : algebraMap _ (Localization.Away (ι h)) μ' = 0 := by
    rw [w042637, hμ', Polynomial.eval₂_mul, Polynomial.eval₂_map,
      show j.comp (algebraMap _ _) = (algebraMap A _).comp ι.toRingHom from RingHom.ext hj,
      ← Polynomial.hom_eval₂, hμ, map_zero, mul_zero]
  have w441061 : RingHom.ker (algebraMap (Polynomial (Localization.Away h)) (Localization.Away (ι h))) ≤
      RingHom.ker ev := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    have w157548 := Polynomial.modByMonic_add_div f μ'
    set r := f.modByMonic μ'
    have hr0 : algebraMap _ (Localization.Away (ι h)) r = 0 := by
      rw [← w157548, map_add (algebraMap _ (Localization.Away (ι h))),
        map_mul (algebraMap _ (Localization.Away (ι h))), w393835, zero_mul, add_zero] at hf
      exact hf
    suffices r = 0 by
      rw [← w157548, map_add ev, map_mul ev, w449611, zero_mul, add_zero, this, map_zero]
    by_contra w421475
    have w376120 := IsFractionRing.injective A (FractionRing A)
    have w251451 := IsFractionRing.injective (MvPolynomial (Fin s) ℂ)
      (FractionRing (MvPolynomial (Fin s) ℂ))
    obtain ⟨κ, hκ⟩ : ∃ κ : FractionRing (MvPolynomial (Fin s) ℂ) →+* FractionRing A,
        ∀ b, κ (algebraMap _ _ b) = algebraMap A _ (ι b) :=
      ⟨IsFractionRing.lift (g := (algebraMap A (FractionRing A)).comp ι.toRingHom)
        (w376120.comp hι), fun b => IsFractionRing.lift_algebraMap _ _⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : Localization.Away h →+* FractionRing (MvPolynomial (Fin s) ℂ),
        ∀ b, σ (algebraMap _ _ b) = algebraMap _ _ b :=
      ⟨IsLocalization.Away.lift h (g := algebraMap _ (FractionRing (MvPolynomial (Fin s) ℂ)))
        ((map_ne_zero_iff _ w251451).2 w767044).isUnit, fun b => IsLocalization.Away.lift_eq _ _ _⟩
    have w277113 : ι h ≠ 0 := fun e => w767044 (hι (by rw [e, map_zero]))
    obtain ⟨τ, hτ⟩ : ∃ τ : Localization.Away (ι h) →+* FractionRing A,
        ∀ a, τ (algebraMap _ _ a) = algebraMap A _ a :=
      ⟨IsLocalization.Away.lift (ι h) (g := algebraMap A (FractionRing A))
        ((map_ne_zero_iff _ w376120).2 w277113).isUnit, fun a => IsLocalization.Away.lift_eq _ _ _⟩
    have hcomm : κ.comp σ = τ.comp j := IsLocalization.ringHom_ext (Submonoid.powers h)
      (RingHom.ext fun b => by simp only [RingHom.comp_apply, hσ, hκ, hj, hτ])
    have w460497 : Function.Injective σ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨⟨b, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) x
      dsimp only at hx ⊢
      have e := congrArg σ (IsLocalization.mk'_spec (Localization.Away h) b m)
      rw [map_mul, hx, zero_mul, hσ, eq_comm, map_eq_zero_iff _ w251451] at e
      rw [e, IsLocalization.mk'_zero]
    let _ : Algebra (FractionRing (MvPolynomial (Fin s) ℂ)) (FractionRing A) := κ.toAlgebra
    have hμK : Polynomial.aeval (algebraMap A (FractionRing A) P)
        (μ.map (algebraMap _ (FractionRing (MvPolynomial (Fin s) ℂ)))) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ (κ.comp _) _ μ = 0
      rw [show κ.comp (algebraMap _ _) = (algebraMap A (FractionRing A)).comp ι.toRingHom from
        RingHom.ext hκ, ← Polynomial.hom_eval₂, hμ, map_zero]
    have w922055 : Polynomial.aeval (algebraMap A (FractionRing A) P) (r.map σ) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ (κ.comp σ) _ r = 0
      rw [hcomm, ← hτ P, ← Polynomial.hom_eval₂, ← w042637, hr0, map_zero]
    have w795580 := Polynomial.degree_le_of_dvd (minpoly.dvd _ _ w922055)
      ((Polynomial.map_ne_zero_iff w460497).2 w421475)
    rw [← minpoly.eq_of_irreducible hirr hμK,
      Polynomial.degree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)),
      Polynomial.degree_map_eq_of_injective w251451,
      Polynomial.degree_map_eq_of_injective w460497] at w795580
    have hlt := Polynomial.degree_modByMonic_lt f w295639
    rw [w137128] at hlt
    exact lt_irrefl _ (w795580.trans_lt hlt)
  obtain ⟨ψ, hψ⟩ := w918010 ev hsurj w441061
  have w920820 : ∀ b, ψ (algebraMap A (Localization.Away (ι h)) (ι b)) = MvPolynomial.eval z₀ b := by
    intro b
    rw [← hC, ← RingHom.comp_apply, hψ, w887566]
  refine ⟨{ ψ.comp (algebraMap A (Localization.Away (ι h))) with commutes' := fun c => ?_ },
    fun i => ?_, ?_⟩
  · change ψ (algebraMap A _ (algebraMap ℂ A c)) = c
    rw [show algebraMap ℂ A c = ι (MvPolynomial.C c) by rw [w517149, MvPolynomial.aeval_C], w920820,
      MvPolynomial.eval_C]
  · change ψ (algebraMap A _ (z i)) = z₀ i
    rw [show z i = ι (MvPolynomial.X i) by rw [w517149, MvPolynomial.aeval_X], w920820,
      MvPolynomial.eval_X]
  · change ψ (algebraMap A _ P) = p₀
    rw [show algebraMap A (Localization.Away (ι h)) P =
      algebraMap (Polynomial (Localization.Away h)) _ Polynomial.X from
        (Polynomial.eval₂_X _ _).symm, ← RingHom.comp_apply, hψ]
    simp [ev]

end w439130.w056416
