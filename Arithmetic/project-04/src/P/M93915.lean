import P.M39371
import P.M37035
import P.M88644

namespace w439130.w705092.Cone

open MvPolynomial w439130.V.w618655

private theorem w495387 {A B M : Type*} [CommRing A]
    [CommRing B] [IsDomain B] [Field M] [IsAlgClosed M] [Algebra A B] [Algebra.IsIntegral A B]
    (hinj : Function.Injective (algebraMap A B)) (ρ₀ : A →+* M) :
    ∃ ρ : B →+* M, ρ.comp (algebraMap A B) = ρ₀ := by
  classical
  set P := RingHom.ker ρ₀
  have : P.IsPrime := RingHom.ker_isPrime ρ₀
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  have : Q.IsPrime := hQ
  have : Q.LiesOver P := ⟨hQP.symm⟩
  let : Algebra (A ⧸ P) M := ρ₀.kerLift.toAlgebra
  have : Module.IsTorsionFree (A ⧸ P) M :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective ρ₀)
  have : Module.IsTorsionFree (A ⧸ P) (B ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  let σ : (B ⧸ Q) →ₐ[A ⧸ P] M := IsAlgClosed.lift
  refine ⟨σ.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 : Ideal.Quotient.mk Q (algebraMap A B a) =
      algebraMap (A ⧸ P) (B ⧸ Q) (Ideal.Quotient.mk P a) :=
    (Ideal.Quotient.algebraMap_mk_of_liesOver Q P a).symm
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, σ.commutes]
  exact RingHom.kerLift_mk ρ₀ a

private theorem w311209 {σ K : Type*} [CommRing K] (x : K) (y : σ → K)
    (H : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x y) H =
      Polynomial.eval₂ (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom x (optionEquivLeft ℤ σ H) := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval₂_add]
  | mul_X p i hp =>
    cases i <;> simp [hp, optionEquivLeft_X_some, optionEquivLeft_X_none]

theorem w203561 : w758628 := by
  intro n K E _ _ _ _ _ τ t hτ
  classical
  let ι : MvPolynomial (Fin n) ℤ →+* K := (aeval τ : MvPolynomial (Fin n) ℤ →ₐ[ℤ] K).toRingHom
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : aeval τ (map (algebraMap ℤ ℚ) c) = aeval τ (0 : MvPolynomial (Fin n) ℚ) := by
      rw [aeval_map_algebraMap, map_zero]; exact hc
    have h1 := hτ h0
    exact map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (by rw [h1, map_zero])
  let ρ₀ : MvPolynomial (Fin n) ℤ →+* E := (aeval t : MvPolynomial (Fin n) ℤ →ₐ[ℤ] E).toRingHom
  let P := RingHom.ker ρ₀
  have : P.IsPrime := RingHom.ker_isPrime ρ₀
  let R := Localization.AtPrime P
  have hP : ∀ s : P.primeCompl, (s : MvPolynomial (Fin n) ℤ) ≠ 0 := fun s h =>
    s.2 (by rw [h]; exact P.zero_mem)
  let φ : R →+* E := IsLocalization.lift (M := P.primeCompl) (g := ρ₀) fun s =>
    isUnit_iff_ne_zero.mpr fun h => s.2 h
  let ψ : R →+* K := IsLocalization.lift (M := P.primeCompl) (g := ι) fun s =>
    isUnit_iff_ne_zero.mpr fun h => hP s (hι (by rw [h, map_zero]))
  have w776005 : ψ.comp (algebraMap _ R) = ι := IsLocalization.lift_comp _
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
    rw [IsLocalization.lift_mk'_spec] at hr
    have ha : a = 0 := hι (by rw [hr, mul_zero, map_zero])
    subst ha
    exact IsLocalization.mk'_zero s
  let A : Subring K :=
    { carrier := {y | ψ.IsIntegralElem y}
      mul_mem' := fun hx hy => RingHom.IsIntegralElem.mul ψ hx hy
      add_mem' := fun hx hy => RingHom.IsIntegralElem.add ψ hx hy
      zero_mem' := by simpa using ψ.isIntegralElem_map (x := 0)
      one_mem' := by simpa using ψ.isIntegralElem_map (x := 1)
      neg_mem' := fun hx => RingHom.IsIntegralElem.neg ψ hx }
  let j : R →+* A := ψ.codRestrict A fun _ => ψ.isIntegralElem_map
  have hj : Function.Injective j := fun a b h => hψ (congrArg Subtype.val h)
  let : Algebra R A := j.toAlgebra
  have : Algebra.IsIntegral R A := ⟨fun y => by
    obtain ⟨p, w527694, hp⟩ := y.2
    refine ⟨p, w527694, Subtype.val_injective ?_⟩
    have h := Polynomial.hom_eval₂ p j (A.subtype) y
    have hc : (A.subtype).comp j = ψ := rfl
    rw [hc] at h
    change (A.subtype) (Polynomial.eval₂ j y p) = (A.subtype) 0
    rw [h, map_zero]
    exact hp⟩
  obtain ⟨ρ, hρ⟩ := w495387 hj φ
  refine ⟨⟨A, ρ⟩, fun l => ?_, fun e he f hf => ?_⟩
  · have hx : ψ (algebraMap (MvPolynomial (Fin n) ℤ) R (X l)) = τ l := by
      rw [← RingHom.comp_apply, w776005]; simp [ι]
    have hmem : τ l ∈ A := hx ▸ ψ.isIntegralElem_map
    refine ⟨hmem, ?_⟩
    have hsub : (⟨τ l, hmem⟩ : A) = algebraMap R A (algebraMap (MvPolynomial (Fin n) ℤ) R (X l)) := Subtype.ext hx.symm
    simp only [w267866.val, hmem, ↓reduceDIte]
    rw [hsub, ← RingHom.comp_apply, hρ]
    simp [φ, ρ₀]
  · obtain ⟨H, w152520, w954584, w244673⟩ := hf
    let p := optionEquivLeft ℤ (Fin n) H
    have hp0 : p ≠ 0 := fun h => w152520 ((optionEquivLeft ℤ (Fin n)).injective (by rw [map_zero]; exact h))
    have w539633 := (w951798 (Fin n) (Fin n) e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H w954584
    have hcb : v992012 e p.leadingCoeff := w539633.2 _
    have hct : ρ₀ p.leadingCoeff ≠ 0 := fun h =>
      he ⟨_, Polynomial.leadingCoeff_ne_zero.mpr hp0, hcb, h⟩
    let c : P.primeCompl := ⟨p.leadingCoeff, hct⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units R c
    let q := p.map (algebraMap _ R)
    have hlc : q.leadingCoeff = u := by
      rw [hu, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero]
      rw [← hu]; exact u.ne_zero
    refine ⟨Polynomial.C (↑u⁻¹ : R) * q, Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by
      rw [hlc, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map, w776005, ← w311209, w244673,
      mul_zero]

end w439130.w705092.Cone
