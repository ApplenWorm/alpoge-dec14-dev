module
public import P.M17694

@[expose] public section

noncomputable section
namespace w439130.V.v878938.w657308
open MvPolynomial w439130.V.v878938.w657308.v811615 w439130.V.v878938.w657308.Field

variable {S : System} {lead : S.B → S.σ}

theorem w208544 (hl : S.w892719 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) [p.IsPrime]
    [CharZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))]
    (hp : p ∈ ((w709150 S) lead).minimalPrimes) (hΔ : (w715026 S).det ∉ p) :
    (w567480 S) lead p ((algebraMap (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p)
      (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))).comp (Ideal.Quotient.mk p)) where
  w157087 := hl
  minimal := hp
  w260363 := hΔ
  ker r := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  w348245 y := by
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) hb, h⟩

def w033786 (hl : S.w892719 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((w709150 S) lead).minimalPrimes) (hΔ : (w715026 S).det ∉ p) : S.v827334 lead :=
  haveI : p.IsPrime := hp.1.1
  haveI := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (w208544 hl p hp hΔ).v452872

theorem w899711 (hl : S.w892719 lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((w709150 S) lead).minimalPrimes) (hΔ : (w715026 S).det ∉ p) {F : Type} [Field F]
    [CharZero F] (x : S.σ ⊕ S.ν → F) (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range (w033786 hl p hp hΔ).X) →ₐ[ℚ] F,
      ∀ l, φ ((w033786 hl p hp hΔ).gen l) = x l :=
  have : p.IsPrime := hp.1.1
  have := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (w208544 hl p hp hΔ).w026673 x hx

end w439130.V.v878938.w657308

namespace w439130.V.v878938
open MvPolynomial w439130.V.v878938.w657308.v811615 w439130.V.v878938.w657308 w439130.V.v878938.w657308.Field

theorem v932612 : w657308 := by
  intro S lead hl
  let T : Set (Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) :=
    {p | p ∈ ((w709150 S) lead).minimalPrimes ∧ (w715026 S).det ∉ p}
  have hT : T.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).subset fun p hp => hp.1
  have := hT.to_subtype
  let e : Fin (Nat.card T) ≃ T := (Finite.equivFin T).symm
  refine ⟨Nat.card T, fun j => w033786 hl (e j).1 (e j).2.1 (e j).2.2, ?_⟩
  intro F _ _ x v hx hn
  have hI : (w709150 S) lead ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [w709150, Ideal.span_le]
    rintro r (⟨i, rfl⟩ | ⟨s, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, (w135711 S)]
      exact hx.1 i
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [hn.2 s]
  have : (RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hpk⟩ := Ideal.exists_minimalPrimes_le hI
  have hΔ : (w715026 S).det ∉ p := by
    intro h
    apply hx.2.1
    have := hpk h
    rwa [RingHom.mem_ker, (w760376 S)] at this
  obtain ⟨j, hj⟩ := e.surjective ⟨p, hp, hΔ⟩
  refine ⟨j, ?_⟩
  have hle : (e j).1 ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [hj]; exact hpk
  exact w899711 hl (e j).1 (e j).2.1 (e j).2.2 x hle

end w439130.V.v878938
