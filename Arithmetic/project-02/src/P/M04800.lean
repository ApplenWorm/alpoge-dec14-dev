import P.M26656

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : w209440 k d}

private theorem w856804 {F : ℂ[X][X]} (hF : F.Monic) (h0 : F.natDegree ≠ 0) (hi : Irreducible F) :
    ∀ᶠ T in cofinite, (F.map (evalRingHom T)).Separable := by
  let ι := algebraMap ℂ[X] (FractionRing ℂ[X])
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hs : (F.map ι).Separable := (hF.irreducible_iff_irreducible_map_fraction_map.1 hi).separable
  have hr : F.resultant F.derivative ≠ 0 := fun h => resultant_ne_zero _ _ hs (by
    rw [derivative_map, natDegree_map_eq_of_injective hι, natDegree_map_eq_of_injective hι, resultant_map_map, h,
      map_zero])
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant F F.derivative le_rfl le_rfl (Or.inl h0)
  refine (finite_setOfPred_isRoot hr).subset fun T hT => by_contra fun w713276 => hT ?_
  have h := congrArg (Polynomial.map (evalRingHom T)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at h
  refine ⟨C (evalRingHom T (F.resultant F.derivative))⁻¹ * p.map (evalRingHom T),
    C (evalRingHom T (F.resultant F.derivative))⁻¹ * q.map (evalRingHom T), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm (p.map _), mul_comm (q.map _), h, ← C_mul, coe_evalRingHom,
    inv_mul_cancel₀ w713276, C_1]

theorem w878143 (hk : 0 < k) (hφ : w371391 k φ.1) (hf : w371391 (k + 1) f.1) (hu : v294300 u.1 φ f = 0) :
    ∀ᶠ T in cofinite, (u.F T).Separable := by
  have w441061 : RingHom.ker (subst φ f) = Ideal.span {w661581 u} := Ideal.ext fun P => by
    rw [RingHom.mem_ker, w346508 hk hφ hf hu, Ideal.mem_span_singleton]
  have hp : Prime (w661581 u) :=
    (Ideal.span_singleton_prime (w066519 hk u).ne_zero).1 (w441061 ▸ RingHom.ker_isPrime _)
  simpa only [w532943] using w856804 (w066519 hk u)
    ((w575817 hk u).trans_ne hk.ne') hp.irreducible

end w439130.w705092.w742786
