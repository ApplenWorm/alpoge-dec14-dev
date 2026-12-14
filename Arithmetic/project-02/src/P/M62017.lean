import P.M67895

namespace w439130.w906888
open Polynomial

private theorem w447537 {A : Type} [CommRing A] [IsJacobsonRing A] {n : ℕ}
    (h : ∀ M : Ideal A, M.IsMaximal → ∃ g : Fin (n + 1) → A, Ideal.span (Set.range g) = M)
    (N : Ideal A[X]) (hN : N.IsMaximal) :
    ∃ g : Fin (n + 2) → A[X], Ideal.span (Set.range g) = N := by
  have hM : (N.comap (C : A →+* A[X])).IsMaximal :=
    _root_.Polynomial.isMaximal_comap_C_of_isJacobsonRing N
  obtain ⟨g, hg⟩ := h _ hM
  let _ : Field (A ⧸ N.comap (C : A →+* A[X])) := Ideal.Quotient.field _
  let φ : A[X] →+* (A ⧸ N.comap (C : A →+* A[X]))[X] := mapRingHom (Ideal.Quotient.mk _)
  have hφ : Function.Surjective φ := map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (N.map φ)).principal
  obtain ⟨f, rfl⟩ := hφ q
  have w441061 : RingHom.ker φ ≤ Ideal.span (Set.range (C ∘ g)) := by
    intro x hx
    rw [Set.range_comp, ← Ideal.map_span, hg]
    refine Ideal.mem_map_C_iff.2 fun k => ?_
    rw [RingHom.mem_ker] at hx
    have hk := congrArg (fun y => Polynomial.coeff y k) hx
    simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using hk
  have w226095 : Ideal.span (Set.range (C ∘ g)) ≤ N := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : g i ∈ N.comap (C : A →+* A[X]) := hg ▸ Ideal.subset_span ⟨i, rfl⟩
    exact hi
  have hfN : f ∈ N := by
    have hf : φ f ∈ N.map φ := by rw [hq]; exact Submodule.mem_span_singleton_self _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hφ] at hf
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    exact N.add_mem hy (w226095 (w441061 hz))
  refine ⟨Fin.cons f (C ∘ g), ?_⟩
  rw [Fin.range_cons, Ideal.span_insert]
  apply le_antisymm
  · refine sup_le ?_ w226095
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hfN
  · intro x hx
    have w827762 : φ x ∈ N.map φ := Ideal.mem_map_of_mem φ hx
    rw [hq] at w827762
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 w827762
    obtain ⟨c', rfl⟩ := hφ c
    have hdiff : x - c' * f ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, ← smul_eq_mul, hc, sub_self]
    rw [show x = c' * f + (x - c' * f) by ring]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
      (w441061 hdiff)

private theorem w386378 : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.2 fun P hP => ?_
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) bot_le
    have hu := Ideal.mem_jacobson_bot.1 hx x
    rw [Ideal.mem_bot]
    rcases Int.isUnit_iff.1 hu with h1 | h1 <;> nlinarith
  · have : P.IsMaximal := _root_.IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem w392718 (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ))
    (hM : M.IsMaximal) :
    ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M := by
  induction r with
  | zero =>
    have : IsPrincipalIdealRing (MvPolynomial (Fin 0) ℤ) :=
      IsPrincipalIdealRing.of_surjective (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 0) ℤ)
        (MvPolynomial.C_surjective (Fin 0))
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal M).principal
    exact ⟨fun _ => a, by rw [Set.range_const, ha]⟩
  | succ n ih =>
    have := w386378
    let e := (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv
    have hN : (M.comap e.symm).IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
    obtain ⟨g, hg⟩ := w447537 ih _ hN
    refine ⟨fun i => e.symm (g i), ?_⟩
    rw [show Set.range (fun i => e.symm (g i)) = e.symm '' Set.range g from Set.range_comp _ _,
      ← Ideal.map_span, hg, Ideal.map_comap_of_surjective _ e.symm.surjective]

theorem w924042 : w196673 :=
  fun r M _ hM _ _ => w392718 r M hM

end w439130.w906888
