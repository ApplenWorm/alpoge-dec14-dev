import Mathlib

noncomputable section

namespace w439130.w902588.w647378.w453216

open MvPolynomial

theorem w944806 {k B Ω : Type} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [Field Ω] [Algebra k Ω] (q : LTSeries (PrimeSpectrum B))
    (φ : B ⧸ q.head.asIdeal →ₐ[k] Ω) (hφ : Function.Injective φ) :
    (q.length : Cardinal) ≤ Algebra.trdeg k Ω := by
  let P := q.head.asIdeal
  have : Algebra.FiniteType k (B ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ_surjective k P)
  have : Nontrivial (B ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr q.head.isPrime.ne_top
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg k (B ⧸ P)
  have hle : ∀ j, P ≤ (q j).asIdeal := fun j => (PrimeSpectrum.asIdeal_le_asIdeal _ _).2 (q.head_le j)
  have hprime : ∀ j, ((q j).asIdeal.map (Ideal.Quotient.mk P)).IsPrime := fun j =>
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hle j)
  have hcomap : ∀ j, ((q j).asIdeal.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) =
      (q j).asIdeal := fun j => by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact sup_eq_left.mpr (hle j)
  have hlen : q.length ≤ s := by
    let : Algebra (MvPolynomial (Fin s) k) (B ⧸ P) := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin s) k) (B ⧸ P) := ⟨hgi⟩
    let c : LTSeries (PrimeSpectrum (MvPolynomial (Fin s) k)) :=
      LTSeries.mk q.length
        (fun j => have := hprime j
          ⟨((q j).asIdeal.map (Ideal.Quotient.mk P)).under (MvPolynomial (Fin s) k), inferInstance⟩)
        (by
          intro i j hij
          rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
          have := hprime i
          apply Ideal.IsIntegral.under_lt_under
          have hq : (q i).asIdeal < (q j).asIdeal :=
            (PrimeSpectrum.asIdeal_lt_asIdeal _ _).2 (q.strictMono hij)
          refine lt_of_le_of_ne (Ideal.map_mono hq.le) fun h => hq.ne ?_
          rw [← hcomap i, ← hcomap j, h])
    have hc := Order.LTSeries.length_le_krullDim c
    have hdim : Order.krullDim (PrimeSpectrum (MvPolynomial (Fin s) k)) = (s : WithBot ℕ∞) := by
      change ringKrullDim (MvPolynomial (Fin s) k) = _
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hdim] at hc
    exact_mod_cast hc
  have hind : AlgebraicIndependent k (fun i => φ (g (X i))) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have : MvPolynomial.aeval (fun i => φ (g (X i))) = φ.comp g := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    rw [this, AlgHom.coe_comp]
    exact hφ.comp hg
  have w592256 := hind.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at w592256
  calc (q.length : Cardinal) ≤ s := by exact_mod_cast hlen
    _ ≤ _ := w592256

end w439130.w902588.w647378.w453216
