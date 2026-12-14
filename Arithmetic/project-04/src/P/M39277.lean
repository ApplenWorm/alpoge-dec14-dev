import P.M19428
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.C
open scoped TensorProduct
noncomputable section

variable {κ E L : Type} [Field κ] [Field E] [Field L] [Algebra κ E] [Algebra κ L]
theorem w284088 (p : Ideal (E ⊗[κ] L)) [p.IsPrime] : Algebra.trdeg E ((E ⊗[κ] L) ⧸ p) ≤ Algebra.trdeg κ L := by
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis κ L
  let B := (E ⊗[κ] L) ⧸ p
  let φ : L →ₐ[κ] B := (Ideal.Quotient.mkₐ κ p).comp Algebra.TensorProduct.includeRight
  let R := Algebra.adjoin E (Set.range fun i : b => φ i)
  have hm : ∀ x ∈ Algebra.adjoin κ (Set.range (Subtype.val : b → L)), φ x ∈ R := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r => rw [φ.commutes, IsScalarTower.algebraMap_apply κ E B]; exact R.algebraMap_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  let f : Algebra.adjoin κ (Set.range (Subtype.val : b → L)) →+* R :=
    (φ.toRingHom.comp (Subalgebra.val _).toRingHom).codRestrict R fun x => hm x x.2
  haveI : Algebra.IsAlgebraic R B := ⟨fun x => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact isAlgebraic_zero
    | add a b h1 h2 => rw [map_add]; exact h1.add h2
    | tmul r g =>
      have e : r ⊗ₜ[κ] g = algebraMap E (E ⊗[κ] L) r * (1 : E) ⊗ₜ[κ] g := by simp
      rw [e, map_mul]
      exact (isAlgebraic_algebraMap (⟨_, R.algebraMap_mem r⟩ : R)).mul
        ((hb.isAlgebraic.isAlgebraic g).ringHom_of_comp_eq f φ.toRingHom
          (fun x y h => Subtype.ext (φ.toRingHom.injective (congrArg Subtype.val h))) rfl)⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range fun i : b => φ i)).trans
    (Cardinal.mk_range_le.trans hb.cardinalMk_eq_trdeg.le)

theorem w930390 {T : Type} [CommRing T] [Algebra E T] (p q : Ideal T) [p.IsPrime] [q.IsPrime] (h : p < q) :
    Algebra.trdeg E (T ⧸ q) + 1 ≤ Algebra.trdeg E (T ⧸ p) := by
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis E (T ⧸ q)
  let f : (T ⧸ p) →ₐ[E] (T ⧸ q) := Ideal.Quotient.factorₐ E h.le
  choose y hy using fun i : b => Ideal.Quotient.mk_surjective (i : T ⧸ q)
  let x : b → T ⧸ p := fun i => Ideal.Quotient.mk p (y i)
  have e : f ∘ x = Subtype.val := funext hy
  have hx : AlgebraicIndependent E x := AlgebraicIndependent.of_comp f (e ▸ hb.1)
  obtain ⟨z, hz, hz'⟩ := SetLike.exists_of_lt h
  have ht : Transcendental (Algebra.adjoin E (Set.range x)) (Ideal.Quotient.mk p z) := fun ha => by
    obtain ⟨⟨r, hr⟩, h0, c, hc⟩ := ha.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 hz'))
    have hr' := hr
    rw [Algebra.adjoin_range_eq_range_aeval] at hr'
    obtain ⟨P, rfl⟩ := hr'
    have h1 : f (MvPolynomial.aeval x P) = 0 := by
      rw [show MvPolynomial.aeval x P = _ from hc, map_mul,
        show f (Ideal.Quotient.mk p z) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hz, zero_mul]
    rw [MvPolynomial.comp_aeval_apply] at h1
    obtain rfl := (e ▸ hb.1 : AlgebraicIndependent E (f ∘ x)).eq_zero_of_aeval_eq_zero P h1
    exact h0 (Subtype.ext (map_zero _))
  have := ((hx.option_iff_transcendental _).2 ht).cardinalMk_le_trdeg
  rwa [Cardinal.mk_option, hb.cardinalMk_eq_trdeg] at this

theorem w795226 {t : ℕ} (ht : Algebra.trdeg κ L ≤ t) : w964388 (E ⊗[κ] L) t := by
  have h : ∀ p : Ideal (E ⊗[κ] L), p.IsPrime → ∃ n : ℕ, Algebra.trdeg E ((E ⊗[κ] L) ⧸ p) = n := fun p _ =>
    Cardinal.lt_aleph0.1 (((w284088 p).trans ht).trans_lt Cardinal.natCast_lt_aleph0)
  refine ⟨fun p => (Algebra.trdeg E ((E ⊗[κ] L) ⧸ p)).toNat, fun p hp => ?_, fun p q hp hq hlt => ?_⟩
  · have := (w284088 p).trans ht
    obtain ⟨n, hn⟩ := h p hp
    simp only [hn, Cardinal.toNat_natCast] at this ⊢
    exact_mod_cast this
  · have := w930390 (E := E) p q hlt
    obtain ⟨n, hn⟩ := h p hp
    obtain ⟨m, hm⟩ := h q hq
    simp only [hn, hm, Cardinal.toNat_natCast] at this ⊢
    exact_mod_cast this

end
end w955610.C
