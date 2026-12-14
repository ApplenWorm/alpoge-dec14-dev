import P.M20098

noncomputable section

open Module Filter IntermediateField
open scoped algebraAdjoinAdjoin

namespace w439130.w705092.Field.w084354

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w808404 {φ : K} (hφ : Transcendental k φ) {σ : Type} {b : σ → K}
    (hb : LinearIndependent k⟮φ⟯ b) : LinearIndependent k fun p : ℕ × σ => φ ^ p.1 * b p.2 := by
  have h : LinearIndependent k fun a : ℕ => AdjoinSimple.gen k φ ^ a := .of_comp k⟮φ⟯.val.toLinearMap (by
    convert (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval φ).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hφ)) using 1
    ext a
    simp [Polynomial.aeval_monomial])
  simpa [Algebra.smul_def] using linearIndependent_smul h hb

theorem w707821 [PerfectField k] (c : v251379) {φ : K} (hφ : Transcendental k φ)
    [FiniteDimensional k⟮φ⟯ K] : ∃ s : ℕ, ∀ m, FiniteDimensional k (w146028 k φ (m + s)) →
      m * finrank k⟮φ⟯ K ≤ finrank k (w146028 k φ (m + s)) := by
  obtain ⟨b, hb, hi⟩ := w861533 hφ
  obtain ⟨-, -, -, hL, hE⟩ := c k K φ hφ ‹_›
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => hE (b i) ((hi _).2 (Submodule.subset_span ⟨i, rfl⟩))).exists
  have h0 : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
  have it (t : K) : IsIntegral (Algebra.adjoin k {t}) t := (w856997 t t).2 fun _ _ => id
  refine ⟨s, fun m _ => ?_⟩
  have hm (p : Fin m × Fin (finrank k⟮φ⟯ K)) : φ ^ p.1.1 * b p.2 ∈ w146028 k φ (m + s) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le p.1.2.le
    refine (hL _ _).2 ⟨((it φ).pow _).mul ((hL _ _).1 (hs _)).1, ?_⟩
    convert ((it φ⁻¹).pow d).mul ((hL _ _).1 (hs p.2)).2 using 1
    rw [pow_add, congrArg (φ ^ ·) hd, inv_pow, pow_add]
    field_simp
  have hl : LinearIndependent k fun p : Fin m × Fin (finrank k⟮φ⟯ K) => φ ^ p.1.1 * b p.2 :=
    (w808404 hφ ((LinearIndependent.iff_fractionRing _ k⟮φ⟯).1 hb)).comp (Prod.map Fin.val id)
      (Fin.val_injective.prodMap Function.injective_id)
  simpa [finrank_span_eq_card hl] using Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hm))

theorem w025467 : w695735 := by
  intro c k K _ _ _ _ φ hφ _
  obtain ⟨s, hs⟩ := w945804 c hφ
  obtain ⟨r, hr⟩ := w707821 c hφ
  refine ⟨(s * finrank k⟮φ⟯ K + r * finrank k⟮φ⟯ K : ℕ), fun m => ?_⟩
  have h1 : m * finrank k⟮φ⟯ K ≤ finrank k (w146028 k φ m) + r * finrank k⟮φ⟯ K := by
    obtain h | h := le_total m r
    · exact le_add_left (Nat.mul_le_mul_right _ h)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact (add_mul d r _).trans_le (Nat.add_le_add_right (hr d (hs _).1) _)
  have h2 := (hs m).2
  rw [add_mul] at h2
  rw [← Nat.cast_mul, abs_le]
  omega

end w439130.w705092.Field.w084354
