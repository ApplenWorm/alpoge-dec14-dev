import P.M96520
import P.M35271
import P.M89411
import P.M34122
import P.M77621
import P.M33063
import P.M38038
import P.M76159
import P.M88644

noncomputable section

namespace w439130.w618655

open MvPolynomial V.w052580 w824234
open MvPolynomial

namespace w113691

theorem w611405 (K : Type) [Field K] [CharZero K] [Countable K] :
    Nonempty (K →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h' : Cardinal.mk s' = Cardinal.mk ℂ :=
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs'
      Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm
  have hle : Cardinal.mk s ≤ Cardinal.mk s' := by
    rw [h', Cardinal.mk_complex]
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hle
  let e : MvPolynomial s ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ (Set.range ((↑) : s → K)) := hs.1.aevalEquiv
  let ψ : Algebra.adjoin ℚ (Set.range ((↑) : s → K)) →+* ℂ :=
    (MvPolynomial.aeval fun i => ((g i : s') : ℂ)).toRingHom.comp e.symm.toRingEquiv.toRingHom
  have h₁ : Function.Injective
      (MvPolynomial.aeval fun i => ((g i : s') : ℂ) : MvPolynomial s ℚ →ₐ[ℚ] ℂ) :=
    hs'.1.comp _ g.injective
  have hψ : Function.Injective ψ := h₁.comp e.symm.injective
  let _ : Algebra (Algebra.adjoin ℚ (Set.range ((↑) : s → K))) ℂ := ψ.toAlgebra
  have : Module.IsTorsionFree (Algebra.adjoin ℚ (Set.range ((↑) : s → K))) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hψ
  have := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[Algebra.adjoin ℚ (Set.range ((↑) : s → K))] ℂ).toRingHom⟩

theorem w814046 {ι : Type} [Countable ι] (P : Ideal (MvPolynomial ι ℚ)) [P.IsPrime] :
    ∃ z : ι → ℂ, ∀ f, aeval z f = 0 ↔ f ∈ P := by
  have : Countable (MvPolynomial ι ℚ) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  have : Countable (MvPolynomial ι ℚ ⧸ P) := Ideal.Quotient.mk_surjective.countable
  have : Countable (FractionRing (MvPolynomial ι ℚ ⧸ P)) :=
    (IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial ι ℚ ⧸ P))).countable
  have : CharZero (MvPolynomial ι ℚ ⧸ P) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have : CharZero (FractionRing (MvPolynomial ι ℚ ⧸ P)) :=
    charZero_of_injective_algebraMap
      (IsFractionRing.injective (MvPolynomial ι ℚ ⧸ P) (FractionRing (MvPolynomial ι ℚ ⧸ P)))
  obtain ⟨e⟩ := w611405 (FractionRing (MvPolynomial ι ℚ ⧸ P))
  let j : MvPolynomial ι ℚ →+* ℂ :=
    (e.comp (algebraMap _ (FractionRing (MvPolynomial ι ℚ ⧸ P)))).comp (Ideal.Quotient.mk P)
  have hj : (aeval fun i => j (X i)).toRingHom = j :=
    MvPolynomial.ringHom_ext (fun r => DFunLike.congr_fun
      (RingHom.ext_rat ((aeval fun i => j (X i)).toRingHom.comp C) (j.comp C)) r) fun i => by simp
  refine ⟨fun i => j (X i), fun f => ?_⟩
  change (aeval fun i => j (X i)).toRingHom f = 0 ↔ _
  rw [hj]
  simp [j, map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem v994837 (hC : w173926) {R : Type} [CommRing R] [i : Algebra ℤ R] (x : ℕ → R) (p : v107705) :
    p.val x = aeval x (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  obtain rfl : i = Ring.toIntAlgebra R := Subsingleton.elim _ _
  exact (hC p p).2.2.2.2.2.1 R x

theorem w453811 {σ : Type} (g : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ g' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) g' = C (d : ℚ) * g := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (S := ℚ) g.coeffs
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  have : C ((b : ℤ) : ℚ) * g ∈ Set.range (map (σ := σ) (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_C_mul]
    by_cases h0 : g.coeff m = 0
    · rw [h0, mul_zero]
      exact ⟨0, map_zero _⟩
    · obtain ⟨y, hy⟩ := hb _ (coeff_mem_coeffs m h0)
      exact ⟨y, by rw [hy, Algebra.smul_def]; rfl⟩
  obtain ⟨g', hg'⟩ := this
  exact ⟨g', hg'⟩

theorem clear : w824234.w317058 := by
  intro hC E T hE
  classical
  let J : Ideal (MvPolynomial ℕ ℚ) := Ideal.span
    ((fun c : v107705 => map (algebraMap ℤ ℚ) (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) c)) '' {c | c ∈ E})
  let ρ : MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ := rename fun l => 2 * T.get l
  let M : Submonoid (MvPolynomial ℕ ℚ) := (nonZeroDivisors (MvPolynomial (Fin T.length) ℚ)).map ρ
  by_cases hd : Disjoint (J : Set (MvPolynomial ℕ ℚ)) M
  · exfalso
    obtain ⟨P, hP, hJP, w551916⟩ := Ideal.exists_le_prime_disjoint J M hd
    obtain ⟨z, hz⟩ := w814046 P
    have w257099 : w392675 (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := by
      funext i
      simp only [w392675]
      split_ifs with h <;> congr 1 <;> omega
    refine hE (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩ ?_
    · rw [w257099, v994837 hC, ← aeval_map_algebraMap (A := ℚ), hz]
      exact hJP (Ideal.subset_span ⟨c, hc, rfl⟩)
    · rw [w597018, algebraicIndependent_iff]
      intro g hg
      have hρ : ρ g ∈ P := (hz _).1 (by rw [aeval_rename]; exact hg)
      by_contra hg0
      exact Set.disjoint_left.1 w551916 hρ
        (Submonoid.mem_map.2 ⟨g, mem_nonZeroDivisors_of_ne_zero hg0, rfl⟩)
  · rw [Set.not_disjoint_iff] at hd
    obtain ⟨a, w513829, ha⟩ := hd
    obtain ⟨g, hg0, rfl⟩ := Submonoid.mem_map.1 ha
    obtain ⟨d, w579870, g', hg'⟩ := w453811 g
    obtain ⟨D, hD, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val g')
    refine ⟨D, ?_, ?_⟩
    · have w990265 : (v918387 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ) ∘
          (Fin.val : Fin T.length → ℕ)) = X ∘ (Fin.val : Fin T.length → ℕ) := by
        funext l
        simp [v918387, l.2]
      rw [v994837 hC, hD, aeval_rename, w990265, ← aeval_rename, aeval_X_left_apply]
      intro h
      have h₀ : g' = 0 := rename_injective _ Fin.val_injective (h.trans (map_zero _).symm)
      rw [h₀, map_zero] at hg'
      rcases mul_eq_zero.1 hg'.symm with h | h
      · exact w579870 (by exact_mod_cast C_eq_zero.1 h)
      · exact nonZeroDivisors.ne_zero hg0 h
    · rintro x ⟨y, hy⟩
      have hJ₀ : J ≤ RingHom.ker (aeval (w392675 x y) : MvPolynomial ℕ ℚ →ₐ[ℚ] ℂ).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨c, hc, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_map_algebraMap]
        rw [← v994837 hC]
        exact hy c hc
      have h₁ : aeval (w392675 x y) (ρ g) = 0 := hJ₀ w513829
      have w990265 : (w392675 x y ∘ fun l : Fin T.length => 2 * T.get l) = fun l => x (T.get l) := by
        funext l
        simp [w392675]
      rw [aeval_rename, w990265] at h₁
      have w853582 : (v918387 T x ∘ Fin.val : Fin T.length → ℂ) = fun l => x (T.get l) := by
        funext l
        simp [v918387]
      rw [v994837 hC, hD, aeval_rename, w853582, ← aeval_map_algebraMap (A := ℚ), hg', map_mul, h₁,
        mul_zero]

end w113691

theorem w564485 : v483322 :=
  have c := w545722
  have e := w071427
  have k := w175587 c e
  have d := w912455 c k
  have t := w897952 c k d
  ⟨c, k, e, w890303, d, t, w909081 c k e d t (w113691.clear c), V.w618655.w951798⟩

end w439130.w618655
