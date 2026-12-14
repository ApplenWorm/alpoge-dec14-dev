import P.M42082

noncomputable section

namespace w439130.w824234.w792442

open MvPolynomial V.w052580 w213464

theorem w203117 {ι : Type} [Countable ι] : Countable (MvPolynomial ι ℚ) :=
  Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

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

theorem w451857 {N : ℕ} {η x : ℕ → ℂ} (hB : w098372 N η x) (g : MvPolynomial (Fin N) ℚ)
    (hg : aeval (fun i : Fin N => η i) g = 0) : aeval (fun i : Fin N => x i) g = 0 := by
  obtain ⟨d, hd, g', hg'⟩ := w453811 g
  have e : ∀ v : Fin N → ℂ, aeval v g' = d * aeval v g := by
    intro v
    rw [← aeval_map_algebraMap (A := ℚ), hg', map_mul, aeval_C]
    simp
  have := hB g' (by rw [e, hg, mul_zero])
  rw [e] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hd)

theorem w394343 (hC : w173926) (T : List ℕ) (η : ℕ → ℂ) (q : v107705) (a : ℂ)
    (h : w157996 q a (v918387 T η)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))) a := by
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have hmem : ∀ l, v918387 T η l ∈ R₀ := by
    intro l
    by_cases hl : l < T.length
    · have hp : v918387 T η l = η (T.get ⟨l, hl⟩) := by simp [v918387, hl]
      rw [hp]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    · have hp : v918387 T η l = 0 := by simp [v918387, hl]
      rw [hp]
      exact R₀.zero_mem
  let v : ℕ → R₀ := fun l => ⟨v918387 T η l, hmem l⟩
  have hk : ∀ p : MvPolynomial ℕ ℤ, (Polynomial.aeval a).toRingHom
      (aeval (v189870 Polynomial.X fun l => Polynomial.C (v l)) p) = aeval (v189870 a (v918387 T η)) p := by
    intro p
    have hf : (⇑(Polynomial.aeval a).toRingHom ∘ fun l => Polynomial.C (v l)) = v918387 T η := by
      funext l
      simp [v]
    rw [w677218, v715171, hf]
    simp
  refine ⟨aeval (v189870 Polynomial.X fun l => Polynomial.C (v l)) (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) q), fun hP => ?_, ?_⟩
  · have := congrArg (fun r => (Polynomial.aeval a).toRingHom (Polynomial.derivative r)) hP
    simp only [w677677, hk, map_zero] at this
    apply h.2
    rw [v994837 hC, w572598 hC]
    exact this
  · exact (hk _).trans ((v994837 hC _ q).symm.trans h.1)

theorem w788652 (hC : w173926) (q : v107705) (u : ℕ → ℂ) :
    {a | w157996 q a u}.Finite := by
  let P : Polynomial ℂ := aeval (v189870 Polynomial.X fun l => Polynomial.C (u l)) (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) q)
  have w573381 : ∀ a, q.val (v189870 a u) = P.eval a := fun a => by rw [v994837 hC, w915793]
  have hd : ∀ a, (q.v187407 0).val (v189870 a u) = (Polynomial.derivative P).eval a := fun a => by
    rw [v994837 hC, w572598 hC, w677677, w915793]
  by_cases hP : P = 0
  · refine Set.finite_empty.subset fun a ha => ?_
    apply ha.2
    rw [hd, hP]
    simp
  · exact (Polynomial.finite_setOfPred_isRoot hP).subset fun a ha => by
      simpa [Polynomial.IsRoot, w573381] using ha.1

end w439130.w824234.w792442
