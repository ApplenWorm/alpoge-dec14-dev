import P.M76444

noncomputable section

namespace w439130.w893729.v425721.w627086

open Module IntermediateField w848704

theorem w794822 {L : Type} [Field L] (v : AbsoluteValue L ℝ) (w573381 : IsNonarchimedean v)
    {y : L} (hy : IsIntegral ℤ y) : v y ≤ 1 := by
  by_contra! h
  obtain ⟨q, hq, w566506⟩ := hy
  have hint : ∀ z : ℤ, v (z : L) ≤ 1 := fun z =>
    w573381.apply_intCast_le_one (by simp) (map_one v) (map_neg_eq_map v)
  have hn : q.natDegree ≠ 0 := by
    intro h0
    rw [hq.natDegree_eq_zero] at h0
    simp [h0] at w566506
  rw [hq.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at w566506
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at w566506
  have key : y ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, (q.coeff i : L) * y ^ i := by
    rw [eq_neg_iff_add_eq_zero, ← w566506]
    simp
  obtain ⟨i, hi, hle⟩ := w573381.finset_image_add_of_nonempty (fun i => (q.coeff i : L) * y ^ i)
    (Finset.nonempty_range_iff.mpr hn)
  have hi' : i ≤ q.natDegree - 1 := by simp at hi; omega
  have h1 : v y ^ q.natDegree ≤ v y ^ (q.natDegree - 1) := by
    rw [← map_pow, key, map_neg_eq_map]
    refine hle.trans ?_
    rw [map_mul, map_pow]
    calc v (q.coeff i : L) * v y ^ i ≤ 1 * v y ^ (q.natDegree - 1) := by
          gcongr
          · exact hint _
          · exact h.le
      _ = v y ^ (q.natDegree - 1) := one_mul _
  have h2 : v y ^ (q.natDegree - 1) < v y ^ q.natDegree := pow_lt_pow_right₀ h (by omega)
  linarith

end w439130.w893729.v425721.w627086

namespace w439130.w893729.v425721

open Module IntermediateField w848704 w439130.w893729.v425721.w627086

theorem w478368 : w399335 := by
  intro hP F _ _ _ c p hp hc
  have hint : IsIntegral F c := (show IsAlgebraic F c from ⟨p, hp, hc⟩).isIntegral
  have : FiniteDimensional F F⟮c⟯ := adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮c⟯ := Module.Finite.trans F F⟮c⟯
  have : NumberField F⟮c⟯ := {}
  have w795580 : finrank F F⟮c⟯ ≤ p.natDegree := by
    rw [adjoin.finrank hint]
    exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c hp hc)
  have w125541 : finrank ℚ F⟮c⟯ = finrank ℚ F * finrank F F⟮c⟯ :=
    (Module.finrank_mul_finrank ℚ F F⟮c⟯).symm
  set x : F⟮c⟯ := AdjoinSimple.gen F c with hx
  have w974735 : up x = c := AdjoinSimple.algebraMap_gen F c
  obtain ⟨M, w646646, w625586, w739625⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have w931902 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero w646646
  have w463900 : Real.log M ≤ Height.logHeight₁ x := Real.log_le_log w931902 w625586
  have w998640 := hP.part.2 F⟮c⟯ (Fin 1) ![x] 0
  have w990265 : (fun i => up (![x] i)) = ![c] := by
    funext i
    fin_cases i
    simpa using w974735
  rw [w990265] at w998640
  have h0 : 0 ≤ ht ![c] :=
    (hP.part.1 (Fin 1) (Fin 1) ![c] ![c] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  refine ⟨M, w646646, ?_, ?_⟩
  · have hle : (finrank ℚ F⟮c⟯ : ℝ) ≤ p.natDegree * finrank ℚ F := by
      rw [w125541, mul_comm]
      exact_mod_cast Nat.mul_le_mul_right _ w795580
    calc Real.log M ≤ Height.logHeight₁ x := w463900
      _ ≤ finrank ℚ F⟮c⟯ * ht ![c] := by simpa using w998640
      _ ≤ p.natDegree * finrank ℚ F * ht ![c] := mul_le_mul_of_nonneg_right hle h0
  · intro v w573381
    have hI : IsIntegral ℤ (up ((M : F⟮c⟯) * x)) :=
      w739625.map (algebraMap F⟮c⟯ w687479).toIntAlgHom
    have he : up ((M : F⟮c⟯) * x) = (M : w687479) * c := by
      show algebraMap F⟮c⟯ w687479 ((M : F⟮c⟯) * x) = _
      rw [map_mul, map_natCast]
      exact congrArg _ w974735
    rw [he] at hI
    rw [← map_mul]
    exact w794822 v w573381 hI

end w439130.w893729.v425721
