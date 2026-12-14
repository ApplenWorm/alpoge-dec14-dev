module
public import P.M41776

@[expose] public section

namespace w439130.V.v665907
open MvPolynomial

private theorem w667682 {K σ : Type} [Field K] [CharZero K] (w : σ → K) {c : K}
    (hc : c ∈ IntermediateField.adjoin ℚ (Set.range w)) :
    ∃ a b : MvPolynomial σ ℤ, aeval w b ≠ 0 ∧ c * aeval w b = aeval w a := by
  let S : IntermediateField ℚ K :=
    { carrier := {c | ∃ a b : MvPolynomial σ ℤ, aeval w b ≠ 0 ∧ c * aeval w b = aeval w a}
      mul_mem' := by
        rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
        refine ⟨a * a', b * b', by simp [hb, hb'], ?_⟩
        simp only [map_mul]
        rw [← hx, ← hy]
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
        refine ⟨a * b' + a' * b, b * b', by simp [hb, hb'], ?_⟩
        simp only [map_mul, map_add]
        rw [← hx, ← hy]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := fun q => by
        refine ⟨C (q.num : ℤ), C (q.den : ℤ), by simp, ?_⟩
        have hq : (q : K) * q.den = q.num := by
          exact_mod_cast congrArg (fun r : ℚ => (r : K)) (Rat.mul_den_eq_num q)
        simp only [map_natCast, map_intCast, eq_intCast, eq_ratCast]
        exact_mod_cast hq
      inv_mem' := by
        rintro x ⟨a, b, hb, hx⟩
        by_cases h0 : x = 0
        · exact ⟨0, 1, by simp, by simp [h0]⟩
        · have ha : aeval w a ≠ 0 := by rw [← hx]; exact mul_ne_zero h0 hb
          refine ⟨b, a, ha, ?_⟩
          rw [← hx]
          field_simp }
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨X j, 1, by simp, by simp⟩)
  exact hle hc

private theorem w131308 {K σ : Type} [Field K] [CharZero K] (w : σ → K) {x : K}
    (hx : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range w)) x) :
    ∃ (n : ℕ) (g : ℕ → MvPolynomial σ ℤ), aeval w (g n) ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), aeval w (g k) * x ^ k = 0 := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  choose a b hb hab using fun k => w667682 w (p.coeff k).2
  set n := p.natDegree
  set D : K := ∏ j ∈ Finset.range (n + 1), aeval w (b j)
  have hg : ∀ k ∈ Finset.range (n + 1),
      aeval w (a k * ∏ j ∈ (Finset.range (n + 1)).erase k, b j) = (p.coeff k : K) * D := by
    intro k hk
    rw [map_mul, map_prod, ← hab k, mul_assoc, Finset.mul_prod_erase _ (fun j => aeval w (b j)) hk]
  refine ⟨n, fun k => a k * ∏ j ∈ (Finset.range (n + 1)).erase k, b j, ?_, ?_⟩
  · rw [hg n (Finset.self_mem_range_succ n)]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => hb j)
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hp
  · rw [Finset.sum_congr rfl fun k hk => by rw [hg k hk]]
    have hsum := Polynomial.aeval_eq_sum_range (R := IntermediateField.adjoin ℚ (Set.range w)) (p := p) x
    rw [hpx] at hsum
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at hsum
    calc ∑ k ∈ Finset.range (n + 1), (p.coeff k : K) * D * x ^ k
        = D * ∑ k ∈ Finset.range (n + 1), (p.coeff k : K) * x ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [← hsum, mul_zero]

private theorem w295069 {L σ : Type} [Field L] [CharZero L] (w : σ → L) (f : MvPolynomial σ ℤ) :
    aeval w f ∈ IntermediateField.adjoin ℚ (Set.range w) := by
  induction f using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

private theorem w688759 {L σ : Type} [Field L] [CharZero L] (w : σ → L) {y : L} {n : ℕ}
    {g : ℕ → MvPolynomial σ ℤ} (hg : aeval w (g n) ≠ 0)
    (hy : ∑ k ∈ Finset.range (n + 1), aeval w (g k) * y ^ k = 0) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range w)) y := by
  classical
  let φ : MvPolynomial σ ℤ →+* IntermediateField.adjoin ℚ (Set.range w) :=
    (aeval w).toRingHom.codRestrict _ (w295069 w)
  have hφ : ∀ f, (φ f : L) = aeval w f := fun _ => rfl
  refine ⟨∑ k ∈ Finset.range (n + 1), Polynomial.C (φ (g k)) * Polynomial.X ^ k, ?_, ?_⟩
  · intro hQ
    have hc := congrArg (fun Q => ((Q.coeff n : IntermediateField.adjoin ℚ (Set.range w)) : L)) hQ
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.self_mem_range_succ, ite_true, Polynomial.coeff_zero, hφ] at hc
    exact hg (by simpa using hc)
  · simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply, hφ]
    exact hy

theorem w355437 : w164730 := by
  intro K _ _ τ τ' _ v T w573381
  classical
  have := Fintype.ofFinite τ
  choose n g hg hrel using fun i => w131308 (v ∘ T) (w573381 i)
  refine ⟨∏ i, rename T (g i (n i)), ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [aeval_rename]; exact hg i
  · intro L _ _ v' w881007 hh i
    have hf := w881007 (∑ k ∈ Finset.range (n i + 1), rename T (g i k) * X i ^ k)
      (by simpa [map_sum, aeval_rename] using hrel i)
    have hh' : aeval (v' ∘ T) (g i (n i)) ≠ 0 := by
      rw [map_prod] at hh
      rw [← aeval_rename]
      exact Finset.prod_ne_zero_iff.mp hh i (Finset.mem_univ _)
    exact w688759 (v' ∘ T) hh' (by simpa [map_sum, aeval_rename] using hf)

end w439130.V.v665907
