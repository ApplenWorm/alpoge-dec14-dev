module
public import P.M72248

@[expose] public section

noncomputable section

namespace w439130.w611278

open Polynomial

variable {A L : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]

private def w225678 (hinj : Function.Injective (algebraMap A L)) (w : L)
    (hw : IsAlgebraic A w) : Subfield L where
  carrier := {x | ∃ q : A, q ≠ 0 ∧ algebraMap A L q * x ∈ Algebra.adjoin A {w}}
  mul_mem' := by
    rintro x y ⟨q, hq, hx⟩ ⟨r, hr, hy⟩
    refine ⟨q * r, mul_ne_zero hq hr, ?_⟩
    convert Subalgebra.mul_mem _ hx hy using 1
    rw [map_mul]
    ring
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨q, hq, hx⟩ ⟨r, hr, hy⟩
    refine ⟨q * r, mul_ne_zero hq hr, ?_⟩
    convert Subalgebra.add_mem _ (Subalgebra.smul_mem _ hx r) (Subalgebra.smul_mem _ hy q)
      using 1
    simp only [Algebra.smul_def, map_mul]
    ring
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨q, hq, hx⟩
    exact ⟨q, hq, by simpa using Subalgebra.neg_mem _ hx⟩
  inv_mem' := by
    rintro x ⟨q, hq, hx⟩
    by_cases hx0 : x = 0
    · exact ⟨1, one_ne_zero, by simp [hx0]⟩
    have hq' : algebraMap A L q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hq
    have hy0 : algebraMap A L q * x ≠ 0 := mul_ne_zero hq' hx0
    have halg : IsAlgebraic A (algebraMap A L q * x) :=
      Algebra.isAlgebraic_adjoin_singleton_iff.mpr hw _ hx
    obtain ⟨t, ht, r, hr, w500833⟩ :=
      halg.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hy0)
    refine ⟨r, hr, ?_⟩
    have heq : algebraMap A L r * x⁻¹ = algebraMap A L q * t := by
      rw [← w500833]
      field_simp
    rw [heq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ q)
      (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) ht)

private theorem w176043 {hinj : Function.Injective (algebraMap A L)} {w : L}
    {hw : IsAlgebraic A w} {x : L} :
    x ∈ w225678 hinj w hw ↔
      ∃ q : A, q ≠ 0 ∧ ∃ p : A[X], algebraMap A L q * x = aeval w p := by
  change (∃ q : A, q ≠ 0 ∧ algebraMap A L q * x ∈ Algebra.adjoin A {w}) ↔ _
  simp only [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range, eq_comm]

private theorem w921004 (hinj : Function.Injective (algebraMap A L)) (w : L)
    (hw : IsAlgebraic A w) :
    Subfield.closure (Set.range (algebraMap A L) ∪ {w}) ≤ w225678 hinj w hw := by
  rw [Subfield.closure_le]
  rintro x (⟨a, rfl⟩ | rfl)
  · exact w176043.mpr ⟨1, one_ne_zero, C a, by simp⟩
  · exact w176043.mpr ⟨1, one_ne_zero, X, by simp⟩

private theorem w846761 {g : A[X]} {w : L} (hpos : 0 < g.natDegree)
    (w159613 : ∀ r : A[X], aeval w r = 0 → r.natDegree < g.natDegree → r = 0)
    (w731111 : aeval w g = 0) (f : A[X]) (hf : aeval w f = 0) :
    ∃ (n : ℕ) (Q : A[X]), C (g.leadingCoeff ^ n) * f = Q * g := by
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  by_cases hlt : m < g.natDegree
  · exact ⟨0, 0, by simp [w159613 f hf (hd ▸ hlt)]⟩
  rw [not_lt] at hlt
  by_cases w029106 : f = 0
  · exact ⟨0, 0, by simp [w029106]⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hpos
  have w663379 : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have w830989 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr w029106
  set e := m - g.natDegree
  have hp0 : C g.leadingCoeff * f ≠ 0 := mul_ne_zero (C_ne_zero.mpr w663379) w029106
  have hm0 : C f.leadingCoeff * X ^ e ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr w830989) (pow_ne_zero _ X_ne_zero)
  have w190203 : C f.leadingCoeff * X ^ e * g ≠ 0 := mul_ne_zero hm0 hg0
  have hpd : (C g.leadingCoeff * f).natDegree = m := by
    rw [natDegree_C_mul w663379, hd]
  have w146431 : (C f.leadingCoeff * X ^ e * g).natDegree = m := by
    rw [natDegree_mul hm0 hg0, natDegree_C_mul_X_pow _ _ w830989]
    omega
  have w795580 : (C g.leadingCoeff * f - C f.leadingCoeff * X ^ e * g).degree <
      (C g.leadingCoeff * f).degree := by
    apply degree_sub_lt_left
    · rw [degree_eq_natDegree hp0, degree_eq_natDegree w190203, hpd, w146431]
    · exact hp0
    · simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow]
      ring
  have hlt' : (C g.leadingCoeff * f - C f.leadingCoeff * X ^ e * g).natDegree < m := by
    by_cases h0 : C g.leadingCoeff * f - C f.leadingCoeff * X ^ e * g = 0
    · rw [h0, natDegree_zero]
      omega
    · rw [← hpd]
      exact natDegree_lt_natDegree h0 w795580
  have hw' : aeval w (C g.leadingCoeff * f - C f.leadingCoeff * X ^ e * g) = 0 := by
    simp [hf, w731111]
  obtain ⟨n, Q, hQ⟩ := ih _ hlt' _ hw' rfl
  refine ⟨n + 1, Q + C (g.leadingCoeff ^ n * f.leadingCoeff) * X ^ e, ?_⟩
  simp only [C_mul, C_pow] at hQ ⊢
  linear_combination hQ

theorem w017801 : w328885 := by
  intro A L _ _ _ _ _ hinj w hw k z hz
  classical
  have hex : ∃ d : ℕ, ∃ g : A[X], g ≠ 0 ∧ aeval w g = 0 ∧ g.natDegree = d := by
    obtain ⟨g, hg0, hg⟩ := hw
    exact ⟨_, g, hg0, hg, rfl⟩
  obtain ⟨g, hg0, w731111, hgd⟩ := Nat.find_spec hex
  have w159613 : ∀ r : A[X], aeval w r = 0 → r.natDegree < g.natDegree → r = 0 := by
    intro r hr hlt
    by_contra hr0
    exact Nat.find_min hex (hgd ▸ hlt) ⟨r, hr0, hr, rfl⟩
  have hpos : 0 < g.natDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h0
    rw [aeval_C, map_eq_zero_iff _ hinj] at w731111
    exact hg0 (by rw [w731111, C_0])
  have w197245 : derivative g ≠ 0 := by
    intro h0
    exact hpos.ne' (derivative_eq_zero.mp h0)
  have w555272 : aeval w (derivative g) ≠ 0 := fun h0 =>
    w197245 (w159613 _ h0 (natDegree_derivative_lt hpos.ne'))
  have w013210 : aeval w (derivative g) ∈ w225678 hinj w hw :=
    w176043.mpr ⟨1, one_ne_zero, derivative g, by simp⟩
  obtain ⟨q', hq', h₀, hh₀⟩ := w176043.mp (Subfield.inv_mem _ w013210)
  have w307406 : aeval w (C q' - h₀ * derivative g) = 0 := by
    rw [map_sub, map_mul, aeval_C, ← hh₀, mul_assoc, inv_mul_cancel₀ w555272, mul_one, sub_self]
  obtain ⟨n, Q, hQ⟩ := w846761 hpos w159613 w731111 _ w307406
  have w191572 : ∀ i, ∃ q : A, q ≠ 0 ∧ ∃ p : A[X], algebraMap A L q * z i = aeval w p := fun i =>
    w176043.mp (w921004 hinj w hw (hz i))
  choose q hq p hp using w191572
  refine ⟨g, hpos, w731111, w159613, ∏ i, q i,
    fun i => C (∏ j ∈ Finset.univ.erase i, q j) * p i,
    Finset.prod_ne_zero_iff.mpr fun i _ => hq i, fun i => ?_,
    g.leadingCoeff ^ n * q', Q, C (g.leadingCoeff ^ n) * h₀,
    mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg0)) hq', ?_⟩
  · rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i), map_mul, map_mul, aeval_C,
      ← hp i]
    ring
  · simp only [C_mul, C_pow] at hQ ⊢
    linear_combination -hQ

end w439130.w611278
