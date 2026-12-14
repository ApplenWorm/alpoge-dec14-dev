import P.M31198

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w541206.w911996.w752407

variable {L : Type} [Field L]

def w932872 (O : ValuationSubring L) : Subring L⸨X⸩ where
  carrier := {p | (∀ n, O.valuation (p.coeff n) ≤ 1) ∧ ∀ n, n ≠ 0 → O.valuation (p.coeff n) < 1}
  mul_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨w094685, w423175⟩
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_mul]
      refine Valuation.map_sum_le _ fun w842588 _ => ?_
      rw [map_mul]
      exact mul_le_one' (hp1 _) (w094685 _)
    · rw [HahnSeries.coeff_mul]
      refine Valuation.map_sum_lt _ one_ne_zero fun w842588 hij => ?_
      have hsum : w842588.1 + w842588.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
      rw [map_mul]
      by_cases hi : w842588.1 = 0
      · have hj : w842588.2 ≠ 0 := by rw [hi, zero_add] at hsum; rw [hsum]; exact hn
        calc _ ≤ 1 * O.valuation (q.coeff w842588.2) := mul_le_mul_left (hp1 _) _
          _ < 1 := by rw [one_mul];    exact w423175 _ hj
      · calc _ ≤ O.valuation (p.coeff w842588.1) * 1 := mul_le_mul_right (w094685 _) _
          _ < 1 := by rw [mul_one]; exact hp2 _ hi
  one_mem' := by
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_one]; split_ifs <;> simp
    · simp [HahnSeries.coeff_one, hn]
  add_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨w094685, w423175⟩
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_add]; exact (Valuation.map_add _ _ _).trans (max_le (hp1 n) (w094685 n))
    · rw [HahnSeries.coeff_add]; exact (Valuation.map_add _ _ _).trans_lt (max_lt (hp2 n hn) (w423175 n hn))
  zero_mem' := ⟨fun n => by simp, fun n _ => by simp⟩
  neg_mem' := by
    rintro p ⟨hp1, hp2⟩
    exact ⟨fun n => by rw [HahnSeries.coeff_neg, Valuation.map_neg]; exact hp1 n,
      fun n hn => by rw [HahnSeries.coeff_neg, Valuation.map_neg]; exact hp2 n hn⟩

theorem w419930 (O : ValuationSubring L) {n : ℤ} {c : L} (h1 : O.valuation c ≤ 1)
    (h2 : n ≠ 0 → O.valuation c < 1) : single n c ∈ w932872 O := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · rw [HahnSeries.coeff_single]; split_ifs <;> simp [h1]
  · rw [HahnSeries.coeff_single]; split_ifs with h
    · exact h2 (h ▸ hk)
    · simp

theorem w388876 (n : ℤ) : (single (1 : ℤ) (1 : L) : L⸨X⸩) ^ n = single n 1 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, HahnSeries.single_pow]; simp
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single]; simp

theorem w877722 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (u v : A) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval ![u, v] P = ∑ m ∈ P.support, algebraMap R A (P.coeff m) * (u ^ m 0 * v ^ m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp

theorem v570845 {R : Type} [CommRing R] (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r :=
  (HahnSeries.algebraMap_apply' (Γ := ℤ) r).trans (by simp [HahnSeries.ofPowerSeries_C])

section w924271

variable {R : Type} [CommRing R] (ι : L →+* R) (μ : Rˣ)

def w461154 : L⸨X⸩ →+* R⸨X⸩ where
  toFun x := x.map ι
  map_one' := HahnSeries.map_one ι.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ι.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem w839086 (x : L⸨X⸩) (n : ℤ) : (w461154 ι x).coeff n = ι (x.coeff n) := rfl

def w146483 (a b : ℕ) (F : MvPolynomial (Fin 2) L) : MvPolynomial (Fin 2) R :=
  ∑ m ∈ F.support, MvPolynomial.monomial m
    (ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R))

theorem w909477 (a b : ℕ) (F : MvPolynomial (Fin 2) L) (m : Fin 2 →₀ ℕ) :
    (w146483 ι μ a b F).coeff m =
      ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R) := by
  rw [w146483, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]; simp

variable (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : ∀ (x : R⸨X⸩) (n : ℤ), (Φ x).coeff n = (μ ^ n : Rˣ) * x.coeff n)
include hΦ

theorem w266895 (c : ℕ) (x : L⸨X⸩) (n : ℤ) :
    (HahnSeries.C ((μ ^ c : Rˣ) : R) * Φ (w461154 ι x)).coeff n =
      ((μ ^ ((c : ℤ) + n) : Rˣ) : R) * ι (x.coeff n) := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hΦ, w839086, smul_eq_mul, ← mul_assoc, zpow_add,
    zpow_natCast, Units.val_mul]

omit hΦ in
theorem w819596 (a b : ℕ) (y z : L⸨X⸩) (F : MvPolynomial (Fin 2) L) :
    MvPolynomial.aeval ![HahnSeries.C ((μ ^ a : Rˣ) : R) * Φ (w461154 ι y),
      HahnSeries.C ((μ ^ b : Rˣ) : R) * Φ (w461154 ι z)] (w146483 ι μ a b F) =
      HahnSeries.C ((μ ^ (a * b) : Rˣ) : R) * Φ (w461154 ι (MvPolynomial.aeval ![y, z] F)) := by
  rw [w877722 y z F, map_sum, map_sum, Finset.mul_sum, w146483, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  have halg : ∀ r : R, algebraMap R R⸨X⸩ r = HahnSeries.C r := v570845
  have hc : Φ (w461154 ι (algebraMap L L⸨X⸩ (F.coeff m))) = HahnSeries.C (ι (F.coeff m)) := by
    rw [v570845]
    change Φ ((HahnSeries.C (F.coeff m)).map ι) = _
    rw [HahnSeries.map_C, ← halg]
    exact Φ.commutes _
  have hu : μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) * (μ ^ a) ^ m 0 * (μ ^ b) ^ m 1 =
      μ ^ (a * b) := by
    rw [← pow_mul, ← pow_mul, ← zpow_natCast μ (a * m 0), ← zpow_natCast μ (b * m 1), ← zpow_natCast μ (a * b),
      ← zpow_add, ← zpow_add]
    congr 1; push_cast; ring
  have key : ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R) *
      ((μ ^ a : Rˣ) : R) ^ m 0 * ((μ ^ b : Rˣ) : R) ^ m 1 = ((μ ^ (a * b) : Rˣ) : R) * ι (F.coeff m) := by
    have h' := congrArg Units.val hu
    push_cast at h' ⊢
    rw [← h']; ring
  have w157220 := congrArg (HahnSeries.C : R →+* R⸨X⸩) key
  simp only [map_mul, map_pow] at w157220
  rw [hc]
  simp only [halg]
  linear_combination (Φ (w461154 ι y) ^ m 0 * Φ (w461154 ι z) ^ m 1) * w157220

end w924271

theorem w339129 (w700253 : w857110) (relation : v425403) (O : ValuationSubring L) (a b : ℕ)
    (y z : L⸨X⸩) (F : MvPolynomial (Fin 2) L) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hy : w371391 a y)
    (hz : w371391 b z) (w598112 : ∀ n, y.coeff n ∈ O) (w490566 : ∀ n, z.coeff n ∈ O)
    (w895458 : ∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (y.coeff ((w : ℤ) - a)) < 1)
    (w172296 : ∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (z.coeff ((w : ℤ) - b)) < 1)
    (hF : w707149 a b y z F) :
    (∀ m, F.coeff m ∈ O) ∧
      ∀ m, m ≠ Finsupp.single 1 a → m ≠ Finsupp.single 0 b → O.valuation (F.coeff m) < 1 := by
  have ht : (single (1 : ℤ) (1 : L) : L⸨X⸩) ≠ 0 := by simp
  set μ : (L⸨X⸩)ˣ := Units.mk0 _ ht with w795119
  have hμ : ∀ n : ℤ, ((μ ^ n : (L⸨X⸩)ˣ) : L⸨X⸩) = single n 1 := fun n => by
    rw [Units.val_zpow_eq_zpow_val, w795119, Units.val_mk0, w388876]
  obtain ⟨Φ, -, hΦ⟩ := ((w700253 L⸨X⸩).2 μ).1
  set ι : L →+* L⸨X⸩ := HahnSeries.C with w517149
  have hcoeff : ∀ (c : ℕ) (x : L⸨X⸩) (n : ℤ),
      (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (w461154 ι x)).coeff n = single ((c : ℤ) + n) (x.coeff n) :=
    fun c x n => by
      rw [w266895 ι μ Φ hΦ, hμ, w517149, HahnSeries.C_apply, HahnSeries.single_mul_single]; simp
  have w295639 : ∀ (c : ℕ) (x : L⸨X⸩), w371391 c x →
      w371391 c (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (w461154 ι x)) := fun c x hx => by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hx.1]; simp
    · rw [hcoeff, hx.2 n hn]; simp
  have w503192 : ∀ (c : ℕ) (x : L⸨X⸩), (∀ n, x.coeff n ∈ O) →
      (∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (x.coeff ((w : ℤ) - c)) < 1) →
      w799828 (w932872 O : Set L⸨X⸩) c (a * b)
        (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (w461154 ι x)) := fun c x w538510 hxm w hw => by
    rw [hcoeff, add_sub_cancel]
    exact w419930 O ((O.valuation_le_one_iff _).mpr (w538510 _))
      (fun hw0 => hxm w (by omega) hw)
  have w713276 : Finsupp.single (1 : Fin 2) a ≠ Finsupp.single 0 b := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp at this
    omega
  have w890153 : ∀ m, (w146483 ι μ a b F).coeff m =
      single (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) (F.coeff m) := fun m => by
    rw [w909477, hμ, w517149, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have hrel : w707149 a b (HahnSeries.C ((μ ^ a : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (w461154 ι y))
      (HahnSeries.C ((μ ^ b : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (w461154 ι z)) (w146483 ι μ a b F) := by
    refine ⟨?_, fun m hm => ?_⟩
    · rw [w819596, hF.1]; simp
    · by_contra hw
      rw [MvPolynomial.mem_support_iff] at hm
      apply hm
      have hG : (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m = 0 := by
        by_contra h
        exact hw (hF.2 m (MvPolynomial.mem_support_iff.mpr h))
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
        MvPolynomial.coeff_X_pow] at hG ⊢
      rw [w890153]
      by_cases h1 : Finsupp.single 1 a = m
      · subst h1
        simp only [w713276.symm, ↓reduceIte] at hG ⊢
        have w203289 : F.coeff (Finsupp.single 1 a) = 1 := by linear_combination hG
        rw [w203289]
        simp [mul_comm]
      · by_cases h0 : Finsupp.single 0 b = m
        · subst h0
          simp only [w713276, ↓reduceIte] at hG ⊢
          have hF0 : F.coeff (Finsupp.single 0 b) = -1 := by linear_combination hG
          rw [hF0]
          simp [mul_comm]
        · simp only [h1, h0, ↓reduceIte, sub_zero, add_zero] at hG ⊢
          rw [hG]; simp
  have hS := (relation L⸨X⸩ a b _ _ ha hb hab (w295639 a y hy) (w295639 b z hz)).2.1 _ (w932872 O) hrel
    (w503192 a y w598112 w895458) (w503192 b z w490566 w172296)
  have hmem : ∀ m, O.valuation (F.coeff m) ≤ 1 := fun m => by
    have h := (hS m).1 (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ))
    rwa [w890153, HahnSeries.coeff_single_same] at h
  refine ⟨fun m => (O.valuation_le_one_iff _).mp (hmem m), fun m h1 h0 => ?_⟩
  by_cases w115941 : F.coeff m = 0
  · rw [w115941, map_zero]; exact zero_lt_one
  have hG : (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m ≠ 0 := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow,
      Ne.symm h1, Ne.symm h0, ↓reduceIte, sub_zero, add_zero]
    exact w115941
  have hw := hF.2 m (MvPolynomial.mem_support_iff.mpr hG)
  have h := (hS m).2 (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) (by omega)
  rwa [w890153, HahnSeries.coeff_single_same] at h

end w439130.w705092.w541206.w911996.w752407
