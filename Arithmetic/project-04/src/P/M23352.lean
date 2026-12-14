import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

theorem w560268 {σ : Type} (c : MvPolynomial σ ℤ) : ∃ h, v992012 h c := by
  refine ⟨c.totalDegree + ∑ a ∈ c.support, (c.coeff a).natAbs, ?_⟩
  unfold v992012
  refine ⟨by omega, le_trans ?_ Nat.lt_two_pow_self.le⟩
  omega

theorem w333194 {σ : Type} (P : MvPolynomial σ ℚ) :
    ∃ (c : MvPolynomial σ ℤ) (b : ℤ), b ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) c = C (b : ℚ) * P := by
  classical
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) (P.support.image P.coeff)
  have h : ∀ a, ∃ z : ℤ, (z : ℚ) = ((b : ℤ) : ℚ) * P.coeff a := fun a => by
    by_cases ha : a ∈ P.support
    · obtain ⟨z, hz⟩ := hb _ (Finset.mem_image_of_mem _ ha)
      exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
    · exact ⟨0, by simp [MvPolynomial.notMem_support_iff.mp ha]⟩
  choose f hf using h
  refine ⟨∑ a ∈ P.support, monomial a (f a), b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_monomial, C_mul_monomial, eq_intCast, hf a]

theorem w458648 {K : Type} [Field K] {σ : Type} (O : ValuationSubring K)
    (z : σ → K) (hz : ∀ j, z j ∈ O) (p : MvPolynomial σ ℤ) : aeval z p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

theorem w456120 {K : Type} [Field K] [CharZero K] {σ : Type} [Fintype σ]
    [DecidableEq σ] (D : Derivation ℚ K K) (z : σ → K) (p : MvPolynomial σ ℤ) :
    D (aeval z p) = ∑ j, aeval z (pderiv j p) * D (z j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have e : ∀ j, aeval z (pderiv j (p * X i)) * D (z j) =
        aeval z p * (if i = j then D (z j) else 0) + z i * (aeval z (pderiv j p) * D (z j)) := by
      intro j
      by_cases h : i = j
      · subst h
        simp only [Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, map_add,
          map_mul, aeval_X, map_one, ↓reduceIte]
        ring
      · simp only [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne h, smul_eq_mul, map_add,
          map_mul, aeval_X, map_zero, h, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, D.leibniz, hp, smul_eq_mul, smul_eq_mul]

theorem w003525 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (E : Derivation ℚ K K) (hE : ∀ z ∈ O, E z ∈ O) (x y : K) (hy0 : y ≠ 0)
    (hy : O.valuation y < 1) (hxy : O.valuation x ≤ O.valuation y) (w554858 : E y = 0)
    (w169809 : O.valuation (E x) = 1) : False := by
  have w573381 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have hmem : x / y ∈ O := by
    apply O.mem_of_valuation_le_one
    rw [map_div₀]
    exact div_le_one_of_le₀ hxy zero_le
  have hx : x = (x / y) * y := (div_mul_cancel₀ x hy0).symm
  have h : E x = y * E (x / y) := by
    conv_lhs => rw [hx]
    rw [E.leibniz, w554858, smul_zero, zero_add, smul_eq_mul]
  have h1 : O.valuation (E x) ≤ O.valuation y := by
    rw [h, map_mul]
    exact mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (hE _ hmem))
  rw [w169809] at h1
  exact absurd hy (not_lt.2 h1)

theorem w062641 : w834440 := by
  intro w045178 K _ _ O n u D w515880 w637352 hO hD
  classical
  have w094685 : ∀ q : ℚ, q ≠ 0 → O.valuation (q : K) = 1 := by
    intro q hq
    have h1 := (O.valuation_le_one_iff (q : K)).2 (hO.1 q)
    have h2 := (O.valuation_le_one_iff ((q⁻¹ : ℚ) : K)).2 (hO.1 q⁻¹)
    refine le_antisymm h1 ?_
    calc (1 : O.ValueGroup) = O.valuation ((q : K) * ((q⁻¹ : ℚ) : K)) := by
          rw [← Rat.cast_mul, mul_inv_cancel₀ hq, Rat.cast_one, map_one]
      _ = O.valuation (q : K) * O.valuation ((q⁻¹ : ℚ) : K) := map_mul _ _ _
      _ ≤ O.valuation (q : K) := mul_le_of_le_one_right zero_le h2
  have hconv : ∀ {m : ℕ} (z : Fin m → K) (c : MvPolynomial (Fin m) ℤ) (b : ℤ)
      (P : MvPolynomial (Fin m) ℚ), b ≠ 0 →
      MvPolynomial.map (Int.castRingHom ℚ) c = C (b : ℚ) * P →
      O.valuation (aeval z c) = O.valuation (aeval z P) := by
    intro m z c b P hb hc
    rw [← MvPolynomial.aeval_map_algebraMap ℚ z c, algebraMap_int_eq, hc, map_mul, aeval_C,
      map_mul]
    have : O.valuation (algebraMap ℚ K (b : ℚ)) = 1 := w094685 _ (by exact_mod_cast hb)
    rw [this, one_mul]
  have hc0 : ∀ {m : ℕ} (c : MvPolynomial (Fin m) ℤ) (b : ℤ) (P : MvPolynomial (Fin m) ℚ),
      b ≠ 0 → MvPolynomial.map (Int.castRingHom ℚ) c = C (b : ℚ) * P → P ≠ 0 → c ≠ 0 := by
    intro m c b P hb hc hP h0
    rw [h0, map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hc
    rcases hc with hc | hc
    · exact hb (by exact_mod_cast hc)
    · exact hP hc
  by_cases w264725 : ∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → O.valuation (aeval u c) = 1
  · refine ⟨Fin.castLE (Nat.sub_le n 1), fun P hP => ?_⟩
    obtain ⟨c, b, hb, hc⟩ := w333194 P
    have h := w264725 (rename (Fin.castLE (Nat.sub_le n 1)) c) (by
      rw [Ne, ← map_zero (rename (Fin.castLE (Nat.sub_le n 1)) (R := ℤ)),
        (rename_injective _ (Fin.castLE_injective _)).eq_iff]
      exact hc0 c b P hb hc hP)
    rw [aeval_rename, hconv _ c b P hb hc] at h
    exact h
  push Not at w264725
  obtain ⟨c, w076920, hc1⟩ := w264725
  have w151901 : O.valuation (aeval u c) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (w458648 O u hO.2 c)) hc1
  obtain ⟨h, hh⟩ := w560268 c
  obtain ⟨p, i, -, -, hp, hpi⟩ := w045178 K O n h u c hO w076920 hh w151901
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨i.succAbove, fun P hP => ?_⟩
  by_contra w713276
  set z : Fin m → K := u ∘ i.succAbove with hz
  have w490566 : w032380 O z := ⟨hO.1, fun j => hO.2 _⟩
  obtain ⟨c', b', hb', hc'⟩ := w333194 P
  have hle : O.valuation (aeval z c') ≤ 1 :=
    (O.valuation_le_one_iff _).2 (w458648 O z w490566.2 c')
  have w341802 : O.valuation (aeval z c') < 1 :=
    lt_of_le_of_ne hle (by rw [hconv z c' b' P hb' hc']; exact w713276)
  obtain ⟨h', hh'⟩ := w560268 c'
  obtain ⟨q, k, -, -, hq, w912812⟩ := w045178 K O m h' z c' w490566 (hc0 c' b' P hb' hc' hP) hh' w341802
  have w111750 : ∀ a b, D a (u b) = if a = b then 1 else 0 := w637352
  have w993859 : D i (aeval u p) = aeval u (pderiv i p) := by
    rw [w456120]
    simp [w111750]
  have w615947 : D i (aeval z q) = 0 := by
    rw [w456120]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hz, w111750, (Fin.succAbove_ne i j).symm]
  have w370027 : D (i.succAbove k) (aeval z q) = aeval z (pderiv k q) := by
    rw [w456120]
    simp [hz, w111750, Fin.succAbove_right_injective.eq_iff]
  have w325626 : D i (aeval u p) ≠ 0 := by
    intro h0
    rw [← w993859, h0, map_zero] at hpi
    exact zero_ne_one hpi
  have hx0 : aeval u p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at w325626
    exact w325626 rfl
  have hy0 : aeval z q ≠ 0 := by
    intro h0
    rw [← w370027, h0, map_zero, map_zero] at w912812
    exact zero_ne_one w912812
  rcases le_total (O.valuation (aeval u p)) (O.valuation (aeval z q)) with hxy | hyx
  · exact w003525 O (D i) (hD i) _ _ hy0 hq hxy w615947 (by rw [w993859]; exact hpi)
  · set r := D (i.succAbove k) (aeval u p) / D i (aeval u p) with w125413
    have hr : r ∈ O := by
      apply O.mem_of_valuation_le_one
      rw [w125413, map_div₀, w993859, hpi, div_one]
      exact (O.valuation_le_one_iff _).2 (hD _ _ (w458648 O u hO.2 p))
    refine w003525 O (D (i.succAbove k) - r • D i) ?_ _ _ hx0 hp hyx ?_ ?_
    · intro w hw
      simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      exact sub_mem (hD _ _ hw) (mul_mem hr (hD _ _ hw))
    · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [w125413, div_mul_cancel₀ _ w325626, sub_self]
    · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [w615947, mul_zero, sub_zero, w370027]
      exact w912812

end w439130.w705092.w374723
