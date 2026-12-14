import Mathlib
import P.M49818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w823646

open MvPolynomial

section Val

variable {K : Type} [Field K]

theorem w185284 (v : AddValuation K (WithTop ℤ)) (w573381 : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0)
    (r : ℕ) : 0 ≤ v (r : K) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [w573381 r hr]

theorem w630004 (v : AddValuation K (WithTop ℤ)) (w573381 : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0)
    (n : ℤ) (hn : n ≠ 0) : v (n : K) = 0 := by
  rcases n with m | m
  · have hm : m ≠ 0 := by rintro rfl; exact hn rfl
    simpa using w573381 m hm
  · rw [Int.cast_negSucc, AddValuation.map_neg]
    exact w573381 (m + 1) (Nat.succ_ne_zero m)

theorem w585409 (v : AddValuation K (WithTop ℤ))
    (w573381 : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0) (q : ℚ) : 0 ≤ v (q : K) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [Rat.cast_def, AddValuation.map_div, w573381 _ q.den_ne_zero, sub_zero,
    w630004 v w573381 _ (Rat.num_ne_zero.mpr hq)]

theorem w384871 [CharZero K] (v : AddValuation K (WithTop ℤ))
    (w573381 : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0) (a : Fin 4 → K) (m : WithTop ℤ) (hm : m ≠ ⊤)
    (c : Fin 4 → ℕ) (hc : Function.Injective c)
    (hP : ∀ r, m < v (∑ k, a k * (c r : K) ^ (k : ℕ))) : ∀ k, m < v (a k) := by
  classical
  set V : Matrix (Fin 4) (Fin 4) ℚ := Matrix.vandermonde (fun r => (c r : ℚ)) with hV
  have w557112 : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, hV, Matrix.det_vandermonde_ne_zero_iff]
    intro r s h
    exact hc (Nat.cast_injective (R := ℚ) h)
  have hWV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V w557112
  let f : ℚ →+* K := Rat.castHom K
  have w428092 : (V⁻¹).map f * V.map f = 1 := by
    rw [← Matrix.map_mul, hWV, Matrix.map_one _ f.map_zero f.map_one]
  have ha : a = Matrix.mulVec ((V⁻¹).map f) (Matrix.mulVec (V.map f) a) := by
    rw [Matrix.mulVec_mulVec, w428092, Matrix.one_mulVec]
  intro k
  have hk : a k = ∑ r, f (V⁻¹ k r) * ∑ j, a j * (c r : K) ^ (j : ℕ) := by
    conv_lhs => rw [ha]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hV, Matrix.vandermonde_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, mul_comm]
  rw [hk]
  apply AddValuation.map_lt_sum v hm
  intro r _
  rw [AddValuation.map_mul]
  calc m < v (∑ j, a j * (c r : K) ^ (j : ℕ)) := hP r
    _ ≤ v (f (V⁻¹ k r)) + v (∑ j, a j * (c r : K) ^ (j : ℕ)) :=
      le_add_of_nonneg_left (w585409 v w573381 _)

end Val

end w733392.X.w823646

namespace w733392.X.w823646

open MvPolynomial w733392.E

theorem w999447 {K : Type} [Field K] (x : Fin 10 → K) (μ c : ℕ) :
    aeval x (w543063 μ c) = ∑ k : Fin 4, ![(μ.factorial : K) * aeval x w085355 ^ (μ + 1),
      aeval x (w022117 μ 2), aeval x (w022117 μ 3), aeval x (w022117 μ 4)] k * (c : K) ^ (k : ℕ) := by
  simp [w543063, Fin.sum_univ_succ, w733392.M.w645909]
  ring

theorem w226425 : w733392.X.w392755 := by
  intro K _ _ ι _ nu w247376 x μ ht hg
  classical
  set t := aeval x w085355 with w467053
  set a : Fin 4 → K := ![(μ.factorial : K) * t ^ (μ + 1), aeval x (w022117 μ 2),
    aeval x (w022117 μ 3), aeval x (w022117 μ 4)] with w112074
  set m : ι → WithTop ℤ := fun j => min (nu j (t ^ (μ + 1)))
    (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (w022117 μ i))) with w206037
  have hfac : ∀ j, nu j (μ.factorial : K) = 0 := fun j => w247376 j _ (Nat.factorial_ne_zero μ)
  have ha0 : ∀ j, nu j (a 0) = nu j (t ^ (μ + 1)) := by
    intro j; simp [w112074, AddValuation.map_mul, hfac]
  have w900614 : ∀ j, m j ≠ ⊤ := by
    intro j h
    have h1 : nu j (t ^ (μ + 1)) = ⊤ := by
      simp only [w206037, min_eq_top] at h; exact h.1
    rw [AddValuation.top_iff] at h1
    exact ht (pow_eq_zero_iff (Nat.succ_ne_zero μ) |>.mp h1)
  have hle : ∀ j k, m j ≤ nu j (a k) := by
    intro j k
    have hI : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), m j ≤ nu j (aeval x (w022117 μ i)) :=
      fun i hi => (min_le_right _ _).trans (Finset.inf_le (f := fun i => nu j (aeval x (w022117 μ i))) hi)
    fin_cases k
    · show m j ≤ nu j (a 0)
      rw [ha0 j]; exact min_le_left _ _
    · exact hI 2 (by decide)
    · exact hI 3 (by decide)
    · exact hI 4 (by decide)
  have w159613 : ∀ j, (∀ k, m j < nu j (a k)) → False := by
    intro j h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [ha0 j] at h0
    simp only [w112074, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h1 h2 h3
    have : m j < m j := by
      conv_rhs => rw [w206037]
      refine lt_min h0 ?_
      simp only [Finset.inf_insert, Finset.inf_singleton]
      exact lt_inf_iff.mpr ⟨h1, lt_inf_iff.mpr ⟨h2, h3⟩⟩
    exact lt_irrefl _ this
  have w112245 : ∀ j (c : ℕ), m j ≤ nu j (∑ k, a k * (c : K) ^ (k : ℕ)) := by
    intro j c
    apply AddValuation.map_le_sum
    intro k _
    rw [AddValuation.map_mul]
    have : 0 ≤ nu j ((c : K) ^ (k : ℕ)) := by
      rw [← Nat.cast_pow]; exact w185284 _ (w247376 j) _
    exact (hle j k).trans (le_add_of_nonneg_right this)
  set n := 3 * Fintype.card ι + 1 with hn
  set B : ι → Finset ℕ := fun j =>
    (Finset.range n).filter (fun c => m j < nu j (∑ k, a k * (c : K) ^ (k : ℕ))) with w575850
  have hB : ∀ j, (B j).card ≤ 3 := by
    intro j
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (B j).card by omega)
    apply w159613 j
    refine w384871 (nu j) (w247376 j) a (m j) (w900614 j) (fun r => s.orderEmbOfFin hcard r)
      (s.orderEmbOfFin hcard).injective ?_
    intro r
    have hr := hs (s.orderEmbOfFin_mem hcard r)
    exact (Finset.mem_filter.mp hr).2
  have w980916 : (Finset.univ.biUnion B).card < (Finset.range n).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ j, (B j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : ι, 3 := Finset.sum_le_sum fun j _ => hB j
      _ = 3 * Fintype.card ι := by simp [mul_comm]
      _ < (Finset.range n).card := by simp [hn]
  obtain ⟨c, w395796, w599188⟩ := Finset.exists_mem_notMem_of_card_lt_card w980916
  have w215363 : ∀ j, nu j (∑ k, a k * (c : K) ^ (k : ℕ)) = m j := by
    intro j
    refine le_antisymm ?_ (w112245 j c)
    by_contra hlt
    push Not at hlt
    exact w599188 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨w395796, hlt⟩⟩)
  refine ⟨c, by simpa [hn] using Nat.lt_succ_iff.mp (Finset.mem_range.mp w395796), ?_, fun j => ⟨?_, ?_⟩⟩
  · rw [w999447]
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · have hc0 : c = 0 := by
        have := Finset.mem_range.mp w395796
        simp [hn, Fintype.card_eq_zero] at this
        exact this
      subst hc0
      simp [Fin.sum_univ_succ, ← w467053]
      exact ⟨Nat.factorial_ne_zero μ, ht⟩
    · intro h0
      have := w215363 j
      rw [← w467053, ← w112074] at h0
      rw [h0, AddValuation.map_zero] at this
      exact w900614 j this.symm
  · rw [w999447, ← w467053, ← w112074, w215363 j]
  · rw [w999447, ← w467053, ← w112074, w215363 j]
    have hvt : nu j t ≠ ⊤ := (AddValuation.ne_top_iff _).mpr ht
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp hvt
    by_cases hpos : 0 < nu j t
    · obtain ⟨i, hi, hgi⟩ := hg j hpos
      refine (min_le_right _ _).trans ((Finset.inf_le hi).trans (hgi.trans ?_))
      rw [AddValuation.map_pow, ← he, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
      rw [← he] at hpos
      have he1 : 1 ≤ e := by exact_mod_cast hpos
      rw [nsmul_eq_mul]
      nlinarith
    · push Not at hpos
      refine (min_le_left _ _).trans ?_
      rw [AddValuation.map_pow, AddValuation.map_pow, succ_nsmul]
      exact add_le_of_nonpos_right hpos

end w733392.X.w823646

namespace w733392.X

theorem w475880 : w392755 := w823646.w226425

end w733392.X
