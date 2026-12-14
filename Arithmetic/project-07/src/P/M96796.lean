module
public import P.M99718

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

theorem w277665 (n : ℕ) (φ : ℤ[X]) (H : ℤ) (hH : ∀ i, |φ.coeff i| ≤ H) (x y : ℤ) :
    |w011551 n φ x y| ≤ (n + 1) * H * max |x| |y| ^ n := by
  have w152520 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  unfold w011551
  calc |∑ i ∈ Finset.range (n + 1), φ.coeff i * x ^ i * y ^ (n - i)|
      ≤ ∑ i ∈ Finset.range (n + 1), |φ.coeff i * x ^ i * y ^ (n - i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), H * max |x| |y| ^ n := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |φ.coeff i| * |x| ^ i * |y| ^ (n - i) ≤ H * max |x| |y| ^ i * max |x| |y| ^ (n - i) := by
            gcongr
            · exact hH i
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = H * max |x| |y| ^ n := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
    _ = (n + 1) * H * max |x| |y| ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem w575735 (n : ℕ) (φ : ℤ[X]) (w795580 : (φ.map (Int.castRingHom ℚ)).natDegree ≤ n)
    (x y : ℤ) (hy : y ≠ 0) :
    ((w011551 n φ x y : ℤ) : ℚ) = (y : ℚ) ^ n * (φ.map (Int.castRingHom ℚ)).eval ((x : ℚ) / y) := by
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le w795580), Finset.mul_sum]
  unfold w011551
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.add_sub_cancel' hi', pow_add]
  field_simp

theorem w349209 (n : ℕ) (φ : ℤ[X]) (hsq : w285537 n (φ.map (Int.castRingHom ℚ))) :
    {p : ℤ × ℤ | w011551 n φ p.1 p.2 = 0 ∧ IsCoprime p.1 p.2}.encard ≤ ((2 * n + 2 : ℕ) : ℕ∞) := by
  have w713276 : φ.map (Int.castRingHom ℚ) ≠ 0 := fun h => not_squarefree_zero (h ▸ hsq.1)
  have w795580 : (φ.map (Int.castRingHom ℚ)).natDegree ≤ n := by rcases hsq.2 with h | h <;> omega
  let R : Finset (ℤ × ℤ) := {(1, 0), (-1, 0)} ∪ (φ.map (Int.castRingHom ℚ)).roots.toFinset.biUnion
    fun q => {(q.num, (q.den : ℤ)), (-q.num, -(q.den : ℤ))}
  have hsub : {p : ℤ × ℤ | w011551 n φ p.1 p.2 = 0 ∧ IsCoprime p.1 p.2} ⊆ (R : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ ⟨w573381, hc⟩
    simp only [R, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Multiset.mem_toFinset]
    rcases eq_or_ne y 0 with rfl | hy
    · left
      rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hc) with rfl | rfl <;> simp
    · right
      have w432456 : ((x : ℚ) / y) ∈ (φ.map (Int.castRingHom ℚ)).roots := by
        rw [mem_roots w713276, IsRoot.def]
        have h := w575735 n φ w795580 x y hy
        simp only at w573381
        rw [w573381, Int.cast_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hy))
      refine ⟨(x : ℚ) / y, w432456, ?_⟩
      have hcop : Nat.Coprime x.natAbs y.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hc
      rcases hy.lt_or_gt with hneg | hpos
      · have hq : ((x : ℚ) / y) = ((-x : ℤ) : ℚ) / ((-y : ℤ) : ℚ) := by push_cast; rw [neg_div_neg_eq]
        have h2 : Nat.Coprime (-x).natAbs (-y).natAbs := by simpa only [Int.natAbs_neg] using hcop
        have hnum := Rat.num_div_eq_of_coprime (by omega) h2
        have hden := Rat.den_div_eq_of_coprime (by omega) h2
        rw [hq, hnum, hden]
        simp
      · rw [Rat.num_div_eq_of_coprime hpos hcop, Rat.den_div_eq_of_coprime hpos hcop]
        simp
  have hcard : R.card ≤ 2 * n + 2 := by
    have h1 : ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)).card ≤ 2 := Finset.card_le_two
    have h2 : ((φ.map (Int.castRingHom ℚ)).roots.toFinset.biUnion
        fun q => ({(q.num, (q.den : ℤ)), (-q.num, -(q.den : ℤ))} : Finset (ℤ × ℤ))).card ≤ 2 * n := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun q _ => Finset.card_le_two).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      have := (Multiset.toFinset_card_le (φ.map (Int.castRingHom ℚ)).roots).trans
        ((card_roots' _).trans w795580)
      omega
    exact (Finset.card_union_le _ _).trans (by omega)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hcard

private lemma w725473 (n : ℕ) (φ : ℤ[X]) (hsq : w285537 n (φ.map (Int.castRingHom ℚ))) :
    {p : ℤ × ℤ | w011551 n φ p.1 p.2 = 0 ∧ IsCoprime p.1 p.2}.Finite :=
  Set.finite_of_encard_le_coe (w349209 n φ hsq)

private lemma w491633 (hsum : w996544) : w462778 := by
  intro n hn
  obtain ⟨N₀, hN₀⟩ := hsum n hn (2 * n)
  refine ⟨N₀, (n + 1) ^ 2 * N₀ + N₀ + 2, fun φ H m hsq hH hC => ?_⟩
  set C := (n + 1) ^ 2 * N₀ + N₀ + 2 with w517777
  by_contra hlt
  rw [not_le] at hlt
  have hm : m ≠ 0 := by
    rintro rfl
    simp only [abs_zero] at hC
    exact (hC.trans_le' (by positivity)).false
  obtain ⟨p, hp, w740289⟩ := hN₀ φ H m _ hsq hH hm (fun p hp => hp) hlt
  obtain ⟨w573381, -⟩ := hp
  set M := max |p.1| |p.2|
  have hbound := w277665 n φ H hH p.1 p.2
  rw [w573381] at hbound
  have hpos : 0 < |m| := abs_pos.mpr hm
  have w152520 : (0 : ℤ) ≤ H := by positivity
  have w646646 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have w036682 : |m| ≤ (((n + 1) ^ 2 * N₀ * H ^ (N₀ + 2) : ℕ) : ℤ) := by
    have h1 : |m| * |m| ≤ ((n + 1) * H * M ^ n) * ((n + 1) * H * M ^ n) :=
      mul_le_mul hbound hbound hpos.le (hpos.le.trans hbound)
    have h2 : ((n + 1) * H * M ^ n) * ((n + 1) * H * M ^ n) = (n + 1) ^ 2 * H ^ 2 * M ^ (2 * n) := by
      rw [mul_comm 2 n, pow_mul]; ring
    have h3 : (n + 1 : ℤ) ^ 2 * H ^ 2 * M ^ (2 * n) ≤ (n + 1) ^ 2 * H ^ 2 * (N₀ * H ^ N₀ * |m|) := by
      gcongr
    refine le_of_mul_le_mul_right ?_ hpos
    calc |m| * |m| ≤ (n + 1 : ℤ) ^ 2 * H ^ 2 * (N₀ * H ^ N₀ * |m|) := h1.trans (h2 ▸ h3)
      _ = (((n + 1) ^ 2 * N₀ * H ^ (N₀ + 2) : ℕ) : ℤ) * |m| := by push_cast; ring
  have w083233 : (n + 1) ^ 2 * N₀ * H ^ (N₀ + 2) ≤ C * H ^ C := by
    rcases Nat.eq_zero_or_pos H with rfl | w740734
    · simp [w517777]
    · gcongr <;> omega
  have : |m| ≤ ((C * H ^ C : ℕ) : ℤ) := w036682.trans (by exact_mod_cast w083233)
  push_cast at this
  exact absurd hC (not_lt.mpr this)

private lemma w866645 (hsum : w996544) (n : ℕ) (hn : 3 ≤ n) (φ : ℤ[X]) (H : ℕ)
    (hsq : w285537 n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) (m : ℤ) (hm : m ≠ 0) :
    {p : ℤ × ℤ | w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.Finite := by
  obtain ⟨N₁, hN₁⟩ := hsum n hn 1
  set S := {p : ℤ × ℤ | w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  set B : ℤ := N₁ * H ^ N₁ * |m|
  have w657095 : (S ∩ {p | B < max |p.1| |p.2|}).Finite := by
    refine Set.finite_of_encard_le_coe (k := N₁) ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hp, w740289⟩ := hN₁ φ H m _ hsq hH hm (fun p hp => hp.1) hlt
    rw [pow_one] at w740289
    exact absurd hp.2 (not_lt.mpr w740289)
  refine (w657095.union ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B))).subset ?_
  rintro ⟨x, y⟩ hp
  by_cases hb : B < max |x| |y|
  · exact Or.inl ⟨hp, hb⟩
  · rw [not_lt, max_le_iff, abs_le, abs_le] at hb
    exact Or.inr ⟨⟨hb.1.1, hb.1.2⟩, ⟨hb.2.1, hb.2.2⟩⟩

theorem w597288 : w625066 := by
  intro hsum
  have hL := w491633 hsum
  refine ⟨hL, fun n hn φ hsq => ?_⟩
  obtain ⟨w098477, C, w188591⟩ := hL n hn
  set H : ℕ := ∑ i ∈ Finset.range (φ.natDegree + 1), (φ.coeff i).natAbs
  have hH : ∀ i, |φ.coeff i| ≤ H := by
    intro i
    by_cases hi : i ≤ φ.natDegree
    · rw [← Int.natCast_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun j => (φ.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi), abs_zero]
      positivity
  set S : ℤ → Set (ℤ × ℤ) := fun m => {p : ℤ × ℤ | w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  have hfin : ∀ m, (S m).Finite := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · exact w725473 n φ hsq
    · exact w866645 hsum n hn φ H hsq hH m hm
  set K : ℤ := ((C * H ^ C : ℕ) : ℤ)
  refine ⟨w098477 + ∑ m ∈ Finset.Icc (-K) K, (S m).ncard, fun m => ?_⟩
  by_cases hm : K < |m|
  · refine (w188591 φ H m hsq hH (by simpa [K] using hm)).trans ?_
    exact_mod_cast Nat.le_add_right _ _
  · rw [not_lt, abs_le] at hm
    change (S m).encard ≤ _
    rw [← (hfin m).cast_ncard_eq]
    have hmem : m ∈ Finset.Icc (-K) K := Finset.mem_Icc.mpr hm
    have := Finset.single_le_sum (f := fun m => (S m).ncard) (fun _ _ => Nat.zero_le _) hmem
    exact_mod_cast this.trans (Nat.le_add_left _ _)

end w387988.Integral
