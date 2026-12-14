module
public import P.M26446

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace w874860

open PowerSeries

theorem w061297 (B x y : PowerSeries ℂ) (j : ℕ) (hB : constantCoeff B = 1)
    (hxy : ∀ k < j, coeff k x = coeff k y) :
    coeff j ((B - 1) * x) = coeff j ((B - 1) * y) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases Nat.eq_zero_or_pos p.1 with h | h
  · have h0 : coeff 0 (B - 1) = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, hB, map_one, sub_self]
    rw [h, h0, zero_mul, zero_mul]
  · rw [hxy p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]

theorem w188959 (B : PowerSeries ℂ) (hB : constantCoeff B = 1)
    (x y : PowerSeries ℤ) (e : ℕ)
    (h : ∀ j < e, ⌊(coeff j (B * x.map (Int.castRingHom ℂ))).re⌋ =
      ⌊(coeff j (B * y.map (Int.castRingHom ℂ))).re⌋) :
    ∀ j < e, coeff j x = coeff j y := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have w800715 : ∀ k < j, coeff k (x.map (Int.castRingHom ℂ)) =
        coeff k (y.map (Int.castRingHom ℂ)) := by
      intro k hk
      rw [coeff_map, coeff_map, ih k hk (hk.trans hj)]
    have key : ∀ z : PowerSeries ℤ, coeff j (B * z.map (Int.castRingHom ℂ)) =
        ((coeff j z : ℤ) : ℂ) + coeff j ((B - 1) * z.map (Int.castRingHom ℂ)) := by
      intro z
      rw [sub_mul, one_mul, map_sub, coeff_map, eq_intCast]
      ring
    have hj' := h j hj
    rw [key x, key y, w061297 B _ _ j hB w800715] at hj'
    simp only [Complex.add_re, Complex.intCast_re, Int.floor_intCast_add] at hj'
    exact add_right_cancel hj'

theorem w213246 {ι : Type} [Fintype ι] (B : PowerSeries ℂ) (a : ι → PowerSeries ℤ)
    (c : ι → ℤ) (j : ℕ) :
    coeff j (B * (∑ i, c i • a i).map (Int.castRingHom ℂ)) =
      ∑ i, (c i : ℂ) * coeff j (B * (a i).map (Int.castRingHom ℂ)) := by
  rw [map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, mul_smul_comm, map_zsmul, zsmul_eq_mul]

end w874860

open PowerSeries w874860 in
theorem w115902 : w874860 := by
  intro ι _ e S a B he hcard hS hB w700477
  classical
  set n := Fintype.card ι with hn
  set H : ℕ := ⌊3 * (n : ℝ) * S⌋₊ with hH
  set K : ℕ := ⌈(n : ℝ) * H * S⌉₊ with hK
  set A : (ι → ℕ) → PowerSeries ℤ := fun c => ∑ i, (c i : ℤ) • a i with hA
  set F : (ι → ℕ) → Fin e → ℤ := fun c j =>
    ⌊(coeff (j : ℕ) (B * (A c).map (Int.castRingHom ℂ))).re⌋ with hF
  set s : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (H + 1) with hs
  set t : Finset (Fin e → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) K with ht
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have w197085 : (0 : ℝ) ≤ n * H * S := by positivity
  have hnorm : ∀ c ∈ s, ∀ j < e,
      ‖coeff j (B * (A c).map (Int.castRingHom ℂ))‖ ≤ n * H * S := by
    intro c hc j hj
    rw [hA, w213246]
    calc ‖∑ i, (((c i : ℤ)) : ℂ) * coeff j (B * (a i).map (Int.castRingHom ℂ))‖
        ≤ ∑ i, ‖(((c i : ℤ)) : ℂ) * coeff j (B * (a i).map (Int.castRingHom ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : ι, (H : ℝ) * S := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hci : c i ≤ H :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hc i))
        rw [norm_mul, show ‖(((c i : ℤ)) : ℂ)‖ = (c i : ℝ) by simp]
        exact mul_le_mul (by exact_mod_cast hci) (w700477 i j hj) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = n * H * S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
        ring
  have hmaps : Set.MapsTo F s t := by
    intro c hc
    rw [Finset.mem_coe] at hc ⊢
    rw [ht, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hz := hnorm c hc j j.2
    have w795422 := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
    have w584558 : (n : ℝ) * H * S ≤ K := Nat.le_ceil _
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith [w795422.1])
    · exact Int.floor_le_iff.mpr (by push_cast; linarith [w795422.2])
  have hcs : s.card = (H + 1) ^ n := by
    rw [hs, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_range]
  have hct : t.card = (2 * K + 1) ^ e := by
    rw [ht, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    congr 1
    omega
  have h3 : 3 * (n : ℝ) * S < H + 1 := Nat.lt_floor_add_one _
  have hK' : (K : ℝ) < n * H * S + 1 := Nat.ceil_lt_add_one w197085
  have w036682 : 2 * K + 1 < (H + 1) ^ 2 := by
    have w152520 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    have hnS : (1 : ℝ) ≤ n * S := by nlinarith
    have w688553 : (2 * K + 1 : ℝ) < ((H : ℝ) + 1) ^ 2 := by
      nlinarith [mul_lt_mul_of_pos_right h3 (by linarith : (0 : ℝ) < H + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ n * S) w152520]
    exact_mod_cast w688553
  have hlt : t.card < s.card := by
    rw [hcs, hct]
    calc (2 * K + 1) ^ e < ((H + 1) ^ 2) ^ e := Nat.pow_lt_pow_left w036682 (by omega)
      _ = (H + 1) ^ (2 * e) := by rw [← pow_mul]
      _ ≤ (H + 1) ^ n := Nat.pow_le_pow_right (by omega) hcard
  obtain ⟨c, hc, c', hc', w713276, hFc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have w639332 := w188959 B hB (A c) (A c') e fun j hj => congrFun hFc ⟨j, hj⟩
  refine ⟨fun i => (c i : ℤ) - c' i, ?_, ?_, ?_⟩
  · intro h0
    apply w713276
    funext i
    have := congrFun h0 i
    simp only [Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
    exact this
  · intro i
    have h1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hc i)
    have h2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hc' i)
    have habs : |(c i : ℤ) - c' i| ≤ (H : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    have w014067 : (H : ℝ) ≤ 3 * n * S := Nat.floor_le (by positivity)
    show |(((c i : ℤ) - c' i : ℤ) : ℝ)| ≤ 3 * n * S
    rw [← Int.cast_abs]
    exact (Int.cast_le.mpr habs).trans (by exact_mod_cast w014067)
  · intro j hj
    have hsum : (∑ i, ((c i : ℤ) - c' i) • a i) = A c - A c' := by
      simp only [hA, sub_smul, Finset.sum_sub_distrib]
    show coeff j (∑ i, ((c i : ℤ) - c' i) • a i) = 0
    rw [hsum, map_sub, w639332 j hj, sub_self]

end w387988
