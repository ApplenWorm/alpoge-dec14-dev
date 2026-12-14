import P.M19065
import P.M30612
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

def w830894 (n q : ℕ) : ℕ := 2 * (n + 1).factorial * q ^ (n + 2)

private theorem w765181 {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) {h : ℝ} (hh : 0 ≤ h) :
    ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) +
      ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) +
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
    (w830894 n q : ℝ) * (1 + h) := by
  have hm : ((q - n : ℕ) : ℝ) = q - n := Nat.cast_sub hnq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast hn.trans hnq
  have w731914 : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have w146387 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ w094685
  have w659182 : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hF : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  set F : ℝ := ((n + 1).factorial : ℝ) with w517647
  set Q : ℝ := (q : ℝ) ^ n with w880091
  have hC : (w830894 n q : ℝ) = 2 * F * (Q * (q : ℝ) ^ 2) := by
    simp only [w830894, w517647, w880091]
    push_cast
    ring
  have w484146 : (n : ℝ) + 1 ≤ F := by rw [hF]; nlinarith
  have w035044 : (n : ℝ) ≤ F := by linarith
  have w369937 : (n.factorial : ℝ) ≤ F := by rw [hF]; nlinarith
  have w374437 : (n : ℝ) * n.factorial ≤ F := by rw [hF]; nlinarith
  have hF0 : 0 ≤ F := by linarith
  have w239942 : Real.log ((n : ℝ) * n.factorial) ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * n.factorial)
    linarith
  have w591485 : 0 ≤ Real.log ((n : ℝ) * n.factorial) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hn1 w659182)
  have w667311 : Real.log n.factorial ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have w437485 : 0 ≤ Real.log n.factorial := Real.log_nonneg w659182
  have hm0 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have w125084 : ((q - n : ℕ) : ℝ) ≤ q := by rw [hm]; linarith
  have w985840 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have w348626 : 0 ≤ (q : ℝ) * h := mul_nonneg (by linarith) hh
  have hQq : (q : ℝ) ≤ Q * (q : ℝ) ^ 2 := by nlinarith
  have w857782 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) ≤ F * (Q * (q : ℝ) ^
      2) * h := by
    have ha : (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ q * ((n : ℝ) + 1) := by
        rw [hm]; nlinarith
    have w765080 : (n : ℝ) + 1 ≤ F * Q := by nlinarith
    calc _ ≤ (q * ((n : ℝ) + 1)) * (q * h) := mul_le_mul_of_nonneg_right ha w348626
      _ = ((n : ℝ) + 1) * ((q : ℝ) ^ 2 * h) := by ring
      _ ≤ (F * Q) * ((q : ℝ) ^ 2 * h) := mul_le_mul_of_nonneg_right w765080 (mul_nonneg (sq_nonneg _)
          hh)
      _ = F * (Q * (q : ℝ) ^ 2) * h := by ring
  have w944431 : ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) ≤ F * (Q * (q : ℝ) ^ 2) := by
    calc _ ≤ (q : ℝ) * F := mul_le_mul w125084 w239942 w591485 (by linarith)
      _ = F * q := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hQq hF0
  have w828013 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
      F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
    have w660186 : Real.log n.factorial + n * (q * h) ≤ F + F * (q * h) :=
      add_le_add w667311 (mul_le_mul_of_nonneg_right w035044 w348626)
    have w096747 : 0 ≤ Real.log n.factorial + n * (q * h) := add_nonneg w437485 (mul_nonneg (by
        linarith) w348626)
    calc _ ≤ (q : ℝ) * (Q * (F + F * (q * h))) :=
          mul_le_mul w125084 (mul_le_mul_of_nonneg_left w660186 (by linarith)) (mul_nonneg (by linarith)
              w096747) (by linarith)
      _ = F * (Q * q) + F * (Q * q ^ 2) * h := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
          have : Q * q ≤ Q * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left w985840 (by linarith)
          nlinarith
  rw [hC]
  nlinarith

theorem w496516 : w560610 w830894 := by
  classical
  intro K _ _ n q L hn hnq hgen x hx w328808
  have w579870 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have w993352 : n ≤ q := le_of_lt hnq
  have w262360 : ∀ j, L j ≠ 0 := fun j h => w328808 j (by rw [h, zero_dotProduct])
  have w098827 : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w557112 : ∀ s : Fin n → Fin q, Function.Injective s → (Matrix.of fun i j => L (s i)
      j).det ≠ 0 := by
    intro s hs
    have h : IsUnit (Matrix.of fun i j => L (s i) j) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp (hgen s hs)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  set E : Finset K := Finset.univ.image x ∪ Finset.univ.image (fun p : Fin q × Fin n => L p.1 p.2) ∪
    Finset.univ.image (fun j => L j ⬝ᵥ x) ∪
    Finset.univ.image (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det) with hE
  have w383449 : (⋃ z ∈ ((E.filter (· ≠ 0) : Finset K) : Set K),
      Function.mulSupport fun v : FinitePlace K => v z).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun z hz =>
      FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  set U : Finset (FinitePlace K) := w383449.toFinset with hU
  have w673609 : ∀ z ∈ E, z ≠ 0 → ∀ v, v ∉ U → v z = 1 := by
    intro z hz w333658 v w573381
    by_contra h
    exact w573381 (w383449.mem_toFinset.mpr
      (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, w333658⟩)) h))
  have hUx : ∀ i, x i ≠ 0 → ∀ v, v ∉ U → v (x i) = 1 := fun i =>
    w673609 _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem x (Finset.mem_univ i)))))
  have w844436 : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1 := fun j i =>
    w673609 _ (by
            rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Fin q × Fin n => L p.1 p.2) (Finset.mem_univ (j, i))))))
  have w978870 : ∀ j, ∀ v, v ∉ U → v (L j ⬝ᵥ x) = 1 := fun j =>
    w673609 _ (by rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => L j ⬝ᵥ x) (Finset.mem_univ j)))) (w328808 j)
  have w563258 : ∀ s : Fin n → Fin q, (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U →
      v (Matrix.of fun i j => L (s i) j).det = 1 := fun s =>
    w673609 _ (by
      rw [hE]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det)
          (Finset.mem_univ s)))
  have w686347 : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ w : InfinitePlace K, 0 < w467041 w y := by
    intro m y hy w
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (InfinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => w (y
        i))) i)
  have w017441 : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ v : FinitePlace K, 0 < w369295 v y := by
    intro m y hy v
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (FinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => v (y
        i))) i)
  have hxU : ∀ v, v ∉ U → w369295 v x = 1 := fun v w573381 =>
    w170864 hx v fun i h => hUx i h v w573381
  have hLU : ∀ v, v ∉ U → ∀ j, w369295 v (L j) = 1 := fun v w573381 j =>
    w170864 (w262360 j) v fun i h => w844436 j i h v w573381
  have w055743 : ∀ v : FinitePlace K,
      0 ≤ (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
          v.maximalIdeal.ne_bot)))
  have w541101 : ∀ v, v ∉ U →
      ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)) = 0 := by
    intro v w573381
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hxU v w573381, hLU v w573381 j, w978870 j v w573381]
    norm_num
  set T : Finset (FinitePlace K) := U.filter fun v =>
    (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
      ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)) with hT
  have w517172 : w306717 L x * (Module.finrank ℚ K : ℝ) =
      ∑ v ∈ U, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x))) := by
    unfold w306717
    rw [div_mul_cancel₀ _ w579870.ne']
    refine finsum_eq_sum_of_support_subset _ fun v w573381 => ?_
    by_contra h
    apply w573381
    show min _ _ = 0
    rw [w541101 v fun h' => h (Finset.mem_coe.mpr h'), min_eq_right (w055743 v)]
  have w154330 : Real.log (w285502 T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal :
      ℝ) := by
    unfold w285502
    exact Real.log_prod fun v _ => Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
        v.maximalIdeal.ne_bot)
  have w448554 : ∑ v ∈ U, ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)) =
      ∑ v ∈ T, ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)) +
        (w306717 L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (w285502 T)) := by
    rw [w517172, w154330, Finset.mul_sum]
    have h1 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)))
      (fun v => ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)))
    have h2 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)))
      (fun v => min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x))))
    rw [← hT] at h1 h2
    have h3 : ∑ v ∈ T, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ T, (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_congr rfl fun v w573381 => by
        rw [hT] at w573381
        exact min_eq_left (le_of_lt (Finset.mem_filter.mp w573381).2)
    have h4 : ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)))),
        min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          (∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)))),
          ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)) :=
      Finset.sum_congr rfl fun v w573381 => min_eq_right (not_lt.mp (Finset.mem_filter.mp w573381).2)
    linarith
  have w090468 : ∀ w : InfinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, w (L (fr i) ⬝ᵥ x) ≤ w (L j ⬝ᵥ x) := fun w =>
    w462457 w993352 (fun j => w (L j ⬝ᵥ x))
  have w759601 : ∀ v : FinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, v (L (fr i) ⬝ᵥ x) ≤ v (L j ⬝ᵥ x) := fun v =>
    w462457 w993352 (fun j => v (L j ⬝ᵥ x))
  choose w254510 w247414 w637550 using w090468
  choose w461042 w870223 w447969 using w759601
  refine ⟨T, w254510, w461042, ⟨fun w => hgen _ (w247414 w), fun v _ => hgen _ (w870223 v)⟩, ?_⟩
  have w776938 : ∀ w : InfinitePlace K,
      ∑ j, Real.log (w467041 w x * w467041 w (L j) / w (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (w467041 w x / w (L (w254510 w i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, w467041 w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (w254510 w i) j).det)) := fun w =>
    w375555 w.1 (fun m => (m : ℝ)) (fun m => Nat.cast_nonneg m)
      (fun t f B hB h => w696036 w t f B hB h) hn L x hx w328808 (w254510 w) (w247414 w) (w637550 w)
      (InfinitePlace.pos_iff.mpr (w557112 _ (w247414 w)))
      (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have w649034 : ∀ v : FinitePlace K,
      ∑ j, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (w369295 v x / v (L (w461042 v i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, w369295 v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) -
            Real.log (v (Matrix.of fun i j => L (w461042 v i) j).det)) := fun v =>
    w375555 v.1 (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun t f B hB h => w266678 v t f B hB h) hn L x hx w328808 (w461042 v) (w870223 v) (w447969 v)
      (FinitePlace.pos_iff.mpr (w557112 _ (w870223 v))) (mul_pos one_pos one_pos)
  have w581189 : Real.log (w126728 x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w x) +
      ∑ v ∈ U, Real.log (w369295 v x) := w347251 x U (w686347 x hx) (w017441 x hx) hxU
  have hG : ∀ j, Real.log (w126728 x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w x * w467041 w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)) := by
    intro j
    have hpf := w234214 (w328808 j) U (w978870 j)
    have hnn := w550939 (w262360 j) U (fun i h v w573381 => w844436 j i h v w573381)
    have w790517 : ∀ w : InfinitePlace K, Real.log (w467041 w x * w467041 w (L j) / w (L j ⬝ᵥ x)) =
        Real.log (w467041 w x) + Real.log (w467041 w (L j)) - Real.log (w (L j ⬝ᵥ x)) := fun w => by
      rw [Real.log_div (mul_pos (w686347 x hx w) (w686347 (L j) (w262360 j) w)).ne'
        (InfinitePlace.pos_iff.mpr (w328808 j)).ne', Real.log_mul (w686347 x hx w).ne' (w686347 (L j) (w262360
            j) w).ne']
    have w772004 : ∀ v : FinitePlace K, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)) =
        Real.log (w369295 v x) + Real.log (w369295 v (L j)) - Real.log (v (L j ⬝ᵥ x)) := fun v => by
      rw [Real.log_div (mul_pos (w017441 x hx v) (w017441 (L j) (w262360 j) v)).ne'
        (FinitePlace.pos_iff.mpr (w328808 j)).ne', Real.log_mul (w017441 x hx v).ne' (w017441 (L j) (w262360
            j) v).ne']
    rw [w581189]
    simp only [w790517, w772004, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hA : (q : ℝ) * Real.log (w126728 x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (w467041 w x * w467041 w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)) := by
    calc (q : ℝ) * Real.log (w126728 x) = ∑ _j : Fin q, Real.log (w126728 x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w x * w467041 w (L j) /
          w (L j ⬝ᵥ x)) +
          ∑ v ∈ U, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x))) := Finset.sum_le_sum fun j _
              => hG j
      _ = _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.mul_sum]
          congr 1 <;> exact Finset.sum_comm
  have hI2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (w467041 w x * w467041 w (L j) / w (L j
      ⬝ᵥ x)) ≤
      ∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (w467041 w x / w (L (w254510 w i) ⬝ᵥ x)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, w467041 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (w254510 w i) j).det))) := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (∑ i, Real.log (w467041 w x / w (L (w254510 w i) ⬝ᵥ x)) +
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, w467041 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (w254510 w i) j).det)))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [w776938 w])
              (Nat.cast_nonneg _)
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_add, Finset.mul_sum]
  have w392273 : ∑ v ∈ T, ∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)) ≤
      ∑ v ∈ T, ∑ i, Real.log (w369295 v x / v (L (w461042 v i) ⬝ᵥ x)) +
        ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, w369295 v (L
            j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (w461042 v
              i) j).det))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [w649034 v]
  have ha0 : 0 ≤ (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) := by positivity
  have w598843 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have w468990 : ∀ w : InfinitePlace K, -Real.log (w (Matrix.of fun i j => L (w254510 w i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro w
    have h0 := Real.posLog_sub_posLog_inv (x := w (Matrix.of fun i j => L (w254510 w i) j).det)
    have h1 := Real.posLog_nonneg (x := w (Matrix.of fun i j => L (w254510 w i) j).det)
    have h2 : Real.posLog (w (Matrix.of fun i j => L (w254510 w i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (w (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (w254510 w))
    linarith
  have hDF : ∀ v : FinitePlace K, -Real.log (v (Matrix.of fun i j => L (w461042 v i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro v
    have h0 := Real.posLog_sub_posLog_inv (x := v (Matrix.of fun i j => L (w461042 v i) j).det)
    have h1 := Real.posLog_nonneg (x := v (Matrix.of fun i j => L (w461042 v i) j).det)
    have h2 : Real.posLog (v (Matrix.of fun i j => L (w461042 v i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (v (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (w461042 v))
    linarith
  have w447559 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, w467041 w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (w254510 w i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, w467041 w (L j))) +
        ((q - n : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log ((n : ℝ) * n.factorial)) +
        ((q - n : ℕ) : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, w467041 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
              ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left (w468990 w) w598843]) (Nat.cast_nonneg _)
      _ = _ := by
          have e : ∀ w : InfinitePlace K, (w.mult : ℝ) *
              (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, w467041 w (L
                  j))) +
                ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) =
              ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ((w.mult : ℝ) * Real.log (max 1 (⨆
                  j, w467041 w (L j)))) +
                ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) * (w.mult : ℝ) +
                ((q - n : ℕ) : ℝ) * ((w.mult : ℝ) *
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i)
                      j).det)⁻¹) := fun w => by ring
          rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, w098827]
          ring
  have w063673 : ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j,
      w369295 v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (w461042 v
              i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ∑ v ∈ U, Real.log (max 1 (⨆ j, w369295 v (L
          j))) +
        ((q - n : ℕ) : ℝ) * ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L
            (s i) j).det)⁻¹ := by
    have w844420 : Real.log ((1 : ℝ) * 1) = 0 := by norm_num
    calc _ ≤ ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, w369295
           v (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) :=
          Finset.sum_le_sum fun v _ => by
            rw [w844420]; linarith [mul_le_mul_of_nonneg_left (hDF v) w598843]
      _ ≤ ∑ v ∈ U, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, w369295 v
          (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (by
              rw [hT]; exact Finset.filter_subset _ _) fun v _ _ => ?_
          exact add_nonneg (mul_nonneg ha0 (Real.log_nonneg (le_max_left _ _)))
            (mul_nonneg w598843 (Finset.sum_nonneg fun s _ => Real.posLog_nonneg))
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSM := w672516 hn L U w844436
  have hP : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, w467041 w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, w369295 v (L j))))) := by
    have w221939 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
        ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ =
        ∑ s : Fin n → Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
          ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [w221939]
    calc _ ≤ ∑ _s : Fin n → Fin q, ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
          n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, w467041 w (L j))) +
            ∑ v ∈ U, Real.log (max 1 (⨆ j, w369295 v (L j))))) :=
          Finset.sum_le_sum fun s _ => w284120 L s U (w563258 s)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  obtain ⟨w827879, hD0, -, -⟩ := w645750 K n q L ∅
  have w032394 := w765181 hn w993352 w827879
  have w502788 : 1 + w224273 L ≤ w767044 L := by unfold w767044; linarith
  have w819175 : (0 : ℝ) ≤ w830894 n q := Nat.cast_nonneg _
  set w612121 := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, w467041 w (L j))) with hSI
  set w341306 := ∑ v ∈ U, Real.log (max 1 (⨆ j, w369295 v (L j))) with w045178
  have w266371 : 0 ≤ w612121 + w341306 := by
    rw [hSI, w045178]
    exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        (le_max_left _ _)))
      (Finset.sum_nonneg fun v _ => Real.log_nonneg (le_max_left _ _))
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have w307765 : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
  have h1 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (w612121 + w341306) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * ((Module.finrank ℚ K : ℝ) * w224273 L)) :=
    mul_le_mul_of_nonneg_left hSM ha0
  have h3 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
      n * (w612121 + w341306))) ≤
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (q * ((Module.finrank ℚ K : ℝ) * w224273 L)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hSM w143865)) w307765) w598843
  have h2 := mul_le_mul_of_nonneg_left hP w598843
  have h4 := mul_le_mul_of_nonneg_left (w032394.trans (mul_le_mul_of_nonneg_left w502788 w819175)) w579870.le
  have w036682 : (q : ℝ) * Real.log (w126728 x) ≤
      ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (w467041 w x / w (L (w254510 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (w369295 v x / v (L (w461042 v i) ⬝ᵥ x))) +
      w306717 L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (w285502 T) +
      (w830894 n q : ℝ) * w767044 L * (Module.finrank ℚ K : ℝ) := by
    linarith [hA, w448554, hI2, w392273, w447559, w063673, h1, h2, h3, h4]
  have w223204 : (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ w579870.ne'
  show (q : ℝ) * (Real.log (w126728 x) / (Module.finrank ℚ K : ℝ)) ≤
    ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (w467041 w x / w (L (w254510 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (w369295 v x / v (L (w461042 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ) +
      w306717 L x - (n.choose 2 : ℝ) * (Real.log (w285502 T) / (Module.finrank ℚ K : ℝ)) +
      (w830894 n q : ℝ) * w767044 L
  calc (q : ℝ) * (Real.log (w126728 x) / (Module.finrank ℚ K : ℝ)) =
        (q : ℝ) * Real.log (w126728 x) * (Module.finrank ℚ K : ℝ)⁻¹ := by ring
    _ ≤ (((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (w467041 w x / w (L (w254510 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (w369295 v x / v (L (w461042 v i) ⬝ᵥ x))) +
      w306717 L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (w285502 T) +
      (w830894 n q : ℝ) * w767044 L * (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right w036682 (inv_nonneg.mpr w579870.le)
    _ = _ := by
        rw [show ∀ a b c e : ℝ, (a + b * (Module.finrank ℚ K : ℝ) - c + e * (Module.finrank ℚ K :
            ℝ)) *
            (Module.finrank ℚ K : ℝ)⁻¹ = a * (Module.finrank ℚ K : ℝ)⁻¹ +
              b * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) - c * (Module.finrank ℚ
                  K : ℝ)⁻¹ +
              e * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) from fun a b c e => by
                  ring, w223204]
        ring

end w403962.w560503
