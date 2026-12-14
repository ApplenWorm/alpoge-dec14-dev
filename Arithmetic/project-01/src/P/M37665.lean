module
public import Mathlib

@[expose] public section

namespace w439130.w056416

open Height Module MvPolynomial

theorem w778936 {R y : ℝ} (hR : 0 ≤ R) (w163894 : R ≤ y) {m j : ℕ} (hj : j < m) :
    R ^ (m - j) * y ^ j ≤ R * y ^ (m - 1) := by
  have e1 : m - j = (m - j - 1) + 1 := by omega
  have e2 : m - 1 = (m - j - 1) + j := by omega
  rw [e1, e2, pow_succ, pow_add]
  calc R ^ (m - j - 1) * R * y ^ j = R * (R ^ (m - j - 1) * y ^ j) := by ring
    _ ≤ R * (y ^ (m - j - 1) * y ^ j) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR w163894 _) (pow_nonneg (hR.trans w163894) _)) hR

theorem w295564 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) {m : ℕ} {x : L} {a : ℕ → L}
    {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (ha : ∀ j < m, v (a j) ≤ A * R ^ (m - j))
    (hx : x ^ m + ∑ j ∈ Finset.range m, a j * x ^ j = 0) :
    v x ≤ (1 + m * A) * R ∧ (IsNonarchimedean v → v x ≤ max 1 A * R) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at hx
  rcases eq_or_lt_of_le hR with w221876 | w157310
  · have ha0 : ∀ j < m, a j = 0 := fun j hj ↦ by
      have h := ha j hj
      rw [← w221876, zero_pow (by omega), mul_zero] at h
      exact v.eq_zero.mp (le_antisymm h (v.nonneg _))
    rw [Finset.sum_eq_zero fun j hj ↦ by rw [ha0 j (Finset.mem_range.mp hj), zero_mul],
      add_zero] at hx
    have hx0 : x = 0 := pow_eq_zero_iff (by omega) |>.mp hx
    subst hx0
    simp [← w221876]
  have hxm : v x ^ m = v (∑ j ∈ Finset.range m, a j * x ^ j) := by
    rw [← v.map_pow, eq_neg_of_add_eq_zero_left hx, v.map_neg]
  have w220495 : ∀ j < m, R ≤ v x → v (a j * x ^ j) ≤ A * R * v x ^ (m - 1) := fun j hj w163894 ↦ by
    rw [v.map_mul, v.map_pow]
    calc v (a j) * v x ^ j ≤ A * R ^ (m - j) * v x ^ j := by gcongr; exact ha j hj
      _ = A * (R ^ (m - j) * v x ^ j) := by ring
      _ ≤ A * (R * v x ^ (m - 1)) := mul_le_mul_of_nonneg_left (w778936 hR w163894 hj) hA
      _ = A * R * v x ^ (m - 1) := by ring
  have w462571 : v x ^ m = v x * v x ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  constructor
  · by_contra hlt
    push Not at hlt
    have e : (1 + m * A) * R = R + m * (A * R) := by ring
    rw [e] at hlt
    have w440726 : 0 ≤ (m : ℝ) * (A * R) := by positivity
    have w163894 : R ≤ v x := by linarith
    have hpos : 0 < v x ^ (m - 1) := pow_pos (w157310.trans_le w163894) _
    have h1 : v x * v x ^ (m - 1) ≤ m * (A * R) * v x ^ (m - 1) := by
      rw [← w462571, hxm]
      refine (v.sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j hj ↦ w220495 j (Finset.mem_range.mp hj) w163894).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring_nf
      rfl
    have := le_of_mul_le_mul_right h1 hpos
    linarith
  · intro hna
    by_contra hlt
    push Not at hlt
    have w163894 : R ≤ v x := le_trans (by nlinarith [le_max_left 1 A]) hlt.le
    have hpos : 0 < v x ^ (m - 1) := pow_pos (w157310.trans_le w163894) _
    obtain ⟨j, hj, hle⟩ := hna.finset_image_add_of_nonempty (g := fun j ↦ a j * x ^ j)
      (Finset.nonempty_range_iff.mpr hm.ne')
    have h1 : v x * v x ^ (m - 1) ≤ A * R * v x ^ (m - 1) := by
      rw [← w462571, hxm]
      exact hle.trans (w220495 j (Finset.mem_range.mp hj) w163894)
    have h2 := le_of_mul_le_mul_right h1 hpos
    have h3 : A * R ≤ max 1 A * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR
    linarith

theorem w566132 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (z : ℤ) :
    v (z : L) ≤ |(z : ℝ)| := by
  have hn : ∀ n : ℕ, v (n : L) ≤ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      calc v ((n : L) + 1) ≤ v n + v 1 := v.add_le _ _
        _ ≤ n + 1 := by rw [v.map_one]; linarith
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using hn n
  · simpa using hn n

theorem w896068 {L κ : Type*} [Field L] [CharZero L] [Finite κ]
    (v : AbsoluteValue L ℝ) {p : MvPolynomial κ ℚ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℚ)
    (w : κ → L) (B : (κ →₀ ℕ) → ℝ)
    (hB : ∀ s ∈ p.support, v (algebraMap ℚ L (c * p.coeff s)) ≤ B s) :
    v (algebraMap ℚ L c * aeval w p) ≤ (∑ s ∈ p.support, B s) * (⨆ k, v (w k)) ^ d := by
  rw [aeval_def, eval₂_eq, Finset.mul_sum, Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
  rw [← mul_assoc, ← map_mul, v.map_mul, v.map_prod]
  refine mul_le_mul (hB s hs) ?_ (Finset.prod_nonneg fun _ _ ↦ v.nonneg _)
    ((v.nonneg _).trans (hB s hs))
  simp_rw [v.map_pow]
  rw [hp.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  exact Finite.le_ciSup (fun j ↦ v (w j)) i

theorem w446871 {L κ : Type*} [Field L] [CharZero L]
    [Finite κ] {v : AbsoluteValue L ℝ} (w573381 : IsNonarchimedean v) {p : MvPolynomial κ ℚ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℚ) (w : κ → L)
    (hB : ∀ s ∈ p.support, v (algebraMap ℚ L (c * p.coeff s)) ≤ 1) :
    v (algebraMap ℚ L c * aeval w p) ≤ (⨆ k, v (w k)) ^ d := by
  have hS : 0 ≤ ⨆ k, v (w k) := Real.iSup_nonneg_of_nonnegHomClass v _
  rw [aeval_def, eval₂_eq, Finset.mul_sum]
  rcases p.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, v.map_zero]
    positivity
  obtain ⟨s, hs, hle⟩ := w573381.finset_image_add_of_nonempty
    (g := fun s ↦ algebraMap ℚ L c * (algebraMap ℚ L (p.coeff s) * ∏ i ∈ s.support, w i ^ s i)) h
  refine hle.trans ?_
  rw [← mul_assoc, ← map_mul, v.map_mul, v.map_prod]
  rw [← one_mul ((⨆ k, v (w k)) ^ d)]
  refine mul_le_mul (hB s hs) ?_ (Finset.prod_nonneg fun _ _ ↦ v.nonneg _) zero_le_one
  simp_rw [v.map_pow]
  rw [hp.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  exact Finite.le_ciSup (fun j ↦ v (w j)) i

open AdmissibleAbsValues Function in
theorem w922722 {K : Type*} [Field K] [AdmissibleAbsValues K]
    {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact HasFiniteMulSupport.iSup fun i ↦ hasFiniteMulSupport i.prop

open AdmissibleAbsValues in
theorem w206194 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι κ : Type*}
    [Finite ι] [Finite κ] {y : ι → K} {w : κ → K} (hw : w ≠ 0) {T : ℕ} {D : ℝ} (hD : 1 ≤ D)
    (w075085 : ∀ v : AbsoluteValue K ℝ, ∀ i, v (y i) ≤ D * (⨆ k, v (w k)) ^ T)
    (hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∀ i, v (y i) ≤ (⨆ k, v (w k)) ^ T) :
    mulHeight y ≤ D ^ totalWeight K * mulHeight w ^ T := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) (one_le_pow₀ (one_le_mulHeight w))
  have hS : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ k, v (w k) := fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  rw [mulHeight_eq hy, mulHeight_eq hw, mul_pow, ← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass ..)
    (mul_nonneg (pow_nonneg hD0 _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ ↦ hS v) _))
  · rw [show D ^ totalWeight K = (archAbsVal.map fun _ ↦ D).prod by
        rw [Multiset.map_const', Multiset.prod_replicate]; rfl,
      ← Multiset.prod_map_pow, ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ ↦ Real.iSup_le (w075085 v) (mul_nonneg hD0 (pow_nonneg (hS v) _))
  · rw [finprod_pow (w922722 hw)]
    exact finprod_le_finprod₀ (w922722 hy)
      (fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass ..)
      ((w922722 hw).pow T)
      fun v ↦ Real.iSup_le (hnon v.val (isNonarchimedean _ v.prop)) (pow_nonneg (hS _) _)

theorem w831154 {ι κ : Type*} [Finite ι] [Finite κ] (T : ℕ) (m : ι → ℕ)
    (Q : ι → ℕ → MvPolynomial κ ℚ) (hQ : ∀ i j, (Q i j).IsHomogeneous (j * T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Type) [Field L] [NumberField L] (x : ι → L) (w : κ → L), w ≠ 0 →
      (∀ i, x i ^ m i + ∑ j ∈ Finset.range (m i), aeval w (Q i (m i - j)) * x i ^ j = 0) →
        logHeight x ≤ T * logHeight w + C * finrank ℚ L := by
  classical
  have := Fintype.ofFinite ι
  set N : ℕ := ∏ i, ∏ k ∈ Finset.range (m i + 1), ∏ s ∈ (Q i k).support, ((Q i k).coeff s).den
    with hN
  have w595136 : 0 < N :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun k _ ↦ Finset.prod_pos fun s _ ↦ Rat.den_pos _
  have hint : ∀ i k, 1 ≤ k → k ≤ m i → ∀ s, ∃ z : ℤ, (N : ℚ) ^ k * (Q i k).coeff s = z := by
    intro i k w578897 hk s
    by_cases hs : s ∈ (Q i k).support
    · obtain ⟨r, hr⟩ : ((Q i k).coeff s).den ∣ N := by
        rw [hN]
        exact (Finset.dvd_prod_of_mem (fun s ↦ ((Q i k).coeff s).den) hs).trans <|
          (Finset.dvd_prod_of_mem (fun k ↦ ∏ s ∈ (Q i k).support, ((Q i k).coeff s).den)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
            (Finset.dvd_prod_of_mem (fun i ↦ ∏ k ∈ Finset.range (m i + 1),
              ∏ s ∈ (Q i k).support, ((Q i k).coeff s).den) (Finset.mem_univ i))
      have hc : (N : ℚ) * (Q i k).coeff s = ((r * ((Q i k).coeff s).num : ℤ) : ℚ) := by
        rw [hr]
        push_cast
        rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]
      refine ⟨(N : ℤ) ^ (k - 1) * (r * ((Q i k).coeff s).num), ?_⟩
      have e : (N : ℚ) ^ k = N ^ (k - 1) * N := by
        rw [← pow_succ]
        congr 1
        omega
      rw [e, mul_assoc, hc]
      push_cast
      ring
    · rw [MvPolynomial.mem_support_iff, not_not] at hs
      exact ⟨0, by simp [hs]⟩
  set A : ℝ := ∑ i, ∑ k ∈ Finset.range (m i + 1), ∑ s ∈ (Q i k).support,
    |(((N : ℚ) ^ k * (Q i k).coeff s : ℚ) : ℝ)|
  set M : ℕ := ∑ i, m i
  have w671926 : 0 ≤ A := by positivity
  have hD : 1 ≤ 1 + (M : ℝ) * A := le_add_of_nonneg_right (by positivity)
  refine ⟨Real.log (1 + M * A), Real.log_nonneg hD, ?_⟩
  intro L _ _ x w hw hx
  have w188591 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr w595136.ne'
  have hS : ∀ v : AbsoluteValue L ℝ, 0 ≤ ⨆ k, v (w k) := fun v ↦
    Real.iSup_nonneg_of_nonnegHomClass v _
  let y : ι → L := (N : L) • x
  let b : ι → ℕ → L := fun i j ↦ algebraMap ℚ L ((N : ℚ) ^ (m i - j)) * aeval w (Q i (m i - j))
  have hy : ∀ i, y i ^ m i + ∑ j ∈ Finset.range (m i), b i j * y i ^ j = 0 := by
    intro i
    have e : ∀ j ∈ Finset.range (m i),
        b i j * y i ^ j = (N : L) ^ m i * (aeval w (Q i (m i - j)) * x i ^ j) := by
      intro j hj
      have hj := Finset.mem_range.mp hj
      have e2 : (N : L) ^ m i = (N : L) ^ (m i - j) * (N : L) ^ j := by
        rw [← pow_add]
        congr 1
        omega
      simp only [b, y, Pi.smul_apply, smul_eq_mul, map_pow, map_natCast, mul_pow, e2]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    simp only [y, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← mul_add, hx i, mul_zero]
  have w409383 : ∀ (v : AbsoluteValue L ℝ) (k : ℕ),
      (⨆ k, v (w k)) ^ (k * T) = ((⨆ k, v (w k)) ^ T) ^ k := fun v k ↦ by
    rw [← pow_mul, mul_comm]
  have w075085 : ∀ (v : AbsoluteValue L ℝ) i, ∀ j < m i,
      v (b i j) ≤ A * ((⨆ k, v (w k)) ^ T) ^ (m i - j) := by
    intro v i j hj
    refine (w896068 v (hQ i (m i - j)) _ w
      (fun s ↦ |(((N : ℚ) ^ (m i - j) * (Q i (m i - j)).coeff s : ℚ) : ℝ)|) fun s _ ↦ ?_).trans ?_
    · obtain ⟨z, hz⟩ := hint i (m i - j) (by omega) (by omega) s
      show v (algebraMap ℚ L ((N : ℚ) ^ (m i - j) * (Q i (m i - j)).coeff s)) ≤
        |(((N : ℚ) ^ (m i - j) * (Q i (m i - j)).coeff s : ℚ) : ℝ)|
      rw [hz, map_intCast, Rat.cast_intCast]
      exact w566132 v z
    · rw [w409383]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (pow_nonneg (hS v) _) _)
      refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ k ∈ Finset.range (m i + 1),
        ∑ s ∈ (Q i k).support, |(((N : ℚ) ^ k * (Q i k).coeff s : ℚ) : ℝ)|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun k ↦ ∑ s ∈ (Q i k).support,
        |(((N : ℚ) ^ k * (Q i k).coeff s : ℚ) : ℝ)|) (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (show m i - j < m i + 1 by omega))
  have hnon : ∀ (v : AbsoluteValue L ℝ), IsNonarchimedean v → ∀ i, ∀ j < m i,
      v (b i j) ≤ 1 * ((⨆ k, v (w k)) ^ T) ^ (m i - j) := by
    intro v w573381 i j hj
    rw [one_mul, ← w409383]
    refine w446871 w573381 (hQ i (m i - j)) _ w fun s _ ↦ ?_
    obtain ⟨z, hz⟩ := hint i (m i - j) (by omega) (by omega) s
    rw [hz, map_intCast]
    exact w573381.apply_intCast_le_one (by simp) v.map_one (fun a ↦ v.map_neg a)
  have hH := w206194 (K := L) (y := y) hw hD
    (fun v i ↦ (w295564 v w671926 (pow_nonneg (hS v) T) (w075085 v i) (hy i)).1.trans
      (mul_le_mul_of_nonneg_right (by
        gcongr
        exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        (pow_nonneg (hS v) T)))
    (fun v w573381 i ↦ by
      simpa using (w295564 v zero_le_one (pow_nonneg (hS v) T) (hnon v w573381 i)
        (hy i)).2 w573381)
  rw [mulHeight_smul_eq_mulHeight x w188591] at hH
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight x)
      ≤ Real.log ((1 + M * A) ^ totalWeight L * mulHeight w ^ T) :=
        Real.log_le_log (mulHeight_pos x) hH
    _ = T * Real.log (mulHeight w) + Real.log (1 + M * A) * finrank ℚ L := by
      rw [Real.log_mul (pow_pos (by linarith) _).ne' (pow_pos (mulHeight_pos w) _).ne',
        Real.log_pow, Real.log_pow, NumberField.totalWeight_eq_finrank]
      ring

end w439130.w056416
