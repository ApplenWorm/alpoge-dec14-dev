import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w607525

theorem w414807 {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (c : ℕ → K) (y : K)
    (hc0 : c 0 = 1) (hc : ∀ j ≤ n, c j ∈ V)
    (h : ∑ j ∈ Finset.range (n + 1), c j * y ^ (n - j) = 0) : y ∈ V := by
  by_contra hy
  have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ V.zero_mem)
  have hinv : y⁻¹ ∈ V := (V.mem_or_inv_mem y).resolve_left hy
  rcases n with _ | n
  · simp [hc0] at h
  rw [Finset.sum_range_succ', hc0] at h
  simp only [Nat.sub_zero, one_mul] at h
  have key : y = -∑ j ∈ Finset.range (n + 1), c (j + 1) * y⁻¹ ^ j := by
    have w462571 : y ^ n ≠ 0 := pow_ne_zero _ hy0
    apply mul_left_cancel₀ w462571
    have e1 : ∀ j ∈ Finset.range (n + 1), y ^ n * (c (j + 1) * y⁻¹ ^ j) =
        c (j + 1) * y ^ (n + 1 - (j + 1)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - (j + 1) = n - j by omega, pow_sub₀ _ hy0 hj', inv_pow]
      ring
    rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl e1, ← pow_succ]
    linear_combination h
  apply hy
  rw [key]
  refine V.neg_mem _ (V.sum_mem fun j hj => V.mul_mem _ _ (hc _ ?_) (V.pow_mem hinv _))
  have := Finset.mem_range.mp hj
  omega

theorem w965707 {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (a : K) (E T : ℕ → K)
    (ha : a ∈ V) (w076856 : E 0 = 1)
    (hrec : ∀ j : ℕ, (j : K) * E j = -∑ i ∈ Finset.range j, E i * T (j - i))
    (hT : ∀ t, 0 < t → t ≤ n → a * T t ∈ V) :
    ∀ j ≤ n, a ^ j * (j.factorial : K) * E j ∈ V := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  rcases j with _ | j
  · simp [w076856, V.one_mem]
  have eq : a ^ (j + 1) * ((j + 1).factorial : K) * E (j + 1) =
      -∑ i ∈ Finset.range (j + 1), ((j.factorial / i.factorial : ℕ) : K) *
        (a ^ i * (i.factorial : K) * E i) * a ^ (j - i) * (a * T (j + 1 - i)) := by
    have h1 : a ^ (j + 1) * ((j + 1).factorial : K) * E (j + 1) =
        a ^ (j + 1) * (j.factorial : K) * (((j + 1 : ℕ) : K) * E (j + 1)) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h1, hrec, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hf : (j.factorial : K) = ((j.factorial / i.factorial : ℕ) : K) * (i.factorial : K) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi')]
    have hp : a ^ (j + 1) = a ^ i * a ^ (j - i) * a := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [hf, hp]; ring
  rw [eq]
  refine V.neg_mem _ (V.sum_mem fun i hi => ?_)
  have hi' : i < j + 1 := Finset.mem_range.mp hi
  refine V.mul_mem _ _ (V.mul_mem _ _ (V.mul_mem _ _ (natCast_mem V _) (ih i hi' (by omega)))
    (V.pow_mem ha _)) (hT _ (by omega) (by omega))

theorem w598898 {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (θ a : K) (E T : ℕ → K)
    (ha : a ∈ V) (w076856 : E 0 = 1)
    (hrec : ∀ j : ℕ, (j : K) * E j = -∑ i ∈ Finset.range j, E i * T (j - i))
    (hsum : ∑ j ∈ Finset.range (n + 1), E j * θ ^ (n - j) = 0)
    (hT : ∀ t, 0 < t → t ≤ n → a * T t ∈ V) : (n.factorial : K) * a * θ ∈ V := by
  have hs := w965707 V n a E T ha w076856 hrec hT
  refine w414807 V n (fun j => E j * ((n.factorial : K) * a) ^ j) _ (by simp [w076856]) ?_ ?_
  · intro j hj
    have hd : j.factorial ∣ n.factorial ^ j := by
      rcases j with _ | j
      · simp
      · exact dvd_pow (Nat.factorial_dvd_factorial hj) (by omega)
    have : E j * ((n.factorial : K) * a) ^ j =
        (a ^ j * (j.factorial : K) * E j) * ((n.factorial ^ j / j.factorial : ℕ) : K) := by
      have hc : ((n.factorial ^ j : ℕ) : K) =
          (j.factorial : K) * ((n.factorial ^ j / j.factorial : ℕ) : K) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
      rw [mul_pow, ← Nat.cast_pow, hc]; ring
    rw [this]
    exact V.mul_mem _ _ (hs j hj) (natCast_mem V _)
  · have e : ∀ j ∈ Finset.range (n + 1), E j * ((n.factorial : K) * a) ^ j *
        ((n.factorial : K) * a * θ) ^ (n - j) =
          ((n.factorial : K) * a) ^ n * (E j * θ ^ (n - j)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_pow _ θ, show ((n.factorial : K) * a) ^ n = ((n.factorial : K) * a) ^ j *
        ((n.factorial : K) * a) ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hj']]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hsum, mul_zero]

end w607525

namespace w607525

theorem v795506 {K : Type} [Field K] (φ d q : K) (hq : q ≠ 0) (w t : ℕ) :
    (φ * d ^ w) ^ t = (q ^ (w * t))⁻¹ * (φ * (d * q) ^ w) ^ t := by
  field_simp
  ring

end w607525

theorem w607525 : w269324 := by
  intro hL hML w351038 N₀ N w K _ _ _ X s b hB w795580 hN hw v w573381 φ hφ w462405 V hV
  obtain ⟨A, hA⟩ := w351038 N₀ N w
  have w238666 := hA K X s b hB w795580 hN hw v φ hφ w462405
  obtain ⟨β, w624338⟩ := hL.w762185 w687479 v fun n => w573381.apply_natCast_le_one (by simp) (by simp)
  obtain ⟨w592256, hfd, -⟩ := hL.w308158 w687479 K X s b hB
  have w344415 := hB.two
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => V.valuation (X.x - algebraMap w687479 K (b j)))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hx : ∀ c, X.x ≠ algebraMap w687479 K c := fun c h => w592256 (h ▸ isAlgebraic_algebraMap c)
  have : FiniteDimensional w687479⟮X.x⟯ K := hfd
  set θ := φ * (X.x - algebraMap w687479 K (b i)) ^ w with hθ
  set q := ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap w687479 K (b l)) with hq
  set q' : w687479⟮X.x⟯ :=
    ∏ l ∈ Finset.univ.erase i, (AdjoinSimple.gen w687479 X.x - algebraMap w687479 w687479⟮X.x⟯ (b l))
  have w985840 : algebraMap w687479⟮X.x⟯ K q' = q := by
    simp only [q', q, map_prod, map_sub, AdjoinSimple.algebraMap_gen,
      ← IsScalarTower.algebraMap_apply]
  have w190203 : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hx _)
  have w450383 : v809484 X b = (X.x - algebraMap w687479 K (b i)) * q :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  obtain ⟨e, he0, hrec, hsum⟩ := hL.w053241 w687479⟮X.x⟯ K θ
  set n := finrank w687479⟮X.x⟯ K with hn
  have hnN : n ≤ N := by
    have : n = v957260 X := rfl
    nlinarith
  set a : K := (N.factorial : K) ^ N with ha
  have key := w607525.w598898 V n θ a (fun j => algebraMap w687479⟮X.x⟯ K (e j))
    (fun t => algebraMap w687479⟮X.x⟯ K (Algebra.trace w687479⟮X.x⟯ K (θ ^ t)))
    (V.pow_mem (natCast_mem V _) _)
    (by simp [he0]) ?_ ?_ ?_
  · obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hnN
    have : (N.factorial : K) ^ (N + 1) * φ * (X.x - algebraMap w687479 K (b i)) ^ w =
        (c : K) * ((n.factorial : K) * a * θ) := by
      have hc' : (N.factorial : K) = (n.factorial : K) * c := by rw [hc, Nat.cast_mul]
      rw [hθ, ha, pow_succ]
      linear_combination ((N.factorial : K) ^ N * φ * (X.x - algebraMap w687479 K (b i)) ^ w) * hc'
    refine ⟨i, ?_⟩
    rw [this]
    exact V.mul_mem _ _ (natCast_mem V c) key
  · intro j
    have := congrArg (algebraMap w687479⟮X.x⟯ K) (hrec j)
    simpa only [map_neg, map_sum, map_mul, map_natCast] using this
  · simpa only [Algebra.smul_def] using hsum
  · intro t ht w147913
    have hnd : n = v957260 X := rfl
    have hC := (w238666 t ht (by omega)).1 w573381
    obtain ⟨hIs, w375690⟩ := hL.w110439 w687479 K X s b hB w φ hφ t
    set p := v159054 X ((φ * v809484 X b ^ w) ^ t) with hp
    have hM := hML w687479 K β V X.x s (w * t) b i (C ((N.factorial : w687479) ^ N) * p) ?_ hB.inj w344415
      hx ?_
      (fun j => hi j (Finset.mem_univ j)) ?_
    · convert hM using 1
      have w000881 : aeval X.x p = algebraMap w687479⟮X.x⟯ K (aeval (AdjoinSimple.gen w687479 X.x) p) := by
        rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      have w373074 : θ ^ t = (q' ^ (w * t))⁻¹ • ((φ * v809484 X b ^ w) ^ t) := by
        rw [Algebra.smul_def, map_inv₀, map_pow, w985840, w450383, hθ]
        exact w607525.v795506 φ _ q w190203 w t
      have w545690 : aeval (AdjoinSimple.gen w687479 X.x) p =
          Algebra.trace w687479⟮X.x⟯ K ((φ * v809484 X b ^ w) ^ t) := hIs
      rw [aeval_mul, aeval_C, w000881, w545690, w373074, LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀,
        map_pow (algebraMap w687479⟮X.x⟯ K), w985840, ha, map_pow (algebraMap w687479 K),
        map_natCast (algebraMap w687479 K)]
      ring
    · intro c
      rw [hV c, w624338]
      exact NNReal.coe_le_one
    · calc (C ((N.factorial : w687479) ^ N) * p).natDegree ≤ p.natDegree := natDegree_C_mul_le _ _
        _ ≤ (s - 2) * w * t := w375690
        _ ≤ (s - 1) * (w * t) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · intro j hj
      have w713276 : b i - b j ≠ 0 := sub_ne_zero.mpr (hB.inj.ne hj.symm)
      have hρ : (0 : ℝ) < β (b i - b j) :=
        NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff β).mpr w713276))
      have hP := hL.poly w687479 β (b i) _ hρ
      rw [hP.mul, hP.const]
      have h1 := hC i j hj
      rw [w624338] at h1
      push_cast [map_pow, one_mul] at h1 ⊢
      exact h1

end w439130.w893729.w303889
