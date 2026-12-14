import P.M42299

section

noncomputable section

namespace w403962.w262670

open NumberField Module

private theorem w296561 {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (q : ℕ) (hq : ∀ q' : ℕ, q'.Prime → q' ≠ q → w (q' : F) = 1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    w ((∏ p ∈ P, p ^ k p : ℕ) : F) = if q ∈ P then w (q : F) ^ k q else 1 := by
  simp_rw [Nat.cast_prod, map_prod, Nat.cast_pow, map_pow]
  split_ifs with h
  · refine Finset.prod_eq_single_of_mem q h fun p hp w713276 => ?_
    rw [hq p (hP p hp) w713276, one_pow]
  · refine Finset.prod_eq_one fun p hp => ?_
    rw [hq p (hP p hp) (fun e => h (e ▸ hp)), one_pow]

private theorem w895082 (F : Type) [Field F] [NumberField F] (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hd : ∀ p ∈ P, (p : ℤ) ∣ discr F) :
    ∑ p ∈ P, Real.log p ≤ Real.log |(discr F : ℝ)| := by
  have hdvd : (∏ p ∈ P, p) ∣ (discr F).natAbs := Finset.prod_primes_dvd _
    (fun p hp => (hP p hp).prime) fun p hp => Int.natCast_dvd.1 (hd p hp)
  have hle : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((discr F).natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) hdvd
  rw [← Real.log_prod fun p hp => by exact_mod_cast (hP p hp).ne_zero, ← Int.cast_abs,
    ← Nat.cast_natAbs, ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast Finset.prod_pos fun p hp => (hP p hp).pos) hle

theorem w038293 (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ) (hA : 0 < A) (hfin : (Function.support n).Finite)
    (hn : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) :
    ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
      (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
      (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
        n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
      ∑ w ∈ S, -Real.log (w (u : F)) ≤
        finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|) := by
  obtain ⟨q, hq, hsum⟩ := w997040 F
  classical
  have w671926 : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set T := hfin.toFinset with hT
  have w510844 : ∀ w, w ∈ T ↔ n w ≠ 0 := fun w => by simp [hT]
  have w423175 : ∀ w : FinitePlace F, (1 : ℝ) < q w := fun w => by exact_mod_cast (hq w).1.one_lt
  have w237561 : ∀ w : FinitePlace F,
      Real.log (q w) ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_le_log (by linarith [w423175 w]) (by exact_mod_cast (hq w).2.1)
  have hnn : ∀ w, 0 ≤ n w := fun w =>
    (hn w).elim (fun h => h.ge) fun h => (Real.log_pos (w423175 w)).le.trans ((w237561 w).trans h)
  have w555781 : ∀ w ∈ T, Real.log (q w) ≤ n w := fun w hw =>
    (hn w).elim (fun h => absurd h ((w510844 w).1 hw)) fun h => (w237561 w).trans h
  set Q := T.image q
  have hQp : ∀ p ∈ Q, p.Prime := by
    intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hq w).1
  have w083048 : ∀ p ∈ Q, 0 < Real.log p := fun p hp =>
    Real.log_pos (by exact_mod_cast (hQp p hp).one_lt)
  let w770535 : ℕ → ℝ := fun p => ∑ w ∈ T with q w = p, n w
  have w474770 : ∀ p, 0 ≤ w770535 p := fun p => Finset.sum_nonneg fun w _ => hnn w
  have w432178 : ∀ w ∈ T, n w ≤ w770535 (q w) := fun w hw =>
    Finset.single_le_sum (f := n) (fun w _ => hnn w) (Finset.mem_filter.2 ⟨hw, rfl⟩)
  have w600187 : ∑ᶠ w, n w = ∑ p ∈ Q, w770535 p := by
    rw [finsum_eq_sum n hfin, ← hT]
    exact (Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem q hw) n).symm
  have w757490 : ∀ p ∈ Q, Real.log p ≤ w770535 p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    exact (w555781 w hw).trans (w432178 w hw)
  let w598983 : ℕ → Prop := fun p => (p : ℤ) ∣ discr F ∨ A * Real.log p < w770535 p
  let k : ℕ → ℕ := fun p => if w598983 p then ⌊w770535 p / (A * Real.log p)⌋₊ + 1 else 1
  have w306636 : ∀ p, k p ≠ 0 := fun p => by
    simp only [k]
    split_ifs <;> omega
  have w860707 : ∀ p ∈ Q, w598983 p → (k p : ℝ) * Real.log p ≤ w770535 p / A + Real.log p := by
    intro p hp hc
    have hl := w083048 p hp
    have hx : (⌊w770535 p / (A * Real.log p)⌋₊ : ℝ) ≤ w770535 p / (A * Real.log p) :=
      Nat.floor_le (div_nonneg (w474770 p) (mul_pos w671926 hl).le)
    simp only [k, ite_eq_left hc]
    push_cast
    calc ((⌊w770535 p / (A * Real.log p)⌋₊ : ℝ) + 1) * Real.log p
        ≤ (w770535 p / (A * Real.log p) + 1) * Real.log p := by gcongr
      _ = w770535 p / A + Real.log p := by field_simp
  have w053627 : ∀ p ∈ Q, (k p : ℝ) * Real.log p ≤ 2 * w770535 p := by
    intro p hp
    by_cases hc : w598983 p
    · linarith [w860707 p hp hc, div_le_self (w474770 p) hA1, w757490 p hp]
    · simp only [k, ite_eq_right hc]
      push_cast
      linarith [w757490 p hp, w474770 p]
  set w993658 := Q.filter w598983
  have w632109 : ∀ p ∈ w993658, p.Prime := fun p hp => hQp p (Finset.mem_filter.1 hp).1
  have w107972 := fun w => w296561 (F := F) w (q w) (hq w).2.2.2.1
  refine ⟨∏ p ∈ Q, p ^ k p, T.filter (fun w => w598983 (q w)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hQp p hp).ne_zero
  · rw [w600187, Nat.cast_prod, Finset.mul_sum,
      Real.log_prod fun p hp => by exact_mod_cast pow_ne_zero _ (hQp p hp).ne_zero]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact w053627 p hp
  · intro w hw
    obtain ⟨w738511, hc⟩ := Finset.mem_filter.1 hw
    rw [w107972 w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q w738511)]
    have h0 : 0 < w (q w : F) := FinitePlace.pos_iff.2 (by exact_mod_cast (hq w).1.ne_zero)
    have h1 : w (q w : F) < 1 := (hq w).2.2.1.trans_lt (inv_lt_one_of_one_lt₀ (w423175 w))
    refine ⟨pow_lt_one₀ h0.le h1 (w306636 (q w)), ?_⟩
    have w112245 : Real.log (q w) ≤ -Real.log (w (q w : F)) := by
      have := Real.log_le_log h0 (hq w).2.2.1
      rw [Real.log_inv] at this
      linarith
    have hlt : w770535 (q w) < A * (k (q w) * Real.log (q w)) := by
      have := Nat.lt_floor_add_one (w770535 (q w) / (A * Real.log (q w)))
      rw [div_lt_iff₀ (mul_pos w671926 (Real.log_pos (w423175 w)))] at this
      simp only [k, ite_eq_left hc]
      push_cast
      linarith
    rw [Real.log_pow, neg_mul_eq_mul_neg]
    calc n w ≤ w770535 (q w) := w432178 w w738511
      _ ≤ A * (k (q w) * Real.log (q w)) := hlt.le
      _ ≤ A * (k (q w) * -Real.log (w (q w : F))) := by gcongr
  · intro w hw
    refine or_iff_not_imp_left.2 fun h0 => ?_
    have w738511 : w ∈ T := (w510844 w).2 h0
    have hc : ¬ w598983 (q w) := fun hc => hw (Finset.mem_filter.2 ⟨w738511, hc⟩)
    have hk : k (q w) = 1 := by simp only [k, ite_eq_right hc]
    simp only [w598983, not_or, not_lt] at hc
    rw [w107972 w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q w738511), hk, pow_one]
    exact ⟨(hq w).2.2.2.2 hc.1,
      (w432178 w w738511).trans (hc.2.trans (mul_le_mul_of_nonneg_left (w237561 w) w671926.le))⟩
  ·
    have hm0 : (∏ p ∈ w993658, p ^ k p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (w632109 p hp).ne_zero
    have heq : ∀ w ∈ T.filter (fun w => w598983 (q w)),
        w ((∏ p ∈ Q, p ^ k p : ℕ) : F) = w ((∏ p ∈ w993658, p ^ k p : ℕ) : F) := by
      intro w hw
      obtain ⟨w738511, hc⟩ := Finset.mem_filter.1 hw
      rw [w107972 w Q hQp k, w107972 w w993658 w632109 k, ite_eq_left (Finset.mem_image_of_mem q w738511),
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem q w738511, hc⟩)]
    rw [Finset.sum_congr rfl fun w hw => congrArg (fun x => -Real.log x) (heq w hw)]
    refine (hsum _ _ hm0).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [Nat.cast_prod,
      Real.log_prod fun p hp => by exact_mod_cast pow_ne_zero _ (w632109 p hp).ne_zero]
    simp_rw [Nat.cast_pow, Real.log_pow]
    have hdisc := w895082 F (w993658.filter fun p : ℕ => (p : ℤ) ∣ discr F)
      (fun p hp => w632109 p (Finset.mem_filter.1 hp).1) fun p hp => (Finset.mem_filter.1 hp).2
    have w220781 : ∑ p ∈ w993658 with ¬ ((p : ℕ) : ℤ) ∣ discr F, Real.log p ≤ ∑ p ∈ Q, w770535 p / A :=
      calc _ ≤ ∑ p ∈ w993658 with ¬ ((p : ℕ) : ℤ) ∣ discr F, w770535 p / A := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpc, hnd⟩ := Finset.mem_filter.1 hp
            rw [le_div_iff₀ w671926]
            linarith [((Finset.mem_filter.1 hpc).2).resolve_left hnd]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun p _ _ => div_nonneg (w474770 p) w671926.le
    have w652731 : ∑ p ∈ w993658, w770535 p / A ≤ ∑ p ∈ Q, w770535 p / A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ => div_nonneg (w474770 p) w671926.le
    have w556976 : ∑ p ∈ Q, w770535 p / A = (∑ᶠ w, n w) / A := by rw [w600187, Finset.sum_div]
    calc ∑ p ∈ w993658, (k p : ℝ) * Real.log p ≤ ∑ p ∈ w993658, (w770535 p / A + Real.log p) :=
          Finset.sum_le_sum fun p hp =>
            w860707 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      _ = ∑ p ∈ w993658, w770535 p / A + (∑ p ∈ w993658 with ((p : ℕ) : ℤ) ∣ discr F, Real.log p +
            ∑ p ∈ w993658 with ¬ ((p : ℕ) : ℤ) ∣ discr F, Real.log p) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter_add_sum_filter_not]
      _ ≤ 2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)| := by
          rw [mul_div_assoc]
          linarith

end w403962.w262670
