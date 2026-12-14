import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

theorem w129119 (v : AbsoluteValue w687479 ℝ) (w573381 : IsNonarchimedean v) (T : Finset ℕ) :
    ∀ j, v ((∏ m ∈ T, (X - C (m : w687479))).coeff j) ≤ 1 := by
  have hA : ∀ a : ℕ, v (a : w687479) ≤ 1 := fun a =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) w573381
  induction T using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a T ha ih =>
    intro j
    rw [Finset.prod_insert ha, mul_comm]
    cases j with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_mul, AbsoluteValue.map_neg]
      exact (mul_le_mul (ih 0) (hA a) (v.nonneg _) zero_le_one).trans (by norm_num)
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (w573381 _ _).trans (max_le (ih j) ?_)
      rw [AbsoluteValue.map_neg, map_mul]
      exact (mul_le_mul (ih (j + 1)) (hA a) (v.nonneg _) zero_le_one).trans (by norm_num)

theorem w018651 (v : AbsoluteValue w687479 ℝ) (w573381 : ∀ j : ℕ, v j = j) (N : ℕ)
    (T : Finset ℕ) (hT : ∀ m ∈ T, m ≤ N) :
    ∀ j, v ((∏ m ∈ T, (X - C (m : w687479))).coeff j) ≤ ((N : ℝ) + 1) ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a T ha ih =>
    intro j
    have ih' := ih (fun m hm => hT m (Finset.mem_insert_of_mem hm))
    have haN : (a : ℝ) ≤ N := by exact_mod_cast hT a (Finset.mem_insert_self a T)
    have h0 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ T.card := by positivity
    rw [Finset.prod_insert ha, mul_comm, Finset.card_insert_of_notMem ha, pow_succ]
    cases j with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_mul, AbsoluteValue.map_neg,
        w573381]
      exact mul_le_mul (ih' 0) (by linarith) (by positivity) h0
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (v.add_le _ _).trans ?_
      rw [AbsoluteValue.map_neg, map_mul, w573381]
      have h1 := ih' j
      have h2 := mul_le_mul (ih' (j + 1)) haN (by positivity) h0
      nlinarith

theorem w573431 (v : AbsoluteValue w687479 ℝ) (w573381 : IsNonarchimedean v) {N k : ℕ}
    (hk : 0 < k) (w844260 : k ≤ N) : v (N.factorial : w687479) ≤ v (k : w687479) := by
  obtain ⟨r, hr⟩ := Nat.dvd_factorial hk w844260
  rw [hr, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _)
    (IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) w573381)

theorem w829434 (v : AbsoluteValue w687479 ℝ) {N l m : ℕ} (hl : l ≤ N) (hm : m ≤ N)
    (hlm : l ≠ m) : ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ v ((l : w687479) - m) = v (k : w687479) := by
  rcases le_total m l with h | h
  · refine ⟨l - m, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h]
  · refine ⟨m - l, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h, ← AbsoluteValue.map_neg, neg_sub]

theorem w090152 : w458913 := by
  intro v p c e N Λ t he hΛ w795580
  set q : w687479[X] := (taylor c p).comp (C e * X) with w072005
  have hqc : ∀ j, q.coeff j = (taylor c p).coeff j * e ^ j := fun j => comp_C_mul_X_coeff
  have w221290 : ∀ l : ℕ, q.eval (l : w687479) = p.eval (c + l * e) := by
    intro l
    rw [w072005, eval_comp, eval_mul, eval_C, eval_X, taylor_eval]
    ring_nf
  have w146431 : q.degree < Λ.card := by
    have h1 : q.natDegree ≤ p.natDegree := by
      refine natDegree_comp_le.trans ?_
      rw [natDegree_taylor, natDegree_C_mul_X e he, mul_one]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast h1.trans_lt w795580)
  have hinj : Set.InjOn (fun l : ℕ => (l : w687479)) (Λ : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hq := Lagrange.eq_interpolate (v := fun l : ℕ => (l : w687479)) hinj w146431
  rw [Lagrange.interpolate_apply] at hq
  have hcoeff : ∀ j, q.coeff j = ∑ l ∈ Λ, q.eval (l : w687479) *
      (∏ m ∈ Λ.erase l, ((l : w687479) - m))⁻¹ * (∏ m ∈ Λ.erase l, (X - C (m : w687479))).coeff j := by
    intro j
    conv_lhs => rw [hq]
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod,
      ← mul_assoc, ← C_mul, coeff_C_mul, Finset.prod_inv_distrib]
  have w685657 : ∀ j, v ((taylor c p).coeff j) * v e ^ j = v (q.coeff j) := by
    intro j; rw [hqc, map_mul, map_pow]
  have w713276 : Λ.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : Λ.card ≤ N + 1 := by
    calc Λ.card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le (hΛ l hl).1)
      _ = N + 1 := Finset.card_range _
  have w439582 : ∀ l ∈ Λ, (Λ.erase l).card ≤ N := by
    intro l hl; rw [Finset.card_erase_of_mem hl]; omega
  have hmem : ∀ l ∈ Λ, ∀ m ∈ Λ.erase l, m ≤ N ∧ m ≠ l := fun l _ m hm =>
    ⟨(hΛ m (Finset.mem_of_mem_erase hm)).1, Finset.ne_of_mem_erase hm⟩
  have w846707 : 0 ≤ t := by
    obtain ⟨l, hl⟩ := w713276
    exact (v.nonneg _).trans (hΛ l hl).2
  constructor
  · intro w573381
    have w029106 : 0 < v (N.factorial : w687479) :=
      v.pos (by exact_mod_cast (Nat.factorial_pos N).ne')
    have hf1 : v (N.factorial : w687479) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) w573381
    have hpos : 0 < v (N.factorial : w687479) ^ N := pow_pos w029106 N
    have w220495 : ∀ j, ∀ l ∈ Λ, v (N.factorial : w687479) ^ N * v (q.eval (l : w687479) *
        (∏ m ∈ Λ.erase l, ((l : w687479) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : w687479))).coeff j) ≤ t := by
      intro j l hl
      have hD : v (N.factorial : w687479) ^ N ≤ v (∏ m ∈ Λ.erase l, ((l : w687479) - m)) := by
        rw [map_prod]
        calc v (N.factorial : w687479) ^ N ≤ v (N.factorial : w687479) ^ (Λ.erase l).card :=
              pow_le_pow_of_le_one w029106.le hf1 (w439582 l hl)
          _ = ∏ m ∈ Λ.erase l, v (N.factorial : w687479) := (Finset.prod_const _).symm
          _ ≤ ∏ m ∈ Λ.erase l, v ((l : w687479) - m) := by
            refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun m hm => ?_
            obtain ⟨k, w532320, w844260, hk⟩ :=
              w829434 v (hΛ l hl).1 (hmem l hl m hm).1 (hmem l hl m hm).2.symm
            rw [hk]; exact w573431 v w573381 w532320 w844260
      have w348293 : 0 < v (∏ m ∈ Λ.erase l, ((l : w687479) - m)) := hpos.trans_le hD
      rw [map_mul, map_mul, map_inv₀, w221290]
      have hc := w129119 v w573381 (Λ.erase l) j
      have hp := (hΛ l hl).2
      have w157548 : v (N.factorial : w687479) ^ N * (v (∏ m ∈ Λ.erase l, ((l : w687479) - m)))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one w348293]; exact hD
      calc v (N.factorial : w687479) ^ N * (v (p.eval (c + l * e)) *
            (v (∏ m ∈ Λ.erase l, ((l : w687479) - m)))⁻¹ *
              v ((∏ m ∈ Λ.erase l, (X - C (m : w687479))).coeff j))
          = (v (N.factorial : w687479) ^ N * (v (∏ m ∈ Λ.erase l, ((l : w687479) - m)))⁻¹) *
              v (p.eval (c + l * e)) * v ((∏ m ∈ Λ.erase l, (X - C (m : w687479))).coeff j) := by ring
        _ ≤ 1 * t * 1 := by
          gcongr
        _ = t := by ring
    have hle : w290733 v p c (v e) ≤ t / v (N.factorial : w687479) ^ N := by
      refine ciSup_le fun j => ?_
      rw [w685657, le_div_iff₀ hpos, mul_comm, hcoeff]
      obtain ⟨l, hl, hb⟩ := IsNonarchimedean.finset_image_add_of_nonempty
        (fun l : ℕ => q.eval (l : w687479) * (∏ m ∈ Λ.erase l, ((l : w687479) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : w687479))).coeff j) w573381 w713276
      exact (mul_le_mul_of_nonneg_left hb hpos.le).trans (w220495 j l hl)
    rw [le_div_iff₀ hpos] at hle
    linarith
  · intro w573381
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    have w220495 : ∀ j, ∀ l ∈ Λ, v (q.eval (l : w687479) * (∏ m ∈ Λ.erase l, ((l : w687479) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : w687479))).coeff j) ≤ t * ((N : ℝ) + 1) ^ N := by
      intro j l hl
      have hD : 1 ≤ v (∏ m ∈ Λ.erase l, ((l : w687479) - m)) := by
        rw [map_prod]
        calc (1 : ℝ) = ∏ m ∈ Λ.erase l, (1 : ℝ) := by simp
          _ ≤ _ := by
            refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun m hm => ?_
            obtain ⟨k, w532320, w844260, hk⟩ :=
              w829434 v (hΛ l hl).1 (hmem l            hl m hm).1 (hmem l hl m hm).2.symm
            rw [hk, w573381]; exact_mod_cast w532320
      have hc := (w018651 v w573381 N (Λ.erase l) (fun m hm => (hmem l hl m hm).1) j).trans
        (pow_le_pow_right₀ hN1 (w439582 l hl))
      rw [map_mul, map_mul, map_inv₀, w221290]
      have hp := (hΛ l hl).2
      have hinv : (v (∏ m ∈ Λ.erase l, ((l : w687479) - m)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
      calc v (p.eval (c + l * e)) * (v (∏ m ∈ Λ.erase l, ((l : w687479) - m)))⁻¹ *
              v ((∏ m ∈ Λ.erase l, (X - C (m : w687479))).coeff j)
          ≤ t * 1 * ((N : ℝ) + 1) ^ N := by
            gcongr
        _ = t * ((N : ℝ) + 1) ^ N := by ring
    refine ciSup_le fun j => ?_
    rw [w685657, hcoeff]
    refine (v.sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ (w220495 j)).trans ?_
    rw [nsmul_eq_mul, pow_succ]
    have : (Λ.card : ℝ) ≤ N + 1 := by exact_mod_cast hcard
    have h0 : 0 ≤ t * ((N : ℝ) + 1) ^ N := by positivity
    nlinarith

end w439130.w893729.w303889
